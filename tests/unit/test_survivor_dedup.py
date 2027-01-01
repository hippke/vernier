# SPDX-License-Identifier: GPL-3.0-or-later
"""Global survivor de-duplication across parent batches in the unified executor (CPU + GPU)
and certifier capability gating."""
import json
import struct
import sys
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel
from vernier import plan as planmod
from vernier import planner_adapters as A
from vernier import planner_shapes as S
from vernier import prices
from vernier import run as vrun

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT / "tests" / "unit") not in sys.path:
    sys.path.insert(0, str(ROOT / "tests" / "unit"))
from test_omp_nested_list import _synthetic  # noqa: E402
import _subbox as subbox  # noqa: E402


def _overlapping_plan(ll):
    """Derive a fast (< 0.4 s) 4-stage slice from b1e12 whose stage-0 survivors span ~8 stage-1 parent batches,
    producing cross-batch duplicate survivors at stages 1 and 2, reduced downstream evaluations at stages 2 and 3,
    non-empty final candidates, and full GPU eligibility."""
    full = json.loads((ROOT / "tests/data/plans/b1e12.plan.json").read_text())
    t0 = lowlevel.Plan(ll, planmod.canonical_bytes(full)).tile(0)
    p = subbox.derive_tile_slice(full, t0, t0["f"][0] + 1.0, 0.5)
    # Keep stages 0..3 (INCOH_TREE -> INCOH_DIRECT -> COH_SEGCOMB G=8 -> COH_SEGCOMB G=64), dropping the lazy zoom
    # stage 4 so the test stays < 0.4 s and is 100% GPU-eligible (modes 0, 1, 2).
    p["stages"] = p["stages"][:4]
    p["stages"][0]["select"]["x"] = 305.0
    p["stages"][1]["select"]["x"] = 315.0
    p["stages"][2]["select"]["x"] = 56.0
    p["stages"][3]["select"] = {"kind": "union_final", "dof": 4, "alpha": 0.01, "x": 24.0}
    for st in p["stages"]:
        st["select"].pop("cap", None)
    return p


def _cand_key_list(cand):
    """Canonical bitwise (f, fd, fdd, stat_u32, shift_id) tuples for exact set & order checks."""
    out = []
    n = len(cand["f"])
    for i in range(n):
        sb = struct.unpack("<I", struct.pack("<f", float(cand["stat"][i])))[0]
        out.append((
            float(cand["f"][i]),
            float(cand["fd"][i]),
            float(cand["fdd"][i]),
            sb,
            int(cand["shift_id"][i]),
        ))
    return out


@pytest.mark.smoke
def test_overlapping_batches_dedup_and_set_equality(vernier_lib, monkeypatch):
    """Cross-batch duplicates are removed deterministically; candidate SET is bit-identical to legacy minus duplicates;
    downstream stages evaluate strictly fewer children; 1 vs 4 threads are bit-identical."""
    ll = vernier_lib
    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    assert ll.exec_global_surv_dedup() is True

    p = _overlapping_plan(ll)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    data = lowlevel.Data(ll, _synthetic(p, cp.tile(0), seed=13))
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")

    # Legacy run (cross-batch dedup off)
    monkeypatch.setenv("VERNIER_SURV_DEDUP", "0")
    monkeypatch.delenv("VERNIER_DEDUP_CHECK", raising=False)
    r_leg = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)

    # E1 default run (cross-batch dedup ON + bitwise duplicate-stat invariant check)
    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    monkeypatch.setenv("VERNIER_DEDUP_CHECK", "1")
    r_ded1 = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)
    r_ded4 = lowlevel.execute_tile(ll, cp, data, 0, nthreads=4, flags=1)

    ev_leg = [int(x) for x in r_leg["conformance"]["evaluated"]]
    sv_leg = [int(x) for x in r_leg["conformance"]["survivors"]]
    ev_d1 = [int(x) for x in r_ded1["conformance"]["evaluated"]]
    sv_d1 = [int(x) for x in r_ded1["conformance"]["survivors"]]
    ev_d4 = [int(x) for x in r_ded4["conformance"]["evaluated"]]
    sv_d4 = [int(x) for x in r_ded4["conformance"]["survivors"]]

    # Stage 0 is identical; stage 1 must genuinely have cross-batch duplicates removed
    assert sv_d1[0] == sv_leg[0] and ev_d1[0] == ev_leg[0]
    assert ev_d1[1] == ev_leg[1]
    assert sv_d1[1] > 0 and sv_d1[1] < sv_leg[1], f"expected cross-batch duplicates at stage 1: leg={sv_leg} ded={sv_d1}"

    # Downstream stage 2 evaluates strictly fewer children once duplicate stage-1 parents are removed
    assert ev_d1[2] < ev_leg[2], f"expected stage 2 to evaluate fewer children: leg={ev_leg} ded={ev_d1}"
    assert all(a <= b for a, b in zip(sv_d1, sv_leg))

    # Candidate SET vs legacy: stages 2 and 3 are COH_SEGCOMB xfft, whose blocks are anchored at each batch's first
    # child frequency (coh_segcomb.c; merge_stashes allow_xfft_tol): a template evaluated in another batch composition
    # can flip one fine FFT bin, so legacy (duplicates in other batches) and dedup may differ by threshold-edge
    # candidates. Exact set equality is asserted on the batch-independent rec variant
    # (test_overlapping_batches_dedup_exact_set_rec).
    k_leg = _cand_key_list(r_leg["candidates"])
    k_d1 = _cand_key_list(r_ded1["candidates"])
    k_d4 = _cand_key_list(r_ded4["candidates"])
    assert len(k_d1) > 0, "expected non-empty final candidates to verify candidate set equality"
    assert len(k_d1) == len(set(k_d1)), "dedup run emitted duplicate final candidates"
    sym = len(set(k_d1) ^ set(k_leg))
    assert sym <= max(2, int(0.001 * len(set(k_leg)))), f"final candidate set diverged from legacy: sym_diff={sym}"

    # 1 vs 4 threads: bit-identical counts and candidates
    assert ev_d4 == ev_d1 and sv_d4 == sv_d1
    assert k_d4 == k_d1


@pytest.mark.smoke
def test_overlapping_batches_dedup_exact_set_rec(vernier_lib, monkeypatch):
    """Same slice with the batch-independent COH_SEGCOMB rec variant at stages 2 and 3: the dedup candidate SET is
    bit-identical to legacy minus duplicates, in canonical order; downstream stages evaluate strictly fewer children."""
    ll = vernier_lib
    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    p = _overlapping_plan(ll)
    for st in p["stages"][2:]:
        st["combine"]["variant"] = "rec"
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    data = lowlevel.Data(ll, _synthetic(p, cp.tile(0), seed=13))
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    monkeypatch.setenv("VERNIER_SURV_DEDUP", "0")
    monkeypatch.delenv("VERNIER_DEDUP_CHECK", raising=False)
    r_leg = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)
    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    monkeypatch.setenv("VERNIER_DEDUP_CHECK", "1")
    r_ded1 = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)
    r_ded4 = lowlevel.execute_tile(ll, cp, data, 0, nthreads=4, flags=1)
    ev_leg = [int(x) for x in r_leg["conformance"]["evaluated"]]
    sv_leg = [int(x) for x in r_leg["conformance"]["survivors"]]
    ev_d1 = [int(x) for x in r_ded1["conformance"]["evaluated"]]
    sv_d1 = [int(x) for x in r_ded1["conformance"]["survivors"]]
    assert sv_d1[1] < sv_leg[1] and ev_d1[2] < ev_leg[2]
    k_leg = _cand_key_list(r_leg["candidates"])
    k_d1 = _cand_key_list(r_ded1["candidates"])
    k_d4 = _cand_key_list(r_ded4["candidates"])
    assert len(k_d1) > 0 and len(k_d1) == len(set(k_d1))
    assert set(k_d1) == set(k_leg), "final candidate set differs from legacy run"
    seen, leg_uniq_order = set(), []
    for key in k_leg:
        if key not in seen:
            seen.add(key)
            leg_uniq_order.append(key)
    assert k_d1 == leg_uniq_order
    assert k_d4 == k_d1
    for field in ("f", "fd", "fdd", "stat", "shift_id"):
        assert np.array_equal(r_ded4["candidates"][field], r_ded1["candidates"][field])


def test_shared_variant_matches_dedup_on_overlapping_batches(vernier_lib, monkeypatch, capfd):
    """Shared (full-bank) stage 1 matches children_stage bit-for-bit (including order) when cross-batch duplicates exist,
    in both single-strip and multi-strip tiling modes."""
    ll = vernier_lib
    p = _overlapping_plan(ll)
    p["stages"][1]["combine"]["variant"] = "shared"
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    data = lowlevel.Data(ll, _synthetic(p, cp.tile(0), seed=13))
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    monkeypatch.delenv("VERNIER_SHARED_STAGES", raising=False)
    monkeypatch.setenv("VERNIER_SHARED_CHECK", "1")

    for tile_cells in (None, "25000"):
        if tile_cells is None:
            monkeypatch.delenv("VERNIER_SHARED_TILE_CELLS", raising=False)
        else:
            monkeypatch.setenv("VERNIER_SHARED_TILE_CELLS", tile_cells)
        lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)
        err = capfd.readouterr().err
        line = [l for l in err.splitlines() if l.startswith("SHARED_CHECK tile 0 stage 1:")]
        assert line, f"SHARED_CHECK did not run on stage 1 (tile_cells={tile_cells})"
        for key in ("stat_diff 0 ", "field_diff 0 ", "only_list 0 ", "only_shared 0 ", "order_same 1", " EXACT"):
            assert key in line[0], line[0]


@pytest.mark.smoke
def test_certifier_capability_gating_and_bounds(vernier_lib, monkeypatch, tmp_path):
    """Certifier activates mu=1 only when the active executor supports E1; old executors fail closed; D_cert unchanged."""
    ll = vernier_lib
    plan = json.loads((ROOT / "tests/data/plans/b1e12.plan.json").read_text())
    S.conform_plan(plan, size_final=True)

    # 1. With E1 active: effective flag True, mu == 1, strictly tighter bounds than C1 (dedup=False)
    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    assert lowlevel.exec_global_surv_dedup(ll) is True
    assert S.effective_global_surv_dedup() is True
    assert all(m == 1.0 for m in S.stage_multiplicity(plan))
    sb_e1 = S.survivor_bounds(plan)
    sb_c1 = S._survivor_bounds_instance(plan, dedup=False)
    assert sb_e1[1]["E_surv"] < sb_c1[1]["E_surv"]

    # 2. final_size_bound (and thus x_fin / D_cert) is bit-identical with E1 ON vs OFF
    fs_e1 = S.final_size_bound(plan)
    monkeypatch.setenv("VERNIER_SURV_DEDUP", "0")
    assert lowlevel.exec_global_surv_dedup(ll) is False
    assert S.effective_global_surv_dedup() is False
    assert S.stage_multiplicity(plan)[1] > 1.0
    sb_off = S.survivor_bounds(plan)
    assert sb_off[1]["E_surv"] == pytest.approx(sb_c1[1]["E_surv"], rel=1e-12)
    fs_off = S.final_size_bound(plan)
    assert fs_e1 == fs_off

    # 3. Missing / old library fails closed (False)
    assert lowlevel.exec_global_surv_dedup("/nonexistent/libvernier.so") is False
    assert lowlevel.exec_global_surv_dedup("/lib/x86_64-linux-gnu/libm.so.6") is False

    # 4. Certificate issued under E1 carries meta.exec_global_surv_dedup=True, and vernier.run refuses it when E1 is off
    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    S.conform_caps(plan)
    cert = A._build_certificate(plan, S.REF_DATA_LAYOUT, 1.0, 1e9, 1e9, prices.resolve_table("paper-V2"))
    assert cert["meta"].get("exec_global_surv_dedup") is True

    monkeypatch.setenv("VERNIER_SURV_DEDUP", "0")
    with pytest.raises(ValueError, match="global survivor de-duplication"):
        vrun.run(plan, data=None, certificate=cert, mock=True, tiles=[0], out_dir=tmp_path / "fail_closed",
                 lib=str(ll.path))


@pytest.mark.gpu
def test_gpu_overlapping_batches_dedup_matches_cpu(vernier_lib, gpu_available, monkeypatch):
    """Unified merge_stashes() deduplicates cross-batch survivors identically across GPU modes 0, 1, 2 and matches CPU."""
    if not gpu_available:
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    ll = vernier_lib
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")

    p = _overlapping_plan(ll)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    data = lowlevel.Data(ll, _synthetic(p, cp.tile(0), seed=13))

    # CPU reference with E1 OFF and E1 ON
    monkeypatch.setenv("VERNIER_SURV_DEDUP", "0")
    monkeypatch.delenv("VERNIER_DEDUP_CHECK", raising=False)
    r_cpu_leg = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="avx2")

    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    monkeypatch.setenv("VERNIER_DEDUP_CHECK", "1")
    r_cpu_ded = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="avx2")

    sv_cpu_leg = [int(x) for x in r_cpu_leg["conformance"]["survivors"]]
    sv_cpu_ded = [int(x) for x in r_cpu_ded["conformance"]["survivors"]]
    cpu_dups_s1 = sv_cpu_leg[1] - sv_cpu_ded[1]
    assert cpu_dups_s1 > 0

    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    try:
        # GPU legacy reference (E1 OFF, mode 2)
        ll.lib.vn_gpu_exec_set_mode(2)
        monkeypatch.setenv("VERNIER_SURV_DEDUP", "0")
        monkeypatch.delenv("VERNIER_DEDUP_CHECK", raising=False)
        r_gpu_leg = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="gpu")
        sv_gpu_leg = [int(x) for x in r_gpu_leg["conformance"]["survivors"]]
        ev_gpu_leg = [int(x) for x in r_gpu_leg["conformance"]["evaluated"]]
        leg_gpu_keys = {
            (float(r_gpu_leg["candidates"]["f"][i]), float(r_gpu_leg["candidates"]["fd"][i]),
             float(r_gpu_leg["candidates"]["fdd"][i]), int(r_gpu_leg["candidates"]["shift_id"][i]))
            for i in range(len(r_gpu_leg["candidates"]["f"]))
        }

        # GPU E1 ON across all 3 execution modes (0=KBK, 1=unified, 2=whole-tile)
        monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
        monkeypatch.setenv("VERNIER_DEDUP_CHECK", "1")
        ref_mode = None
        for mode in (0, 1, 2):
            ll.lib.vn_gpu_exec_set_mode(mode)
            r_gpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="gpu")
            sv_gpu = [int(x) for x in r_gpu["conformance"]["survivors"]]
            ev_gpu = [int(x) for x in r_gpu["conformance"]["evaluated"]]
            # Stage 1 cross-batch duplicates removed on GPU (matching CPU), stage 2 evaluates fewer children
            assert sv_gpu[1] < sv_gpu_leg[1], f"GPU mode {mode} did not deduplicate stage 1: {sv_gpu} vs {sv_gpu_leg}"
            assert abs((sv_gpu_leg[1] - sv_gpu[1]) - cpu_dups_s1) <= 2
            # evaluated[k] sums unique children per parent batch: removing duplicate parents and the canonical parent order
            # move the batch boundaries, and fp32 threshold-edge parents (GPU vs CPU) shift them further, so the count
            # can move by up to about one stage-2 window either way (exact decrease: CPU rec test)
            m2 = int(p["stages"][2]["bank"].get("m_max") or 0)
            assert ev_gpu[2] <= ev_gpu_leg[2] + m2, f"GPU mode {mode} stage 2 evals: {ev_gpu} vs {ev_gpu_leg} (m_max {m2})"
            assert all(a <= b for a, b in zip(sv_gpu, sv_gpu_leg))

            cands = r_gpu["candidates"]
            keys = [
                (float(cands["f"][i]), float(cands["fd"][i]), float(cands["fdd"][i]), int(cands["shift_id"][i]))
                for i in range(len(cands["f"]))
            ]
            assert len(keys) == len(set(keys)), f"GPU mode {mode} emitted duplicate candidates"
            # Candidate set matches GPU legacy (allow at most tiny fp32 atomicAdd threshold-edge flips <= 0.1%)
            sym_diff = len(set(keys) ^ leg_gpu_keys)
            assert sym_diff <= max(2, int(0.001 * len(leg_gpu_keys))), (
                f"GPU mode {mode} candidate set diverged from GPU legacy: sym_diff={sym_diff}"
            )
            if ref_mode is None:
                ref_mode = (ev_gpu, sv_gpu, keys)
            else:
                assert ev_gpu == ref_mode[0] and sv_gpu == ref_mode[1] and keys == ref_mode[2], (
                    f"GPU mode {mode} differs from mode 0"
                )
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


@pytest.mark.gpu
def test_gpu_sort_dedup_matches_hash_dedup(vernier_lib, gpu_available, monkeypatch):
    """On the GPU backend merge_stashes de-duplicates by one device sort (vn_gpu_survivors_sort_dedup);
    VERNIER_DEDUP_CHECK=1 keeps the host hash probe. Both keep the first occurrence and the canonical order, so counts
    and every candidate array must be bit-identical, in all three GPU execution modes."""
    if not gpu_available:
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    ll = vernier_lib
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    monkeypatch.delenv("VERNIER_SURV_DEDUP", raising=False)
    p = _overlapping_plan(ll)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    data = lowlevel.Data(ll, _synthetic(p, cp.tile(0), seed=13))

    def run():
        r = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="gpu")
        c = r["candidates"]
        return ([int(x) for x in r["conformance"]["evaluated"]], [int(x) for x in r["conformance"]["survivors"]],
                {k: np.asarray(c[k]).tobytes() for k in sorted(c)}, len(c["f"]))

    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    try:
        for mode in (0, 1, 2):
            ll.lib.vn_gpu_exec_set_mode(mode)
            monkeypatch.setenv("VERNIER_DEDUP_CHECK", "1")
            ev_h, sv_h, c_h, n_h = run()
            monkeypatch.delenv("VERNIER_DEDUP_CHECK", raising=False)
            ev_s, sv_s, c_s, n_s = run()
            assert n_h > 0, "expected non-empty final candidates"
            assert ev_s == ev_h and sv_s == sv_h, f"mode {mode}: sort-dedup {ev_s} {sv_s} vs hash {ev_h} {sv_h}"
            assert c_s == c_h, f"mode {mode}: candidate arrays differ between sort-dedup and hash de-dup"
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
