# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit tests: exact-toy proofs for distinct-bank/descendant bounds, Ky Fan pooling, and bisection x_fin."""
import copy
import math

import numpy as np
import pytest
from scipy import stats

from vernier import cert as C
from vernier import planner_adapters as A
from vernier import planner_shapes as S
from vernier import prices
from vernier import twins_bank as tb
from vernier import twins_survivor as ts

pytestmark = pytest.mark.smoke


# ---------------------------------------------------------------------------
# Helpers: tiny exact toy plans
# ---------------------------------------------------------------------------
def _toy_box(f=(100.0, 100.1), fd=(-1e-7, 0.0), fdd=(0.0, 1e-13), rect=True, pad="R2"):
    return {
        "sky": {"ra": 6.1237, "dec": 1.0267},
        "ref_time_gps": 1384743618.0,
        "f": list(f),
        "fd": {"rule": "range", "lo": fd[0], "hi": fd[1]},
        "fdd": {"rule": "range", "lo": fdd[0], "hi": fdd[1]},
        "rect_at_fmax": rect,
        "pad": pad,
    }


def _toy_data(T_read=10000.0):
    t0 = 1384743618.0
    return {
        "detectors": ["H1", "L1"],
        "window_gps": [t0 - 10.0 * T_read, t0 + 10.0 * T_read],
        "T_read": float(T_read),
        "t_sft": 1800.0,
        "duty": 1.0,
    }


def _enum_bank_global_coords(bt, tile_faces=True):
    """Exact set of global lattice tuples (N0, N1, N2) inside bt's region (mirrors bank.c)."""
    r = bt._region(tile_faces=tile_faces)
    step = 2 if bt.parity else 1
    pts = set()
    c1s = np.arange(bt.lo[1], bt.hi[1], dtype=np.int64)
    c2s = np.arange(bt.lo[2], bt.hi[2], dtype=np.int64)
    if len(c1s) == 0 or len(c2s) == 0:
        return pts
    N1g, N2g = np.meshgrid(c1s + r["nt"][1], c2s + r["nt"][2], indexing="ij")
    N1f, N2f = N1g.ravel(), N2g.ravel()
    if bt.kind == 1:
        m = (N1f & 1) == (N2f & 1)
        N1f, N2f = N1f[m], N2f[m]
    ok, lo0, hi0 = bt.column_ranges(N1f, N2f, region=r, clamp=False)
    for n1, n2, l0, h0 in zip(N1f[ok], N2f[ok], lo0[ok], hi0[ok]):
        for n0 in range(int(l0), int(h0) + 1, step):
            pts.add((n0, int(n1), int(n2)))
    return pts


# ---------------------------------------------------------------------------
# Task 1: x_fin bisection & fail-closed certificate (no env override)
# ---------------------------------------------------------------------------
def test_bisection_sizes_x_fin_and_certificate_fails_closed(monkeypatch):
    """build_plan_from_ladder sizes x_fin by bisection on final_size_bound; FINAL_SIZE_CHECK is always True."""
    assert A.FINAL_SIZE_CHECK is True
    # Single-stage dib (P=2): old trials heuristic was 2x too small; bisection sizes it to <= 0.95 * alpha
    p_azf = S.build_plan_from_ladder(
        "azf_zoom", [(708.5, 708.5)], 708.5,
        box=S.REF_BOX, data_layout=S.REF_DATA_LAYOUT, alpha=0.01,
    )
    fb, _, _, _ = S.final_size_bound(p_azf)
    assert fb <= 0.01 * (1.0 - S.CAP_SIZE_SHARE)
    cert = A._build_certificate(p_azf, S.REF_DATA_LAYOUT, 1.0, 1e9, 1e9, prices.resolve_table("paper-V2"))
    assert float(cert["size"]["total"]["hi"]) <= 0.01

    # Lowering x_fin below the sized threshold must fail closed in _build_certificate
    p_bad = copy.deepcopy(p_azf)
    p_bad["stages"][-1]["select"]["x"] = float(p_bad["stages"][-1]["select"]["x"]) - 1.5
    with pytest.raises(ValueError, match="final-stage size bound"):
        A._build_certificate(p_bad, S.REF_DATA_LAYOUT, 1.0, 1e9, 1e9, prices.resolve_table("paper-V2"))


# ---------------------------------------------------------------------------
# Task 2(a): L_box vs L_reach under I5 tile-face partition (exact toy)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("lk", ["fftgrid", "rect_fmean"])
def test_2a_l_box_tile_partition_exact_toy(lk):
    """Exact toy: multi-tile global bank with I5 tile-face clipping partitions Lambda cap R_box across tiles."""
    bx = _toy_box(f=(100.0, 100.02), fd=(-2e-7, 0.0), fdd=(0.0, 2e-12))
    dl = _toy_data(T_read=2000.0)
    plan = {
        "schema": "vernier-plan/1",
        "meta": {"shape": "toy"},
        "box": bx,
        "data": dl,
        "prep": {"fs_over_band": 1.2, "dechirp": "tile_centre", "merge_detectors": True,
                 "tile": {"df_hz": 0.005, "dfd": 1e-7, "dfdd": 1e-12, "halo_hz": 0.0}},
        "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "complex", "T_seg": 1000.0,
                     "segments": {"select": "all", "count": 2}, "P": 2, "storage": "f32"}],
        "stages": [
            {"k": 0, "T": 1000.0, "L": 2000.0, "N": 2, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
             "bank": {"kind": "fftgrid", "step": [0.002, 5e-8, 0.0], "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "dof": 8, "q": 1e-2, "x": 20.0}},
            {"k": 1, "T": 2000.0, "L": 2000.0, "N": 1, "spectra": "s0",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 2},
             "bank": {"kind": "children", "lattice": lk, "enclosure": "rect_window",
                      "step": [0.001, 2.5e-8, 5e-13], "win": [2, 2, 2], "m_max": 125,
                      "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "union_final", "dof": 4, "alpha": 0.01, "x": 40.0}},
        ],
        "rng": {"seed": 0, "generator": "philox4x32-10"},
        "cost": {"price_set": "paper-V2", "objective": "b_incl"},
    }
    tiles = tb.plan_tiles(plan)
    assert len(tiles) == 4 * 2 * 2  # 16 tiles
    g1 = tb.plan_bank_geom(plan, 1)
    L_box, _ = S.stage_box_count(plan, 1)
    L_reach = S.stage_lattice_reach(plan, 1)
    assert L_box < L_reach  # genuine sharpening over tile-summed reach

    t_whole = S._whole_box_tile(plan)
    for seed in range(15):
        plan["rng"]["seed"] = seed
        bt_whole = tb.BankTile(plan["stages"][1], bx, t_whole, seed=seed, **g1)
        whole_pts = _enum_bank_global_coords(bt_whole, tile_faces=False)
        union_pts = set()
        total_tile_pts = 0
        for t in tiles:
            bt = tb.BankTile(plan["stages"][1], bx, t, seed=seed, **g1)
            pts = _enum_bank_global_coords(bt, tile_faces=True)
            assert union_pts.isdisjoint(pts), "I5 tile faces must partition global lattice disjointly"
            union_pts |= pts
            total_tile_pts += len(pts)
        assert union_pts == whole_pts
        assert total_tile_pts == len(whole_pts) <= L_box


# ---------------------------------------------------------------------------
# Task 2(b): A3* / A2* Voronoi covering-volume bound for k >= 0 (exact toy)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("f_stride_q0", [0, 2])
def test_2b_a3star_voronoi_covering_bound_exact_toy(f_stride_q0):
    """Exact toy: A3* Voronoi packing bound vol(R (+) G V_0) / (4 |det G|) bounds exact count at k=0 and k=1."""
    bx = _toy_box(f=(100.0, 100.005), fd=(-2e-8, 0.0), fdd=(0.0, 1e-13))
    dl = _toy_data(T_read=40000.0)
    b0 = {"kind": "a3star", "metric": "semi", "mu": 0.3, "shift": "uniform_cell", "rng_stream": 0}
    if f_stride_q0 > 0:
        b0["f_stride_q0"] = f_stride_q0
    plan = {
        "schema": "vernier-plan/1",
        "meta": {"shape": "sc_bcc"},
        "box": bx,
        "data": dl,
        "prep": {"fs_over_band": 1.2, "dechirp": "tile_centre", "merge_detectors": True,
                 "tile": {"df_hz": 0.0025, "dfd": 2e-8, "dfdd": 1e-13, "halo_hz": 0.0}},
        "spectra": [
            {"id": "coarse", "kind": "fstat_seg", "emit": "power", "T_seg": 5000.0,
             "segments": {"select": "all", "count": 8}, "P": 8, "storage": "f32"},
            {"id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": 5000.0,
             "segments": {"select": "all", "count": 8}, "P": 8, "storage": "f32"},
        ],
        "stages": [
            {"k": 0, "T": 5000.0, "L": 40000.0, "N": 8, "spectra": "coarse",
             "combine": {"kind": "INCOH_DIRECT", "variant": "bcc"}, "bank": b0,
             "select": {"kind": "chi2_tail", "dof": 32, "q": 1e-3, "x": 60.0}},
            {"k": 1, "T": 10000.0, "L": 40000.0, "N": 4, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 2},
             "bank": {"kind": "children", "lattice": "a3star", "metric": "semi", "mu": 0.25,
                      "enclosure": "minkowski_ellipsoid", "m_max": 128, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "union_final", "dof": 16, "alpha": 0.01, "x": 60.0}},
        ],
        "rng": {"seed": 0, "generator": "philox4x32-10"},
        "cost": {"price_set": "paper-V2", "objective": "b_incl"},
    }
    t_whole = S._whole_box_tile(plan)
    for k in (0, 1):
        Lb, _ = S.stage_box_count(plan, k)
        assert math.isfinite(Lb) and Lb > 0
        gk = tb.plan_bank_geom(plan, k)
        max_exact = 0
        for seed in range(20):
            bt = tb.BankTile(plan["stages"][k], bx, t_whole, seed=seed, **gk)
            ex = bt.count()
            assert ex <= Lb, f"stage {k} seed {seed}: exact {ex} > Voronoi bound {Lb}"
            if ex > max_exact:
                max_exact = ex
        assert max_exact > 0
        # Sanity: Voronoi bound is not wildly loose (unlike Z^3 superlattice or K=inf)
        assert Lb <= 8.0 * max_exact + 50.0

    # Stage-1 distinct count in stage_instance_counts must now be finite (not K=inf)
    Kd, Ld, _ = S.stage_instance_counts(plan, dedup=True)
    assert math.isfinite(Ld[1]) and Kd[1] == Ld[1] < 1e20

    # Unrealisable A3* bank (f_stride larger than lattice step) must fail closed with inf
    plan_bad = copy.deepcopy(plan)
    plan_bad["stages"][0]["bank"]["f_stride_q0"] = 1000000
    assert math.isinf(S.stage_box_count(plan_bad, 0)[0])


# ---------------------------------------------------------------------------
# Task 2(c): Reachable distinct-cell count D_max(j->k), A_max(j<-k), T_max (exact toy)
# ---------------------------------------------------------------------------
def test_2c_reachable_distinct_cells_and_triples_exact_toy():
    """Exhaustive 3-stage rect_window toy: verify D_max(0->2), A_max(0<-1), and T_max(0,1,2) across 15 random shifts."""
    bx = _toy_box(f=(100.0, 100.02), fd=(-2e-7, 0.0), fdd=(0.0, 0.0))
    dl = _toy_data(T_read=4000.0)
    plan = {
        "schema": "vernier-plan/1",
        "meta": {"shape": "toy"},
        "box": bx,
        "data": dl,
        "prep": {"fs_over_band": 1.2, "dechirp": "tile_centre", "merge_detectors": True,
                 "tile": {"df_hz": 0.02, "dfd": 2e-7, "dfdd": 0.0, "halo_hz": 0.0}},
        "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "complex", "T_seg": 1000.0,
                     "segments": {"select": "all", "count": 4}, "P": 2, "storage": "f32"}],
        "stages": [
            {"k": 0, "T": 1000.0, "L": 4000.0, "N": 4, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
             "bank": {"kind": "fftgrid", "step": [0.004, 5e-8, 0.0], "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "dof": 16, "q": 1e-2, "x": 30.0}},
            {"k": 1, "T": 2000.0, "L": 4000.0, "N": 2, "spectra": "s0",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 2},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "step": [0.001, 2e-8, 0.0], "win": [3, 2, 0], "m_max": 35,
                      "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "chi2_tail", "dof": 8, "q": 1e-3, "x": 25.0}},
            {"k": 2, "T": 4000.0, "L": 4000.0, "N": 1, "spectra": "s0",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 4},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "step": [0.0005, 1e-8, 0.0], "win": [[-2, 3], [-1, 2], [0, 0]], "m_max": 24,
                      "shift": "uniform_cell", "rng_stream": 2},
             "select": {"kind": "union_final", "dof": 4, "alpha": 0.01, "x": 40.0}},
        ],
        "rng": {"seed": 0, "generator": "philox4x32-10"},
        "cost": {"price_set": "paper-V2", "objective": "b_incl"},
    }
    D02 = S.stage_rect_descendant_bound(plan, 0, 2)
    A01 = S.stage_rect_ancestor_bound(plan, 0, 1)
    assert D02 < 35 * 24  # genuine sharpening over prod m_i = 840

    Kd, _, _ = S.stage_instance_counts(plan, dedup=True)
    m_maxs = [1.0, 35.0, 24.0]
    _, triple_fn = S._make_distinct_count_helpers(plan, Kd, m_maxs)
    T012 = triple_fn(0, 1, 2)

    t0 = tb.plan_tiles(plan)[0]
    geoms = [tb.plan_bank_geom(plan, k) for k in range(3)]
    w1 = [S._win_lo_hi(plan["stages"][1]["bank"], d) for d in range(2)]
    w2 = [S._win_lo_hi(plan["stages"][2]["bank"], d) for d in range(2)]

    for seed in range(15):
        bts = [tb.BankTile(plan["stages"][k], bx, t0, seed=seed, **geoms[k]) for k in range(3)]
        c0_pts = _enum_bank_global_coords(bts[0], tile_faces=True)
        c1_valid = _enum_bank_global_coords(bts[1], tile_faces=False)
        c2_valid = _enum_bank_global_coords(bts[2], tile_faces=False)
        r0 = bts[0]._region(tile_faces=True)
        r1 = bts[1]._region(tile_faces=False)
        r2 = bts[2]._region(tile_faces=False)

        def _phys(bt, r, N):
            return [r["O"][d] + bt.gen[d][d] * (N[d] + bt.shift[d]) for d in range(2)]

        def _children_2d(parent_th, bt, r, win, valid_pts):
            out = []
            y = [(parent_th[d] - r["O"][d]) / bt.gen[d][d] - bt.shift[d] for d in range(2)]
            c_rng = [range(math.floor(y[d] + 0.5) + win[d][0], math.floor(y[d] + 0.5) + win[d][1] + 1) for d in range(2)]
            for n0 in c_rng[0]:
                for n1 in c_rng[1]:
                    N = (n0, n1, 0)
                    if N in valid_pts:
                        out.append(N)
            return out

        anc_of_c1 = {}
        total_triples = 0
        for p0 in c0_pts:
            th0 = _phys(bts[0], r0, p0)
            c1s = _children_2d(th0, bts[1], r1, w1, c1_valid)
            c2_from_p0 = set()
            for p1 in c1s:
                anc_of_c1.setdefault(p1, set()).add(p0)
                th1 = _phys(bts[1], r1, p1)
                c2s = _children_2d(th1, bts[2], r2, w2, c2_valid)
                c2_from_p0.update(c2s)
                total_triples += len(c2s)
            assert len(c2_from_p0) <= D02, f"seed {seed}: {len(c2_from_p0)} > D02={D02}"
        for p1, ancs in anc_of_c1.items():
            assert len(ancs) <= A01, f"seed {seed}: {len(ancs)} > A01={A01}"
        assert total_triples <= T012, f"seed {seed}: triples {total_triples} > T012={T012}"


# ---------------------------------------------------------------------------
# Task 2(d) & Ky Fan pooling bug fix: exact Gaussian toys
# ---------------------------------------------------------------------------
def test_kyfan_pooling_bug_fixed_and_dominates_exact_toy():
    """Pooling equal u[j] blocks must not falsely return 1.0, and must upper-bound true joint tail."""
    # Case that triggers isotonic pooling (u[0] == u[1]): d0=256, d1=188, d2=4
    p_kf = float(C.arb_hi(ts.arb_kyfan_chain_upper([450.0, 250.0, 94.0], [256, 188, 4])))
    assert 0.0 < p_kf < 1e-15

    # Toy Monte Carlo check on nested projections (d=[12, 8, 4], x=[26, 20, 14])
    p_bound = float(C.arb_hi(ts.arb_kyfan_chain_upper([26.0, 20.0, 14.0], [12, 8, 4])))
    assert p_bound < 0.1
    rng = np.random.default_rng(12345)
    n = 400_000
    z1 = rng.chisquare(4, size=n)
    z2 = rng.chisquare(4, size=n)
    z3 = rng.chisquare(4, size=n)
    emp = float(np.mean((z1 + z2 + z3 >= 26.0) & (z1 + z2 >= 20.0) & (z1 >= 14.0)))
    assert emp <= p_bound


def test_2d_split3_exact_toy_all_alignments_and_overlaps():
    """Exact Theorem B toy: arb_split3_tail_upper upper-bounds EVERY sigma^2 <= rho3 and alignment,
    and strictly beats every 2-stage pair bound."""
    d1, d2, d3 = 12, 4, 4
    x1, x2, x3 = 22.0, 12.0, 14.0
    rho3 = 0.5
    p_split3 = float(C.arb_hi(ts.arb_split3_tail_upper(x1, x2, x3, d1, d2, d3, rho12_upper=1.0, rho3_upper=rho3)))
    p13 = float(C.arb_hi(ts.arb_pair_tail_upper(x1, x3, d1, d3, rho2_upper=rho3)))
    p23 = float(C.arb_hi(ts.arb_pair_tail_upper(x2, x3, d2, d3, rho2_upper=rho3)))
    p12 = float(C.arb_hi(ts.arb_pair_tail_upper(x1, x2, d1, d2, rho2_upper=1.0)))
    assert p_split3 < min(p13, p23, p12), "split3 must strictly sharpen all 2-stage pair bounds"

    # Exact Monte Carlo check across multiple (sigma^2, alignment) configurations (including sigma^2 = 0!)
    rng = np.random.default_rng(2026)
    n = 600_000
    # Draw 3 complex-2D blocks (each ||Z||^2 ~ chi2_4) in F_A plus 1 independent block in F_{A^perp}
    Z_a = rng.standard_normal((n, 4))
    Z_b = rng.standard_normal((n, 4))
    Z_c = rng.standard_normal((n, 4))
    Z_out = rng.standard_normal((n, 4))
    S1 = np.sum(Z_a ** 2, axis=1) + np.sum(Z_b ** 2, axis=1) + np.sum(Z_c ** 2, axis=1)
    S2_aligned = np.sum(Z_a ** 2, axis=1)
    S2_indep = np.sum(Z_b ** 2, axis=1)

    for sigma2 in (0.0, 0.25, 0.5):
        s_in, s_out = math.sqrt(sigma2), math.sqrt(1.0 - sigma2)
        S3 = np.sum((s_in * Z_a + s_out * Z_out) ** 2, axis=1)
        for S2 in (S2_aligned, S2_indep):
            emp = float(np.mean((S1 >= x1) & (S2 >= x2) & (S3 >= x3)))
            se = math.sqrt(max(emp * (1.0 - emp), 1.0 / n) / n)
            assert emp - 3.0 * se <= p_split3, f"sigma2={sigma2}: emp={emp} exceeded split3={p_split3}"


def test_2d_rank_limited_pair_bound_exact_toy():
    """Rank-limited arb_pair_tail_upper(d_ov_max=4) upper-bounds exact disjoint-residual pair and beats full rank."""
    d_p, d_c = 12, 12
    a, b = 22.0, 22.0
    p_full = float(C.arb_hi(ts.arb_pair_tail_upper(a, b, d_p, d_c, rho2_upper=1.0, d_ov_max=None)))
    p_rank = float(C.arb_hi(ts.arb_pair_tail_upper(a, b, d_p, d_c, rho2_upper=1.0, d_ov_max=4)))
    assert p_rank < p_full * 0.2
    # Exact numerical check: U ~ chi2_4, Rp, Rc ~ chi2_8 independent
    us = np.linspace(0.0, 40.0, 4001)
    du = us[1] - us[0]
    exact = float(np.sum(stats.chi2.pdf(us, 4) * stats.chi2.sf(np.maximum(0.0, a - us), 8)
                         * stats.chi2.sf(np.maximum(0.0, b - us), 8)) * du)
    assert exact <= p_rank <= exact * 1.05
