# SPDX-License-Identifier: GPL-3.0-or-later
"""Delta / J size terms of the certifier vs Monte Carlo of the max-plus null (maxplus.c / twins_combine.py)
and polymer factor checks."""
import math

import numpy as np
import pytest

from vernier import cert as C
from vernier import plan as PL


@pytest.fixture(scope="module", autouse=True)
def _offbin_audit_mode():
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery.
    Module scope: the module-scoped certificate fixtures run in audit mode too."""
    mp = pytest.MonkeyPatch()
    mp.setenv("VERNIER_OFFBIN", "off")
    yield
    mp.undo()



def _runmax_1d(arr, a, b):
    """Exact 1D running max along last axis matching src/combine/maxplus.c: dst[..., k] = max_{j in [k-a, k+b]} src[..., j]."""
    if a == 0 and b == 0:
        return arr.copy()
    n = arr.shape[-1]
    a_c = min(a, n - 1)
    b_c = min(b, n - 1)
    out = arr.copy()
    for sh in range(1, a_c + 1):
        out[..., sh:] = np.maximum(out[..., sh:], arr[..., :-sh])
    for sh in range(1, b_c + 1):
        out[..., :-sh] = np.maximum(out[..., :-sh], arr[..., sh:])
    return out


def _maxplus_null_mc(N, n_f, dm, dp, J=0, Jc=0, reps=300, seed=7):
    """Exact vectorized max-plus DP null maxima matching MaxplusTrackTwin.polymer_factor_mc & src/combine/maxplus.c."""
    rng = np.random.default_rng(seed)
    V0 = rng.chisquare(4.0, size=(reps, n_f))
    V1 = V0.copy() if J == 1 else None
    for _ in range(1, N):
        emit = rng.chisquare(4.0, size=(reps, n_f))
        if J == 0:
            V0 = emit + _runmax_1d(V0, dp, dm)
        else:
            M0 = _runmax_1d(V0, dp, dm)
            MJ = _runmax_1d(V0, Jc, Jc)
            M1 = _runmax_1d(V1, dp, dm)
            V0 = emit + M0
            V1 = emit + np.maximum(M1, MJ)
    return np.max(V1 if J == 1 else V0, axis=-1)


def _maxplus_plan(N, n_f, dm, dp, x, J=0, Jc=0, alpha=0.01):
    T_seg = 3600.0
    L = N * T_seg
    wnd = {"delta": [dm, dp], "J": J}
    if J > 0:
        wnd["J_cells"] = Jc
    plan = {
        "schema": "vernier-plan/1",
        "meta": {
            "name": f"mp-N{N}-d{dm}_{dp}-J{J}_{Jc}",
            "model": {
                "stages": [{
                    "K": float(n_f),
                    "law": {"kind": "point", "r": 0.9, "lemma": "maxplus synthetic capture"},
                    "units_eval": {"maxplus_cell": float((1 + J) * (N - 1))},
                }],
                "fixed": {"units": {"pass_sample": 2.0 * 1480.0 * L}},
            },
        },
        "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": 1371567618.0, "f": [20.0, 21.0],
                "fd": {"rule": "range", "lo": -1e-10, "hi": 0.0},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}, "pad": "R2"},
        "data": {"detectors": ["H1", "L1"], "window_gps": [1368975618.0, 1368975618.0 + L], "T_read": L,
                 "T_sft": 1800.0, "layout_sha256": None, "noise": "known", "line_mask_sha256": None},
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": False, "tile": {"df_hz": 1.0, "halo_hz": "auto"}},
        "spectra": [{"id": "s0", "kind": "fft_seg", "emit": "power", "T_seg": T_seg,
                     "segments": {"select": "all", "count": N}, "P": 2}],
        "stages": [{
            "k": 0, "T": T_seg, "L": L, "N": N, "spectra": "s0",
            "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
            "wander": wnd,
            "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
            "select": {"kind": "union_final", "x": x, "alpha": alpha},
        }],
        "rng": {"seed": 20261217, "generator": "philox4x32-10"},
    }
    PL.validate(plan)
    return plan


def test_maxplus_track_counts_match_wp3():
    # Exact check against MaxplusTrackTwin.paths_per_end_cell() formula
    for N, dm, dp, J, Jc, want0, wantJ in [
        (32, 0, 0, 0, 0, 1, 0),
        (32, 1, 1, 0, 0, 3 ** 31, 0),
        (32, 2, 1, 0, 0, 4 ** 31, 0),
        (32, 0, 0, 1, 16, 1, 31 * 32),                  # pure jump: 2*16 = 32 extra transitions per boundary!
        (32, 1, 1, 1, 16, 3 ** 31, 31 * 30 * 3 ** 30),  # overlap=3, w_jump_extra=33-3=30
        (32, 2, 1, 1, 2, 4 ** 31, 31 * 1 * 4 ** 30),    # [-2, 2] minus [-2, 1] => 1 extra (+2)
        (32, 2, 2, 1, 2, 5 ** 31, 0),                   # jump window contained in delta window
    ]:
        t0, tj = C.maxplus_track_counts(N, dm, dp, J, Jc)
        assert (t0, tj) == (want0, wantJ)


@pytest.mark.parametrize("N,delta,J,Jc", [
    (32, (0, 0), 0, 0),
    (32, (1, 1), 0, 0),
    (32, (2, 2), 0, 0),
    (32, (1, 0), 0, 0),
    (32, (0, 0), 1, 16),
    (32, (1, 1), 1, 16),
])
def test_maxplus_cert_size_vs_mc_and_polymer_factor(N, delta, J, Jc):
    n_f, alpha, reps = 256, 0.01, 300
    dm, dp = delta
    x_cert = C.maxplus_final_threshold(n_f, N, 4 * N, dm, dp, alpha, J=J, Jc=Jc)
    plan = _maxplus_plan(N, n_f, dm, dp, x_cert, J=J, Jc=Jc, alpha=alpha)
    table = {"schema": "vernier-prices/1", "name": "paper-mp", "kind": "paper", "source": "unit test",
             "units": {"pass_sample": {"b": 1.0}, "maxplus_cell": {"b": 1.0}}}
    cert = C.certify(plan, price_table=table, alpha=alpha)
    assert C.check_against_plan(cert, plan) == []
    assert float(cert["size"]["total"]["hi"]) <= alpha

    t0, tj = C.maxplus_track_counts(N, dm, dp, J, Jc)
    kinds = [t["kind"] for t in cert["size"]["terms"]]
    if dm == 0 and dp == 0 and J == 0:
        assert kinds == ["final_union"]
    elif J == 0:
        assert kinds == ["delta_tracks"]
        assert int(cert["size"]["terms"][0]["tracks"]) == t0
    else:
        assert kinds == ["delta_tracks", "jump_union"]
        assert int(cert["size"]["terms"][0]["tracks"]) == t0
        assert int(cert["size"]["terms"][1]["tracks"]) == tj

    maxima = _maxplus_null_mc(N, n_f, dm, dp, J=J, Jc=Jc, reps=reps, seed=17 + dm + 10 * J)
    q_mc = float(np.quantile(maxima, 1.0 - alpha))
    p_emp = float(np.mean(maxima >= x_cert * (1.0 - 1.0e-6)))
    dof = 4.0 * N
    polymer = (x_cert - dof) / (q_mc - dof)

    # Certified union bound must bound the empirical MC null (0 violations beyond 4 sigma)
    tol = 4.0 * math.sqrt(alpha * (1.0 - alpha) / reps)
    assert p_emp <= alpha + tol
    if dm or dp or J:
        assert x_cert >= q_mc
        assert polymer > (1.15 if (dm or dp) else 1.03)
    else:
        assert 0.85 <= polymer <= 1.25


def test_maxplus_large_N_no_float64_underflow():
    # unified-design reference case: N = 640, delta = (2, 2) => 5^639 ~ 1e446 tracks (overflows float64; arb handles cleanly)
    from decimal import Decimal
    from vernier import twins as T

    x = C.maxplus_final_threshold(2048, 640, 4 * 640, 2, 2, 0.01)
    assert 11.40 <= x / 640.0 <= 11.50
    plan = _maxplus_plan(640, 2048, 2, 2, x, J=0, Jc=0, alpha=0.01)
    model = T.ladder_model(plan)
    terms, _ = C.size_terms(model, plan, 0.01)
    assert len(terms) == 1 and terms[0]["kind"] == "delta_tracks"
    assert int(terms[0]["tracks"]) == 5 ** 639
    assert Decimal(terms[0]["value"]["hi"]) <= Decimal("0.01")
    assert "e-45" in terms[0]["q"] or "e-44" in terms[0]["q"]
