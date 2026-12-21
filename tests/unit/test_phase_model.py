# SPDX-License-Identifier: GPL-3.0-or-later
"""Binary-source plan fields (ABI 5): source model in the plan, binary tiling, isolated executor refusal, phase-model twin = C."""
import ctypes
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, phase_model as pm, plan as planmod

PLANS = Path(__file__).resolve().parents[1] / "t0" / "plans"
P_SCO = 68023.919
T_ASC = 1379295565.0


def _iso_plan():
    return json.loads((PLANS / "t0_fstat_seg_C.plan.json").read_text())


def binary_plan(da=0.5, dtasc=200.0):
    p = _iso_plan()
    p["box"]["fd"] = {"rule": "range", "lo": 0.0, "hi": 0.0}
    p["box"]["fdd"] = {"rule": "range", "lo": 0.0, "hi": 0.0}
    p["box"]["source"] = "binary_circ"
    p["box"]["orbit"] = {"a_lts": [1.44, 3.25], "tasc_gps": [T_ASC - 246.0, T_ASC + 246.0],
                         "porb_s": [P_SCO - 0.05, P_SCO + 0.05]}
    p["prep"]["tile"].update({"da_lts": da, "dtasc_s": dtasc})
    return p


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def test_isolated_plan_unchanged(ll):
    p = _iso_plan()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    b = cp.box()
    assert b.source == 0 and list(b.orb_a) == [0, 0] and list(b.orb_porb) == [0, 0]
    t = cp.tile(0)
    assert "orb_a" not in t  # isolated tile dict unchanged
    planmod.validate(p)


def test_binary_plan_decodes_and_tiles(ll):
    p = binary_plan()
    planmod.validate(p)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    b = cp.box()
    assert b.source == 1
    assert list(b.orb_a) == [1.44, 3.25] and b.orb_tasc[0] == T_ASC - 246.0
    nf = int(np.ceil((p["box"]["f"][1] - p["box"]["f"][0]) / p["prep"]["tile"]["df_hz"] * (1 - 1e-12)))
    na, nt = int(np.ceil(1.81 / 0.5)), int(np.ceil(492.0 / 200.0))
    assert cp.n_tiles() == nf * na * nt
    seen_a, seen_t = set(), set()
    for i in range(cp.n_tiles()):
        t = cp.tile(i)
        assert t["fd"] == [0, 0] and t["fdd"] == [0, 0]
        assert t["orb_a"][0] <= t["a_c"] <= t["orb_a"][1] and t["orb_tasc"][0] <= t["tasc_c"] <= t["orb_tasc"][1]
        assert t["porb_c"] == pytest.approx(P_SCO)
        dop = 3.25 * 2 * np.pi / (P_SCO - 0.05)
        assert t["band_hz"] == pytest.approx(t["f"][1] - t["f"][0] + 2 * t["f"][1] * dop)
        assert t["read_lo_hz"] < t["f"][0] * (1 - dop) and t["read_hi_hz"] > t["f"][1] * (1 + dop)
        seen_a.add(tuple(t["orb_a"])); seen_t.add(tuple(t["orb_tasc"]))
    assert len(seen_a) == na and len(seen_t) == nt
    assert max(a[1] for a in seen_a) == 3.25 and min(a[0] for a in seen_a) == 1.44  # exact box faces


@pytest.mark.parametrize("bad", ["fd", "orbit_missing", "orbit_iso", "a_neg"])
def test_binary_plan_rejections(ll, bad):
    p = binary_plan()
    if bad == "fd":
        p["box"]["fd"] = {"rule": "range", "lo": -1e-10, "hi": 0.0}
    elif bad == "orbit_missing":
        del p["box"]["orbit"]
    elif bad == "orbit_iso":
        p["box"]["source"] = "isolated"
    elif bad == "a_neg":
        p["box"]["orbit"]["a_lts"] = [-1.0, 2.0]
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(ll, planmod.canonical_bytes(p))


def test_isolated_executor_refuses_binary(ll):
    p = binary_plan()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    out = ll.ffi.new("vn_tile_result **")
    st = ll.lib.vn_execute_tile(cp.ptr, ll.ffi.NULL, 0, ll.ffi.NULL, out)
    assert st != 0  # no data: EINVAL before the source check, or ENOTIMPL; never a run


def _clib():
    lib = ctypes.CDLL(str(lowlevel.library_path()))
    d = ctypes.c_double
    for n, args in [("vn_x_pm_track_cycles_iso", [d] * 4), ("vn_x_pm_binary_cycles", [d] * 5),
                    ("vn_x_pm_orbit_tau_of_u", [d] * 4)]:
        getattr(lib, n).restype = d
        getattr(lib, n).argtypes = args
    lib.vn_x_pm_orbit_delay.restype = d
    lib.vn_x_pm_orbit_delay.argtypes = [d] * 4 + [ctypes.POINTER(d)]
    lib.vn_x_pm_binary_local.restype = None
    lib.vn_x_pm_binary_local.argtypes = [d] * 5 + [ctypes.POINTER(d)]
    return lib


def _cyc_close(a, b, tol):
    d = np.mod(np.asarray(a) - np.asarray(b) + 0.5, 1.0) - 0.5
    return np.all(np.abs(d) < tol)


def test_phase_model_twin_matches_c():
    lib = _clib()
    rng = np.random.default_rng(5)
    ref = 1369018818.0
    rmt = ref - T_ASC
    for _ in range(200):
        f, a = rng.uniform(25, 2000), rng.uniform(1.44, 3.25)
        t = rng.uniform(-1.1e7, 1.1e7)
        assert _cyc_close(lib.vn_x_pm_binary_cycles(f, a, P_SCO, t, rmt), pm.binary_cycles(f, a, P_SCO, t, rmt), 1e-9)
        dR = ctypes.c_double()
        R = lib.vn_x_pm_orbit_delay(a, P_SCO, t, rmt, ctypes.byref(dR))
        Rp, dRp = pm.orbit_delay(a, P_SCO, t, rmt)
        assert abs(R - Rp) < 1e-12 and abs(dR.value - dRp) < 1e-15
        tau = lib.vn_x_pm_orbit_tau_of_u(a, P_SCO, t, rmt)
        assert abs(tau - pm.orbit_delay(a, P_SCO, t, rmt)[0] - t) < 1e-9        # tau = u + R(u)
        Re = pm.orbit_emit_delay(a, P_SCO, t, rmt)
        assert abs((t - Re) + pm.orbit_delay(a, P_SCO, t - Re, rmt)[0] - t) < 1e-9  # t_e + R(t_e) = tau
        out = (ctypes.c_double * 3)()
        lib.vn_x_pm_binary_local(f, a, P_SCO, t, rmt, out)
        assert np.allclose(list(out), pm.binary_local(f, a, P_SCO, t, rmt), rtol=1e-12, atol=1e-20)
        fd, fdd = rng.uniform(-1e-9, 0), rng.uniform(0, 1e-18)
        assert _cyc_close(lib.vn_x_pm_track_cycles_iso(f, fd, fdd, t), pm.track_cycles_iso(f, fd, fdd, t), 1e-9)


def test_binary_local_coefficients_are_phase_derivatives():
    """f_I, fd_I, fdd_I are the 1st..3rd time derivatives of the binary phase (finite differences, fp64)."""
    f, a, rmt = 200.0, 2.35, 1234.5
    t0 = 5.0e5
    h = 50.0
    tt = t0 + h * np.arange(-3, 4)
    R = pm.orbit_delay(a, P_SCO, tt, rmt)[0]
    phi = f * (tt - R)  # unwrapped cycles (small t-range keeps fp64 exact enough)
    d1 = (phi[4] - phi[2]) / (2 * h)
    d2 = (phi[4] - 2 * phi[3] + phi[2]) / h**2
    fI, fdI, fddI = pm.binary_local(f, a, P_SCO, t0, rmt)
    assert d1 == pytest.approx(fI, rel=1e-9)
    assert d2 == pytest.approx(fdI, rel=1e-3, abs=1e-12)
    assert pm.binary_remainder(200.0, 3.25, P_SCO, 3600.0) < 0.1 / (2 * np.pi) * 1.5  # ~1 h intervals at 200 Hz
