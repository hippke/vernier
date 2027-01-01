# SPDX-License-Identifier: GPL-3.0-or-later
"""Executed-provider sigma: the closed-form N4 plan law takes sigma_e from the EXECUTED providers (P, fd-column spacing with the
fdd drift, fdd residual), not from the design's P_f / P_ss (the combiners read the nearest bin of spectra at P)."""
import copy
import json
import math
from importlib import resources

import numpy as np
import pytest

from vernier import plan_law as PL
from vernier import twins_bank as TB


def _row(rid):
    with resources.files("vernier").joinpath("data/frontier.jsonl").open() as fh:
        for line in fh:
            r = json.loads(line)
            if r["id"] == rid:
                return r
    pytest.skip(f"atlas row {rid} not shipped")


def test_nearest_bin_term_is_tight():
    """A constant nearest-bin residual 1/(2P) over a segment: retained |<e^{i phi}>|^2 = sinc^2(pi/(2P)), and the law's
    P term cos^2(pi/(P sqrt 12)) does not exceed it (the C-4 sigma is a valid bound for that residual)."""
    for P in (2, 4, 8, 16, 32, 64):
        x = math.pi / (2 * P)
        ret = (math.sin(x) / x) ** 2                         # exact |<exp(2 pi i tau / (2P))>|^2, tau in [-1/2, 1/2]
        assert math.cos(PL.sigma_e(P, 0.0, 0.0)) ** 2 <= ret


@pytest.mark.parametrize("rid", ["n4-cert-102", "smb-b2500_It_1Ct_wopt"])
def test_exec_sigma_uses_plan_P_and_not_design(rid):
    r = _row(rid)
    plan, prm = r["plan"], r["params"]
    st_x = PL.plan_ladder_stages(plan, params=prm)
    st_d = PL.plan_ladder_stages(plan, params=prm, sigma_mode="design")
    specs = {s["id"]: s for s in plan["spectra"]}
    for k, s in enumerate(plan["stages"]):
        if st_x[k]["sigma"] == 0.0:
            continue
        sp = specs[s["spectra"]]
        g = PL.exec_provider_geom(plan, sp)
        assert g["P"] == sp["P"]
        assert st_x[k]["sigma"] >= PL.sigma_e(sp["P"], 0.0, 0.0) - 1e-15
        assert st_x[k]["sigma"] >= st_d[k]["sigma"]          # the design P_f / P_ss (> executed P) gave smaller sigma
    # params no longer change the executed sigma
    st_np = PL.plan_ladder_stages(plan, params=None)
    assert [s["sigma"] for s in st_np] == [s["sigma"] for s in st_x]


def test_c4_certificate_not_above_c2():
    r = _row("n4-cert-102")
    c = PL.c1_c2_depth(r["plan"], float(r["D"]), params=r["params"])
    assert c["applied"] and c["D_cert"] <= float(r["D"])
    assert c["D_cert"] < 100.0                                # executed coarse/fine P: well below the C-2 value 114.96


def _n_tiles(plan):
    off = TB.per_tile_offsets(plan)
    if off is not None:
        return off[-1]
    lo, hi = TB.box_bounds(plan["box"])
    t = plan["prep"].get("tile", {})
    n = 1
    for d, key in enumerate(("df_hz", "dfd", "dfdd")):
        n *= TB._ncells(hi[d] - lo[d], float(t.get(key) or 0.0))
    return n


def _check_widths(plan, n_sample=600):
    wfd, wfdd = PL.tile_width_bounds(plan)
    n = _n_tiles(plan)
    ids = sorted({int(x) for x in np.linspace(0, n - 1, n_sample)} | {0, n - 1})
    for t in TB.plan_tiles(plan, ids):
        assert t["fd"][1] - t["fd"][0] <= wfd * (1 + 1e-12)
        assert t["fdd"][1] - t["fdd"][0] <= wfdd * (1 + 1e-12)
    return wfd, wfdd


def test_tile_width_bounds_rect_and_per_tile():
    r = _row("n4-cert-102")
    plan = copy.deepcopy(r["plan"])
    wfd, wfdd = _check_widths(plan)
    assert wfd > 0 and wfdd > 0
    # per-tile version of the same box with fd tiling: every sampled tile inside the bound
    pt = copy.deepcopy(plan)
    pt["box"]["rect_at_fmax"] = "per_tile"
    pt["prep"]["tile"] = dict(pt["prep"]["tile"], df_hz=0.0689, dfd=1.1252872093050053e-09)
    pt["prep"]["tile"].pop("dfdd", None)
    _check_widths(pt)


def test_y_bound_covers_fill_columns_spacing():
    """y (spacing x T^2) >= the spacing fill_columns sets on any tile: (fd width + 2 max|fdd - fdd_c| t_max) / n_col."""
    r = _row("n4-cert-102")
    plan = r["plan"]
    w0, w1 = plan["data"]["window_gps"]
    ref = plan["box"]["ref_time_gps"]
    for sp in plan["spectra"]:
        g = PL.exec_provider_geom(plan, sp)
        T = sp["T_seg"]
        n = int(math.floor((w1 - w0) / T + 1e-9))
        t_mid = [w0 + 0.5 * (w1 - w0 - n * T) - ref + (i + 0.5) * T for i in range(n)]
        tmax = max(abs(t) for t in t_mid)
        assert tmax <= g["tmax"] + 1e-6
        for t in TB.plan_tiles(plan, [0, 1, 2]):
            sp_fd = ((t["fd"][1] - t["fd"][0]) + (t["fdd"][1] - t["fdd"][0]) * tmax) / max(1, sp["cols"]["fd"])
            assert sp_fd * T * T <= g["y"] * (1 + 1e-12)


# ---------------------------------------------------------------- C-5: window antenna factor (antenna_window.py)
def test_window_factor_bounds_every_orientation():
    """6-h prefix vs 1-day read window at G347.3: r = lambda_min(mbar_W^-1 mbar_k) is a lower bound of the
    stage's per-second non-centrality ratio for random (cos iota, psi, phi0)."""
    from vernier import antenna_window as AW
    from vernier.antenna_ab import _patterns, retained_lower
    ra, dec, t0 = 4.509371, -0.695189, 1200300463.0
    dets = ["H1", "L1"]
    pats = _patterns(dets, ra, dec, t0, t0 + 86400.0)
    mW, _ = AW._window_matrix(pats, dets, [(t0, t0 + 86400.0)])
    mk, _ = AW._window_matrix(pats, dets, [(t0, t0 + 21600.0)])
    r = retained_lower(mW, mk)
    assert 0.0 < r < 0.5                                     # strong loss in the first 6 h at G347.3
    rng = np.random.default_rng(3)
    for _ in range(2000):
        ci, psi, phi = rng.uniform(-1, 1), rng.uniform(0, math.pi), rng.uniform(0, 2 * math.pi)
        Ap, Ax = 0.5 * (1 + ci * ci), ci
        A = np.array([[Ap * math.cos(2 * psi), -Ax * math.sin(2 * psi)], [Ap * math.sin(2 * psi), Ax * math.cos(2 * psi)]])
        v = A @ np.array([math.cos(phi), math.sin(phi)])
        w = A @ np.array([-math.sin(phi), math.cos(phi)])
        num = v @ mk @ v + w @ mk @ w
        den = v @ mW @ v + w @ mW @ w
        assert num >= r * den * (1 - 1e-9)


def test_window_factor_one_for_full_window_stages():
    from vernier import antenna_window as AW
    r = _row("n4-cert-102")
    f = AW.plan_factors(r["plan"])
    assert f[-1][0] == 1.0 and f[-1][1]["full_window"]
    assert all(0.98 <= x <= 1.0 for x, _ in f)               # 1-yr ladder: daily modulation averages out
