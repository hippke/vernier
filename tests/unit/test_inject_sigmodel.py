# SPDX-License-Identifier: GPL-3.0-or-later
"""Test-only injector extensions (signal model): third spin-down fddd and a tabulated extra GW phase dphi.

- absent / zero extensions reproduce the cubic injector bit for bit (candidates and the content hash);
- a dphi table equal to 2 pi fddd t^4 / 24 reproduces the fddd injection (interpolation error only);
- a dphi table is deterministic and its content enters the W2 content hash;
- a large fddd costs power (the search model stays cubic).
"""
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, run as runmod

T0 = accept.T0_DIR
PLANS = Path(__file__).resolve().parents[1] / "t0" / "plans"
need_t0 = pytest.mark.skipif(not (T0 / "inj.json").exists(), reason=f"benchmark/T0 not found at {T0}")


def _run(tmp, name, plan, data, inj):
    r = runmod.run(plan, data, out_dir=tmp / name, uncertified=True, inject=[inj])
    return dict(np.load(tmp / name / "candidates.npz")), r


def _peak(c):
    return float(np.max(c["stat"])) if c["stat"].size else 0.0


@pytest.mark.external_data
@need_t0
def test_sigmodel_extensions(tmp_path):
    inj = dict(json.loads((T0 / "inj.json").read_text())["injections"]["loudC"])
    plan = json.loads((PLANS / "t0_fstat_seg_C.plan.json").read_text())
    data = accept.t0_data_desc(0, "noise")
    tref = float(plan["box"]["ref_time_gps"])

    c0, r0 = _run(tmp_path, "c0", plan, data, inj)
    # zero extensions: bit-identical, same content hash (out_dir naming / checkpoints unchanged)
    cz, rz = _run(tmp_path, "cz", plan, data, dict(inj, fddd=0.0, dphi=None))
    for k in c0:
        assert np.array_equal(c0[k], cz[k]), k
    H = lambda x: runmod.normalise_inject([x], tref, "base")[1]
    assert H(inj) == H(dict(inj, fddd=0.0, dphi=None))

    # fddd vs the same phase as a table (5-min spacing over the read span +- margin)
    T = float(plan["data"]["T_read"])
    fddd = 4.0 * 24.0 / (T / 2.0) ** 4          # 4 cycles of t^4 phase at the span edges
    dt = 300.0
    t = np.arange(-T, T + dt, dt)
    tab = 2.0 * np.pi * fddd * t ** 4 / 24.0
    cf, rf = _run(tmp_path, "cf", plan, data, dict(inj, fddd=fddd))
    ct, rt = _run(tmp_path, "ct", plan, data, dict(inj, dphi=tab, dphi_t0_gps=tref + t[0], dphi_dt=dt))
    assert H(dict(inj, fddd=fddd)) != H(inj)
    pf, pt, p0 = _peak(cf), _peak(ct), _peak(c0)
    assert abs(pf - pt) <= 2e-3 * max(pf, 1.0), (pf, pt)
    assert pf < 0.9 * p0, (pf, p0)

    # determinism of a table run; the table content enters the content hash
    cp1, rp1 = _run(tmp_path, "cp1", plan, data, dict(inj, dphi=np.full(4, np.pi), dphi_t0_gps=tref, dphi_dt=1.0))
    cp2, rp2 = _run(tmp_path, "cp2", plan, data, dict(inj, dphi=np.full(4, np.pi), dphi_t0_gps=tref, dphi_dt=1.0))
    for k in cp1:
        assert np.array_equal(cp1[k], cp2[k]), k
    xp = dict(inj, dphi=np.full(4, np.pi), dphi_t0_gps=tref, dphi_dt=1.0)
    assert H(xp) == H(dict(xp)) and H(xp) != H(inj)
    assert H(xp) != H(dict(xp, dphi=np.full(4, 0.5 * np.pi)))
