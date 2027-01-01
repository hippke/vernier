# SPDX-License-Identifier: GPL-3.0-or-later
"""Joint orientation x offset (off-bin) law of per-detector power stages (vernier.offbin_law)."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import offbin_law as OB

DATA = Path(__file__).resolve().parents[2] / "python" / "vernier" / "data"


def _row(rid, fn="frontier.jsonl"):
    for line in open(DATA / fn):
        r = json.loads(line)
        if r["id"] == rid:
            return r
    raise KeyError(rid)


def test_shifted_table_is_lower_bound_of_shift():
    hx = 0.01
    r = np.arange(200) * hx
    W = np.minimum.accumulate(np.sinc(r + hx) ** 2)     # cell i = [i hx, (i+1) hx): its minimum (right end)
    d = 0.083
    W1 = OB.shifted_table(W, hx, d, r_cut=1.0, floor=0.0)
    m = OB.shift_cells(d, hx)
    assert m == 9
    # every cell value <= the table at r + delta anywhere in the cell, and <= the unshifted value
    for i in range(len(W) - m - 1):
        assert W1[i] <= W[i] + 1e-15
        top = r[i] + hx + d                                  # every r in cell i has r + delta <= top
        assert W1[i] <= np.sinc(min(top, 0.999)) ** 2 + 1e-12 or W1[i] == 0.0
    assert np.all(W1[(np.arange(len(W)) + 1) * hx > 1.0 + 1e-12] == 0.0)


def test_psi_scale_capped():
    rho = np.array([[0.0, 0.5, 0.99, 1.0]])
    out = OB.psi_scale(rho, 0.995, 0.2)
    s2 = (math.sin(math.pi * 0.2) / (math.pi * 0.2)) ** 2
    assert out[0, 0] == 0.0
    assert abs(out[0, 1] - (0.995 * 0.5 - OB.EPS_REG) / s2) < 1e-12
    assert out.max() <= 1.0


def test_counterexample_product_law_overstates():
    """n3-cert-000 stage 0 (sc_a 11.3 ks): worst orientation at a common 1/4-bin offset keeps < 0.7 of rho W."""
    p = _row("n3-cert-000")["plan"]
    tab = OB.stage_tables(p, 0, y_max=0.0)
    xs = tab["xs"]
    ix = int(np.argmin(np.abs(xs - 0.25)))
    Q = tab["Q"].astype(complex)
    w = tab["win"]["bin"]
    lw = OB._pencil_min(w["NM"][0, ix], Q)
    assert lw / w["W"][0, ix] < 0.7
    # mirror-pair mean is not below the product law
    lp = OB._pencil_min(w["NM"][0, ix].real.astype(complex), Q)
    assert lp / w["W"][0, ix] > 0.99


def test_shift_law_n2_row():
    rec = OB.stage_law(_row("n2-cert-000")["plan"], 0)
    assert rec["target_met"] and rec["kappa_1"] >= OB.KAPPA_TARGET
    assert 0.05 <= rec["delta"] <= 0.15          # ~ 2 T_seg / T_sid = 0.099 for 4251 s
    assert rec["r_cut"] >= 0.75


def test_twins_path_fails_closed(monkeypatch):
    from vernier import am_capture as AM

    class St:
        def __init__(self, k):
            self.k, self.L = k, 1.0
    p = _row("n2-cert-000")["plan"]

    class Model:
        stages = [St(0)]
    with pytest.raises(OB.NotCertifiable):
        AM.apply_to_model(Model(), p)
    monkeypatch.setenv("VERNIER_OFFBIN", "off")
    m = AM.apply_to_model(Model(), p)
    assert m.stages[0].L < 1.0
