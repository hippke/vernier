# SPDX-License-Identifier: GPL-3.0-or-later
"""Executed-geometry certificates and the final threshold (mtf_fidelity.threshold_transfer): a certificate covers the same
executed geometry at a lower final threshold, and at a threshold up to 1.6e-5 higher with depth x (1 - 5e-5)."""
import copy

import numpy as np
import pytest
from scipy import stats

from vernier import mtf_fidelity as MF
from vernier import n2_fidelity as N2


def test_up_transfer_inequality():
    """P(chi'^2_4(lam / f^2) < x (1 + r)) <= P(chi'^2_4(lam) < x) for every lam over the admitted thresholds."""
    lam = np.geomspace(1e-4, 5e4, 4000)
    for x in (60.0, 85.0, 100.0, 140.0, 200.0):
        a = stats.ncx2.cdf(x, 4, lam)
        b = stats.ncx2.cdf(x * (1 + MF.X_UP_REL), 4, lam / MF.X_UP_D ** 2)
        assert np.all(b <= a + 1e-13), x


def test_factors():
    assert MF.threshold_transfer(90.0, 90.0) == MF.threshold_transfer(80.0, 90.0) == 1.0
    assert MF.threshold_transfer(90.0 * (1 + 1e-5), 90.0) == MF.X_UP_D
    assert MF.threshold_transfer(90.0 * (1 + 2e-5), 90.0) is None
    assert MF.threshold_transfer(90.0 * (1 + 1e-5), 90.0, dof=8) is None


@pytest.mark.parametrize("rid", ["n3-cert-006", "sl_p05_n2_k6_t_1"])
def test_only_the_final_threshold_transfers(atlas_by_id, rid):
    """The conformed plan of a row: proven at its own, a lower and a slightly higher final threshold; another intermediate
    threshold or a clearly higher final one is another executed plan."""
    from vernier import planner_adapters as PA, planner_shapes as PS, prices
    row = atlas_by_id[rid]
    ev = PA.AtlasShapeAdapter(row["shape"]).evaluate({"atlas_row": row}, 1e40, PS.ATLAS_BOX, PS.REF_DATA_LAYOUT,
                                                     prices.resolve_table("paper-V2"), objective="b_incl",
                                                     max_ram_bytes=59 * 2 ** 30)
    plan = ev["plan"]
    fid = MF if row["shape"] == "mtf" else N2

    def run(k, f):
        p = copy.deepcopy(plan)
        p["stages"][k]["select"]["x"] *= f
        D, rec = fid.certificate_adjust(p, 30.0, win=1.0, d_start=30.0)
        return D, str(rec.get("transfer"))
    D0, t0 = run(-1, 1.0)
    assert t0.startswith("proven")
    D1, t1 = run(-1, 1 - 1e-4)
    D2, t2 = run(-1, 1 + 1e-6)
    assert t1.startswith("proven") and t2.startswith("proven") and D1 >= D2 >= D1 * MF.X_UP_D * (1 - 1e-9) and D1 >= D0 * (1 - 1e-9)
    p = copy.deepcopy(plan)
    p["stages"][0]["select"]["x"] *= 1 - 1e-4
    q = copy.deepcopy(plan)
    q["stages"][-1]["select"]["x"] *= 1.5
    if fid is MF:
        assert MF._transfer_entry(rid, q)[0] is None
        assert MF._transfer_entry(rid, p)[0] is None and not run(0, 1 - 1e-4)[1].startswith("proven")
    else:
        assert N2._transfer_entry(rid, N2.lattice_key(q))[0] is None
        assert N2._transfer_entry(rid, N2.lattice_key(p))[0] is None
