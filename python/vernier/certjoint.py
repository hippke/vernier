# SPDX-License-Identifier: GPL-3.0-or-later
"""Joint certificate-law knob set: certificate-law tightenings that passed a soundness review, behind one switch.

VERNIER_CERT_JOINT = "on" | "off"   (default: DEFAULT below)
VERNIER_CERT_JOINT_PARTS = comma list of parts to enable when the switch is on (default: all of PARTS)

Parts:
  ly    Lee-Yang / GHS equal-split bound of the subbin_avg/2 cross-term MGF (Lean PruneTree.SubbinCrossLY,
        concaveOn_tiltedLogMgf, chernoff_cross_uniform_ly). VERNIER_SUBBIN_LAW=v2_cosh / v2_ly force it off / on.
  dof4  gap_law counts a 1-detector fstat_seg segment with the 4 dof the executor emits (fstat_seg.c: power
        segments are active iff D > 1e-6 AB; COH_SEGCOMB groups assemble the full 2F), when the segment's
        single-detector antenna matrix over its covered data is non-degenerate with margin (D / AB >= DOF4_MIN_RATIO,
        1000x the executor's guard). Gap-aware (APPROXIMATE-class) certificates only.

Not switched here: condY/1 (vernier.condy_law, VERNIER_JOINT_LAW=condy/1) stays opt-in (1-5 min per certificate). The
SOUNDNESS fix for segments.select 'list' (gap_law.list_selection_reasons) is unconditional.
Rejected by the review (not implemented): a tighter COH_SEGCOMB law from intra-segment orthogonality of the residuals
(fails under the executed antenna-weighted F-statistic). Not implemented, pending a per-segment-sound offset law: a
hexagonal Voronoi law for INCOH_TREE stage 0 (N2/N3 families) and multi-column antenna 'f'. A per-segment random
fd-column shift (col_shift) is not included either (it changes the executed plan and needs injections)."""
import os

DEFAULT = "on"
PARTS = ("ly", "dof4")
DOF4_MIN_RATIO = 1e-3


def _parts():
    v = os.environ.get("VERNIER_CERT_JOINT_PARTS")
    if v is None:
        return set(PARTS)
    return {p.strip() for p in v.split(",") if p.strip()}


def enabled(part):
    if part not in PARTS:
        raise ValueError(f"unknown joint certificate-law part {part!r} (known: {', '.join(PARTS)})")
    if os.environ.get("VERNIER_CERT_JOINT", DEFAULT) != "on":
        return False
    return part in _parts()


def tag():
    """Certificate tag of the parts in force (empty string when none)."""
    on = [p for p in PARTS if enabled(p)]
    return "certjoint/1:" + "+".join(on) if on else ""
