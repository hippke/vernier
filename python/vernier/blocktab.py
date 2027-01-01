# SPDX-License-Identifier: GPL-3.0-or-later
"""Shared block table of a COH_SEGCOMB rec children stage (plan option ``combine.blocktab``, APPROXIMATE,
opt-in, CPU; src/combine/coh_segcomb.c blocktab_list).

Children are grouped by their own (fd, fdd) bins of width twice the drift bound (so a group's drift half-range is below it) and by
frequency bins of 256 cells; per block a group reads the block 2F of its reference drift (the group's range midpoints)
at the nearest cell of a grid with P cells per 1 / T_k, offset by u_g ~ U[0, 1) per block (shift "per_block").
Every read is a genuine block 2F at a valid template, so the null law (chi2_4N) is unchanged; the signal loss enters
the certificate as a capture term (offline certification tool on the joint N3 family certifier; certify below).

``apply(plan)`` sets the option on the first eligible stage (k >= 1, COH_SEGCOMB rec, children bank with win and
step, G >= min_G) with the drift bound (win + 1) step per axis, the bound the certificate uses."""
import copy
import math

__all__ = ["apply", "eligible_stage", "drift_bounds"]


def drift_bounds(stage):
    """(hr_fd, hr_fdd) of a children stage: (win + 1) step on the fd and fdd axes of the stage's own lattice."""
    b = stage["bank"]
    win, step = b["win"], b["step"]
    return (win[1] + 1) * step[1], (win[2] + 1) * step[2]


def eligible_stage(plan, min_G=16):
    """Index of the first COH_SEGCOMB rec children stage with G >= min_G (and win, step on 3 axes), else None."""
    for k, st in enumerate(plan["stages"]):
        c, b = st["combine"], st["bank"]
        if (k >= 1 and c["kind"] == "COH_SEGCOMB" and c.get("variant") == "rec" and c.get("G", 1) >= min_G
                and b.get("kind") == "children" and len(b.get("win", [])) == 3 and len(b.get("step", [])) == 3):
            return k
    return None


def apply(plan, P=16, shift="per_block", min_G=16, k=None):
    """Copy of ``plan`` with combine.blocktab on stage k (default: eligible_stage). Raises ValueError if none."""
    q = copy.deepcopy(plan)
    k = eligible_stage(q, min_G) if k is None else k
    if k is None:
        raise ValueError("no COH_SEGCOMB rec children stage with G >= %d" % min_G)
    hr_fd, hr_fdd = drift_bounds(q["stages"][k])
    q["stages"][k]["combine"]["blocktab"] = {"P": int(P), "shift": shift, "hr_fd": float(hr_fd),
                                             "hr_fdd": float(hr_fdd)}
    return q


# ---- certificate: capture factor of a blocktab stage (public certifier) -------------------------------------------
CAPTURE_LAW = ("blocktab capture: kappa = sinc^2(pi w) (worst cell offset w = 1/(2P) cycles per block) x "
               "(1 - (sd_lin + sd_cub)^2) (reference-drift phase: sd_lin = pi a / sqrt(180), a = (hr_fd + hr_fdd |t_g|) "
               "Tg^2; sd_cub = (pi/3) hr_fdd Tg^3 / sqrt(448)) - margin; product convention with the stage's offset "
               "law, as am_capture / antenna_ab")
CAPTURE_MARGIN = 1.0e-6


def _sinc2(x):
    return 1.0 if x == 0.0 else (math.sin(math.pi * x) / (math.pi * x)) ** 2


def stage_capture(plan, k):
    """Certified capture factor (kappa, record) of stage k's block table, (1.0, None) without one.

    Per block the read template differs from the child's by a frequency offset |R| <= w = 1/(2P) cycles (nearest cell;
    worst case, valid for shift 'none' and 'per_block') and by the group's reference drift: |nud_ref - nud_child| <=
    hr_fd + hr_fdd |t_g| (the executor runs a group exactly when its half-range exceeds the bound), |fdd_ref - fdd_child|
    <= hr_fdd. Frequency: |mean_u exp(2 pi i R u)|^2 = sinc^2(pi R) >= sinc^2(pi w). Drift: the phase error over the block
    is psi(u) = pi a u^2 + (pi/3) b u^3 (u in [-1/2, 1/2], a = d_nud Tg^2, b = d_fdd Tg^3) and |E e^{i psi}|^2 >= 1 -
    E(psi - c)^2 >= 1 - (sqrt(Var(pi a u^2)) + sqrt(E((pi/3) b u^3)^2))^2 with Var(u^2) = 1/180, E u^6 = 1/448.
    Both factors at their worst over the stage's blocks; the product is applied to the stage's non-centrality span."""
    st = plan["stages"][k]
    bt = (st.get("combine") or {}).get("blocktab")
    if bt is None:
        return 1.0, None
    hr_fd, hr_fdd = float(bt.get("hr_fd", 0.0)), float(bt.get("hr_fdd", 0.0))
    if not (hr_fd > 0.0 and hr_fdd > 0.0):
        raise ValueError(f"stage {k}: combine.blocktab without drift bounds hr_fd, hr_fdd > 0 is not certifiable")
    P = int(bt.get("P", 16))
    from . import gap_law as _gl
    ref = float(plan["box"]["ref_time_gps"])
    blocks = _gl.stage_segments(plan, k)
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    Tg = float(st["combine"].get("G", 1)) * float(sp["T_seg"])
    t_max = max(max(abs(a - ref), abs(b - ref)) for a, b, *_ in blocks) if blocks else 0.5 * float(st["L"])
    w = 0.5 / P
    k_f = _sinc2(w)
    a = (hr_fd + hr_fdd * t_max) * Tg * Tg
    b = hr_fdd * Tg ** 3
    sd = math.pi * a / math.sqrt(180.0) + (math.pi / 3.0) * b / math.sqrt(448.0)
    k_d = max(0.0, 1.0 - sd * sd)
    kappa = max(0.0, k_f * k_d - CAPTURE_MARGIN)
    rec = {"k": k, "P": P, "shift": bt.get("shift", "per_block"), "w_cycles": w, "freq": k_f, "drift": k_d,
           "drift_phase_a_cycles": a, "Tg": Tg, "t_max": t_max, "hr_fd": hr_fd, "hr_fdd": hr_fdd,
           "retained": kappa, "law": CAPTURE_LAW}
    return kappa, rec


def plan_capture(plan):
    """[(record)] of every blocktab stage, and the product of their factors."""
    recs, prod = [], 1.0
    for k in range(len(plan["stages"])):
        kap, rec = stage_capture(plan, k)
        if rec is not None:
            recs.append(rec)
            prod *= kap
    return recs, prod


def apply_to_model(model, plan):
    """Scale the non-centrality span L of every blocktab stage by its capture factor (records in model.blocktab)."""
    recs = []
    for st in model.stages:
        if st.k >= len(plan["stages"]):
            continue
        kap, rec = stage_capture(plan, st.k)
        if rec is None:
            continue
        st.L = st.L * kap
        recs.append(rec)
    model.blocktab = recs
    return model
