# SPDX-License-Identifier: GPL-3.0-or-later
"""Parent-frame child patterns (enclosure "pattern") and their certified offset law.

A pattern stage k evaluates, for each parent p, the k children nearest (on the refined Z^3 grid gen_c / M) to
p + gen_c o_j, j = 1..k (o_j: fixed offsets in the child lattice's c space, plan bank.pattern.offsets). The rule
child of a source theta is the nearest pattern child in the stage-k metric. The parent's random shift makes
v = gen_p_cell^-1 (theta - p) uniform on the A3* Voronoi cell V (|v_i| <= 1, |v0 +- v1 +- v2| <= 3/2; for
orient='111' parents gen_p_cell = gen_p S^-1), so with A = U_c gen_c / sqrt(mu_c) (U_c: Cholesky factor of the
stage-k metric) and K = gen_c^-1 gen_p_cell:
    t = mismatch / mu_c <= min_j |A (K v - o_j - e_j)|^2,   |A e_j| <= e_max = ||A||_2 sqrt(3) / (2 M)
(e_j: rounding to the fine Z^3 grid). The certified law is a lower bound F(t) <= P(t_rule <= t) from an adaptive box
partition of [-1, 1]^3: per box B t <= (min_j max_{corners x of B} |A K x - A o_j| + e_max)^2 (|w - o_j|^2 is
convex, so its maximum over the parallelepiped A K B is at a corner; the rule child is the nearest one);
boxes are refined while the bound exceeds the box's lower bound (min_j |A K c - A o_j| - r_B)^2 by more than tol,
r_B = ||A K||_2 sqrt(3) h / 2; weight = vol(B) minus the exact volumes cut off by each of the
8 diagonal half-spaces (union bound), divided by vol(V) = 4. Floating-point margins: t * (1 + 1e-9) + 1e-12, weights
* (1 - 1e-9). The missing mass 1 - F(t_max) is counted as a miss by the certifier. The same partition gives
t_max = max over boxes of the bound: the certified enclosure of a pattern parent in the next stage (mu_c t_max)."""
import itertools
import math

import numpy as np

S8 = np.array(list(itertools.product((1.0, -1.0), repeat=3)))
VOL_V = 4.0
_SINV_111 = np.array([[0.5, 0.0, 1.5], [0.5, 1.0, -1.5], [-0.5, 0.0, 0.5]])


def bcc_sample(n, rng):
    out = []
    while sum(len(o) for o in out) < n:
        x = rng.uniform(-1, 1, size=(4 * n, 3))
        out.append(x[np.abs(x).sum(1) <= 1.5])
    return np.concatenate(out)[:n]


def _cut_vol(lo, h, c):
    """vol{u in prod_i [lo_i, lo_i + h] : sum u > c} for rows lo (n, 3)."""
    s0 = lo.sum(1)
    inside = np.zeros(len(lo))
    for J in range(4):
        inside += (-1) ** J * math.comb(3, J) * np.maximum(0.0, c - s0 - J * h) ** 3 / 6.0
    return h ** 3 - inside


def _box_weights(c, h):
    w = np.full(len(c), h ** 3)
    for s in S8:
        u_lo = c * s - 0.5 * h
        m = (u_lo + h).sum(1) > 1.5
        if m.any():
            w[m] -= _cut_vol(u_lo[m], h, 1.5)
    return np.maximum(w, 0.0)


def _may_meet_v(c, h):
    keep = np.ones(len(c), bool)
    for s in S8:
        keep &= ((c * s).sum(1) - 1.5 * h) <= 1.5
    return keep


def cdf_lb(AK, AO, e_max=0.0, tol=0.05, n0=16, max_level=8, nq=800, chunk=20000, max_boxes=6_000_000):
    """(t_grid, F, info): certified CDF lower bound of t = min_j |AK v - AO_j|^2 (+ rounding), v uniform on V."""
    AK = np.asarray(AK, float)
    AO = np.asarray(AO, float)
    nK = float(np.linalg.norm(AK, 2)) * math.sqrt(3.0)
    h = 2.0 / n0
    g = (np.arange(n0) + 0.5) * h - 1.0
    c = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3)
    c = c[_may_meet_v(c, h)]
    ts, ws = [], []
    level = 0
    while len(c):
        r = 0.5 * h * nK
        Ds = (S8 * (0.5 * h)) @ AK.T                       # corner offsets of the box image (8, 3)
        Dn = (Ds ** 2).sum(1)
        dmin = np.empty(len(c))
        dmax = np.empty(len(c))
        for a in range(0, len(c), chunk):
            u = c[a:a + chunk] @ AK.T
            diff = u[:, None, :] - AO[None, :, :]                         # (n, k, 3)
            d2 = (diff ** 2).sum(2)
            dmin[a:a + chunk] = np.sqrt(d2.min(1))
            # exact max of the convex |w - o_j|^2 over the box image (a corner), then the nearest-j bound
            cm = (2.0 * np.einsum("nkd,sd->nks", diff, Ds) + Dn[None, None, :]).max(2)
            dmax[a:a + chunk] = np.sqrt(np.maximum(d2 + cm, 0.0).min(1))
        t_hi = (dmax + e_max) ** 2 * (1 + 1e-9) + 1e-12
        t_lo = np.maximum(0.0, dmin - r) ** 2
        gap = t_hi - t_lo
        fin = (gap <= tol) | (level >= max_level)
        nref = int((~fin).sum())
        if 8 * nref > max_boxes:
            # memory guard: refine only the boxes with the largest gaps; the others keep their (valid) bound
            idx = np.flatnonzero(~fin)
            keep = idx[np.argsort(-gap[idx])[: max_boxes // 8]]
            fin = np.ones(len(c), bool)
            fin[keep] = False
        ts.append(t_hi[fin])
        ws.append(_box_weights(c[fin], h))
        c = c[~fin]
        if not len(c):
            break
        h *= 0.5
        offs = np.array(list(itertools.product((-0.5, 0.5), repeat=3))) * h
        c = (c[:, None, :] + offs[None, :, :]).reshape(-1, 3)
        c = c[_may_meet_v(c, h)]
        level += 1
    t_all = np.concatenate(ts)
    w_all = np.concatenate(ws) / VOL_V * (1 - 1e-9)
    t_max = float(t_all.max())
    tg = np.linspace(0.0, max(t_max, 1.0), nq + 1)
    o = np.argsort(t_all)
    cw = np.cumsum(w_all[o])
    idx = np.searchsorted(t_all[o], tg, side="right")
    F = np.where(idx > 0, cw[np.clip(idx - 1, 0, None)], 0.0)
    F = np.clip(np.maximum.accumulate(F), 0.0, 1.0)
    return tg, F, {"mass": float(w_all.sum()), "t_max": t_max, "levels": level, "n_boxes": int(len(t_all))}


def stage_geometry(plan, k, coarse=True):
    """(A, K, M): A = U_c gen_c / sqrt(mu_c) and K = gen_c^-1 gen_p_cell for stage k of the plan (coarse child gen)."""
    from . import twins_bank as tb
    st, ps = plan["stages"][k], plan["stages"][k - 1]
    gk, gp_ = tb.plan_bank_geom(plan, k), tb.plan_bank_geom(plan, k - 1)
    gc, _ = tb.lattice_gen(st, "a3star", gk.get("f_bin_hz", 0.0), gk.get("t_centre", 0.0))
    pb = ps["bank"]
    if pb["kind"] == "children" and pb.get("enclosure") == "pattern":
        # stack2 review: the rule cell of a pattern parent is the nearest-pattern-child region (radius mu t_max), not
        # the A3* Voronoi cell this law integrates over (the former gp / M branch certified t_max ~ 1e-3); the plan
        # decoder refuses this combination too (plan.c semantics)
        raise ValueError(f"stage {k}: pattern children of a pattern stage are not supported (use minkowski_ellipsoid)")
    plk = pb.get("lattice", pb["kind"]) if pb["kind"] == "children" else pb["kind"]
    if plk != "a3star":
        raise ValueError(f"stage {k}: pattern children need an a3star parent lattice")
    gp, _ = tb.lattice_gen(ps, plk, gp_.get("f_bin_hz", 0.0), gp_.get("t_centre", 0.0))
    gp = np.array(gp, float)
    if tb.bank_orient(pb):
        # [111]-oriented A3* parent (VN_A3_M111 = R S): parent Voronoi cell is (gen_p S^-1) V
        gp = gp @ _SINV_111
    U = np.array(tb.chol_upper(tb.stage_metric(st, st["bank"]["metric"], gk.get("t_centre", 0.0)), 3))
    gc = np.array(gc, float)
    A = U @ gc / math.sqrt(float(st["bank"]["mu"]))
    K = np.linalg.solve(gc, gp)
    M = int(st["bank"].get("pattern", {}).get("M", 1)) if st["bank"].get("enclosure") == "pattern" else 1
    return A, K, M


def law_for_offsets(A, K, O, M, tol=0.1):
    e_max = float(np.linalg.norm(A, 2)) * math.sqrt(3.0) / (2.0 * M) if M > 0 else 0.0
    return cdf_lb(A @ K, np.asarray(O, float) @ A.T, e_max=e_max, tol=tol)


def kmeans_offsets(A, K, k, n=40000, seed=3, restarts=4):
    """k-means centroids of A K V (the stage-k metric frame), returned in the child c space (offsets o_j)."""
    from scipy.cluster.vq import kmeans2
    rng = np.random.default_rng(seed)
    X = bcc_sample(n, rng) @ (A @ K).T
    best = None
    for r in range(restarts):
        C, lab = kmeans2(X, k, iter=200, minit="++", seed=seed + r)
        d = ((X - C[lab]) ** 2).sum(1).mean()
        if best is None or d < best[0]:
            best = (d, C)
    return np.linalg.solve(A, best[1].T).T


def offset_atoms(tg, F):
    w = np.diff(np.concatenate([[0.0], F]))
    keep = w > 0
    return tg[keep], w[keep]


def offset_atoms_from_law(law):
    """(t, w) atoms of a pattern StageLaw (stored in law.offset_atoms by plan_stage_law)."""
    return law.offset_atoms


_CACHE = {}


def plan_stage_law(plan, k, sigma=0.0, tol=0.1):
    """StageLaw of a pattern stage (retained power under vernier.retained, t from the certified CDF) and
    the certified t_max; checks the plan's bank.pattern.t_max >= the certified one."""
    from . import retained as _retained
    from . import twins_bank as _tb
    from .twins import StageLaw
    st = plan["stages"][k]
    pat = st["bank"]["pattern"]
    key = (json_key(plan, k), float(tol))
    if key not in _CACHE:
        A, K, M = stage_geometry(plan, k)
        tg, F, info = law_for_offsets(A, K, pat["offsets"], M, tol=tol)
        _CACHE[key] = (tg, F, info)
    tg, F, info = _CACHE[key]
    if float(pat.get("t_max", 0.0)) < info["t_max"]:
        raise ValueError(f"stage {k}: pattern t_max {pat.get('t_max')} below the certified {info['t_max']}")
    mu = float(_tb.stride_mu(st))
    t, w = offset_atoms(tg, F)
    r = _retained.retained(mu, t, sigma)
    law = StageLaw(r=r, w=w, lemma="pattern law (nearest pattern child; certified box partition)",
                   offset_law="pattern_cdf_lb",
                   describe=f"pattern k={len(pat['offsets'])} M={pat.get('M')} mu={mu} sigma={sigma}",
                   lattice_params={"mu": mu, "sigma": float(sigma), "t": t, "law": _retained.current()})
    law.offset_atoms = (t, w)
    return law, info


def json_key(plan, k):
    import hashlib
    import json
    st = plan["stages"][k]
    blob = json.dumps([plan["stages"][k - 1], st, plan["box"], plan["data"], plan["spectra"]], sort_keys=True)
    return hashlib.sha256(blob.encode()).hexdigest()


def make_pattern_stage(plan, k, n_pattern, M=64, tol=0.1, seed=3):
    """Convert stage k of a plan (A3* children of an A3* parent) into a pattern stage with n_pattern k-means
    offsets; sets bank.pattern {M, offsets, t_max}, m_max = n_pattern, the cluster radius of the stage's select in
    fine units, and returns the law info. The next stage's enclosure must then be minkowski_ellipsoid."""
    A, K, _ = stage_geometry(plan, k)
    O = kmeans_offsets(A, K, n_pattern, seed=seed)
    tg, F, info = law_for_offsets(A, K, O, M, tol=tol)
    b = plan["stages"][k]["bank"]
    b["enclosure"] = "pattern"
    b["pattern"] = {"M": int(M), "offsets": [[float(v) for v in o] for o in O],
                    "t_max": float(info["t_max"]) * (1 + 1e-6)}
    b["m_max"] = int(n_pattern)
    cap = plan["stages"][k]["select"].get("cap")
    if cap is not None:
        cap["cluster_radius"] = [2 * int(M)] * 3
    if k + 1 < len(plan["stages"]):
        nb = plan["stages"][k + 1]["bank"]
        if nb.get("enclosure") == "exact_cell":
            nb["enclosure"] = "minkowski_ellipsoid"
    return {"t_grid": tg, "F": F, **info}
