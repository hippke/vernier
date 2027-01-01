#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Pooled refit of stored upper-limit rows by seed replay of the injection draws (G347.3-0.5 and Cas A; Vela Jr: refit_vj.py).

For every stored row the injections of each level are replayed from the run's seed (same draw order as the injection
harness); each injection gets an antenna/orientation factor g (time-averaged a^2, b^2, ab per detector over the science
segments, noise-weighted by 1/S_det, times the unmasked fraction of its Doppler-shifted frequency track in each detector's
static line masks), normalised so that the isotropic mean of an unmasked signal is 1.
Detection model (conditional on g): p_i = Phi(s (ln(h0_i^2 g_i) - mu_band)), s pooled per target, mu per band, optional lapse.
Likelihood: Poisson-binomial of k_det per level (only the stored counts are used). h0_95: E_pop[p] = 0.95 over isotropic
orientations x the band's replayed tracks (mask fractions). CI: parametric bootstrap (s fixed).

usage: refit.py <target> [--lapse X] [--nboot N] --out file.json   target in g347, casa
(the published files: ul/g347/pooled_refit.json, ul/casa/pooled_refit.json; default --nboot 200)."""
import argparse, glob, hashlib, json, math, sys
from pathlib import Path
import numpy as np
from scipy.special import ndtr

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import paperpaths as P  # noqa: E402
ROOT = Path(P.UL)
DATA = Path(P.DATA) / "o4a"
LINES = json.loads((DATA / "line_masks.json").read_text())
SEGS = json.loads((DATA / "segments.json").read_text())
ASD = {}
for rows in json.loads((DATA / "asd_1hz.json").read_text()).values():
    for r in rows:
        ASD[int(round(r["f_lo"]))] = r
TREF = 1379215818.0

TARGETS = {
    "g347": dict(rows=sorted(glob.glob(str(ROOT / "g347/rows/ul_rerun_w*.jsonl"))), timing="timing_g347.npz",
                 wedge_tau=50492160000.0, run="smb-b2300_It_3Ct_wopt"),
    "casa": dict(rows=sorted(glob.glob(str(ROOT / "casa/rows/ul_rerun_w*.jsonl"))), timing="timing_casa.npz",
                 wedge_tau=9467280000.0, run="n4-cert-040@210"),
}


# ------------------------------------------------------------------------------------------------------------------
def load_timing(fn):
    z = np.load(DATA / fn)
    out = {}
    for i in range(int(z["n_tables"])):
        det = str(z[f"{i}_detector"])
        t = float(z[f"{i}_t0_gps"]) + float(z[f"{i}_dt"]) * np.arange(z[f"{i}_a"].size)
        seg = np.array(SEGS["detectors"][det]["segments"], float)
        ins = np.zeros(t.size, bool)
        j = np.searchsorted(seg[:, 0], t, side="right") - 1
        ok = j >= 0
        ins[ok] = t[ok] < seg[j[ok], 1]
        a, b, dd = z[f"{i}_a"][ins], z[f"{i}_b"][ins], z[f"{i}_ddelay"][ins]
        sub = slice(None, None, 30)                 # 1-h grid for the track/mask fraction
        out[det] = dict(a2=float(np.mean(a * a)), b2=float(np.mean(b * b)), ab=float(np.mean(a * b)),
                        t=t[ins][sub], dd=dd[sub], a=a[sub], b=b[sub])
    return out


def mask_intervals(det):
    iv = np.array(sorted(LINES[f"{det}_static_merged"]), float)
    return iv


MASKS = {d: mask_intervals(d) for d in ("H1", "L1")}
MARGIN = 2.0 / 1800.0


def unmasked_frac(q, det, tim):
    T = tim[det]
    dt = T["t"] - TREF
    f = (q["f"] + q["fd"] * dt + 0.5 * q["fdd"] * dt * dt) * (1.0 + T["dd"])
    iv = MASKS[det]
    j = np.searchsorted(iv[:, 0], f + MARGIN, side="right") - 1
    hit = np.zeros(f.size, bool)
    ok = j >= 0
    hit[ok] = f[ok] - MARGIN <= iv[j[ok], 1]
    return 1.0 - hit.mean()


def g_factor(q, tim, w, um=None):
    """Received-power factor relative to the isotropic mean of an unmasked signal."""
    ci, psi = q["cosi"], q["psi"]
    Ap2, Ax2 = (0.5 * (1 + ci * ci)) ** 2, ci * ci
    c, s = math.cos(4 * psi), math.sin(4 * psi)       # cos^2 2psi = (1+c)/2, sin^2 2psi = (1-c)/2, 2 sin cos = s
    num = den = 0.0
    for det in ("H1", "L1"):
        T = tim[det]
        Fp2 = T["a2"] * 0.5 * (1 + c) + T["b2"] * 0.5 * (1 - c) + T["ab"] * s
        Fx2 = T["b2"] * 0.5 * (1 + c) + T["a2"] * 0.5 * (1 - c) - T["ab"] * s
        u = 1.0 if um is None else um[det]
        num += w[det] * u * (Ap2 * Fp2 + Ax2 * Fx2)
        den += w[det] * 0.8 * 0.5 * (T["a2"] + T["b2"])
    return num / den


# ------------------------------------------------------------------------------------------------------------------
def replay(row, tau, run):
    """Injections per level, same draw order as the kit (sample_injections + wedge redraw)."""
    f0 = int(row["f_lo"]); f1 = float(f0 + 1)
    seed = int(hashlib.sha256(run.encode()).hexdigest()[:8], 16) % 997
    rng = np.random.default_rng(20261221 + f0 * 1009 + seed)
    if tau:
        fd_lo, fd_hi = -f1 / tau, 0.0
        fdd_lo, fdd_hi = 0.0, 7.0 * fd_lo * fd_lo / float(f0)
        mask_both = []
    else:
        fd_lo, fd_hi, fdd_lo, fdd_hi, mask_both = row["_box"]
    out = []
    for lv in row["levels"]:
        n = lv["n"]
        margin = 0.025; span = (f1 - f0) - 2 * margin; slot = span / n; injs = []
        for i in range(n):
            fa = f0 + margin + i * slot + 0.12 * slot; fb = f0 + margin + (i + 1) * slot - 0.12 * slot
            fv = float(rng.uniform(fa, fb))
            for _ in range(8):
                if not any(a - 1e-3 <= fv <= b + 1e-3 for a, b in mask_both):
                    break
                fv = float(rng.uniform(fa, fb))
            fd = float(rng.uniform(fd_lo, fd_hi)) if fd_hi > fd_lo else float(fd_lo)
            fdd = float(rng.uniform(fdd_lo, fdd_hi)) if fdd_hi > fdd_lo else float(fdd_lo)
            ci = float(rng.uniform(-1, 1)); psi = float(rng.uniform(-0.25 * math.pi, 0.25 * math.pi)); rng.uniform(0, 2 * math.pi)
            injs.append(dict(f=fv, fd=fd, fdd=fdd, cosi=ci, psi=psi))
        if tau:
            for q in injs:
                q["fd"] = -float(rng.uniform(0.0, q["f"] / tau))
                q["fdd"] = float(rng.uniform(2.0 * q["fd"] ** 2 / q["f"], 7.0 * q["fd"] ** 2 / q["f"]))
        out.append(injs)
    return out


def velajr_box(row):
    raise NotImplementedError("Vela Jr: use refit_vj.py (it replaces this function)")
    f0 = int(row["f_lo"])
    b = [x for x in R.BANDS if x[1] <= f0 < x[2]][0]
    p = json.loads((DATA / "velajr_plans" / f"b{b[0]:02d}_{int(b[1]):03d}_{int(b[2]):03d}_plan.json").read_text())
    fd, fdd = p["box"]["fd"], p["box"]["fdd"]
    mh1, ml1, mboth, segs_h1, segs_l1 = R.subband_mask_stats(LINES, float(f0), float(f0 + 1))
    return (float(fd["lo"]), float(fd["hi"]), float(fdd["lo"]), float(fdd["hi"]), [])


# ------------------------------------------------------------------------------------------------------------------
def pb_logpmf(p, k):
    """log P(K = k) for K = sum of Bernoulli(p_i) (Poisson-binomial), p: (..., n) array -> (...)."""
    p = np.clip(p, 1e-12, 1 - 1e-12)
    sh = p.shape[:-1]
    n = p.shape[-1]
    dist = np.zeros(sh + (n + 1,)); dist[..., 0] = 1.0
    for i in range(n):
        pi = p[..., i:i + 1]
        dist[..., 1:] = dist[..., 1:] * (1 - pi) + dist[..., :-1] * pi
        dist[..., 0] *= (1 - p[..., i])
    return np.log(np.maximum(dist[..., k], 1e-300))


MU = np.linspace(-130.0, -100.0, 1201)          # ln(h0^2 g) grid


def band_ll(band, s, lapse=0.0, levels_mask=None):
    """log-likelihood over the mu grid for one band (sum over levels)."""
    ll = np.zeros(MU.size)
    for j, (x, k) in enumerate(zip(band["x"], band["k"])):
        if levels_mask is not None and not levels_mask[j]:
            continue
        p = (1 - lapse) * ndtr(s * (x[None, :] - MU[:, None]))
        ll += pb_logpmf(p, k)
    return ll


def h95_of(mu, s, gpop, lapse=0.0):
    """h0 with E_pop[p] = 0.95 (bisection in ln h0)."""
    lo, hi = 0.5 * (mu - math.log(np.median(gpop))) - 3.0, 0.5 * (mu - math.log(np.median(gpop))) + 6.0
    lg = np.log(gpop)
    for _ in range(60):
        m = 0.5 * (lo + hi)
        pe = (1 - lapse) * ndtr(s * (2 * m + lg - mu)).mean()
        if pe < 0.95:
            lo = m
        else:
            hi = m
    return math.exp(0.5 * (lo + hi)) if (1 - lapse) * ndtr(s * (2 * hi + lg - mu)).mean() >= 0.95 - 1e-6 else float("nan")


def prepare(target, use_mask=True, limit=0):
    cfg = TARGETS[target]
    tim = load_timing(cfg["timing"])
    rows = [json.loads(l) for fn in cfg["rows"] for l in open(fn) if l.strip()]
    rows = [r for r in rows if r.get("levels") and r.get("D95") and r.get("run", cfg["run"]) == cfg["run"]]
    dd = {}
    for r in rows:
        dd[int(r["f_lo"])] = r                     # last row per sub-band
    rows = [dd[k] for k in sorted(dd)]
    if limit:
        rows = rows[:limit]
    rng = np.random.default_rng(7)
    bands = []
    for r in rows:
        f0 = int(r["f_lo"])
        a = ASD.get(f0, {})
        w = {"H1": 1.0 / a.get("sqrt_sn_H1", 1.0) ** 2, "L1": 1.0 / a.get("sqrt_sn_L1", 1.0) ** 2}
        if not cfg["wedge_tau"]:
            r["_box"] = velajr_box(r)
        inj = replay(r, cfg["wedge_tau"], cfg["run"])
        xs, gs, ums = [], [], []
        for lv, injs in zip(r["levels"], inj):
            g = []
            for q in injs:
                um = {d: unmasked_frac(q, d, tim) for d in ("H1", "L1")} if use_mask else None
                ums.append(um)
                g.append(g_factor(q, tim, w, um))
            g = np.maximum(np.array(g), 1e-6)
            gs.append(g)
            xs.append(np.log(lv["h0"] ** 2 * g))
        # population: the band's tracks (mask fractions) x 25 isotropic orientations each
        gpop = []
        for um in ums:
            for _ in range(25):
                q = {"cosi": rng.uniform(-1, 1), "psi": rng.uniform(-0.25 * math.pi, 0.25 * math.pi)}
                gpop.append(g_factor(q, tim, w, um))
        bands.append(dict(f0=f0, row=r, x=xs, g=gs, k=[lv["k_det"] for lv in r["levels"]], n=[lv["n"] for lv in r["levels"]],
                          h0=[lv["h0"] for lv in r["levels"]], rel=[lv["rel"] for lv in r["levels"]],
                          gpop=np.maximum(np.array(gpop), 1e-6), sqrt_sn=r["sqrt_sn"], D95_log=r["D95"],
                          Dc=r["D_cert_95_o4a"], masked_frac=r.get("masked_frac", 0.0)))
    return bands


def fit_target(bands, s_grid, lapse=0.0, levels_sel=None):
    tot = []
    for s in s_grid:
        t = 0.0
        for b in bands:
            lm = None if levels_sel is None else levels_sel(b)
            t += band_ll(b, s, lapse, lm).max()
        tot.append(t)
    tot = np.array(tot)
    return s_grid[int(np.argmax(tot))], tot


def argmax_mu(ll):
    i = int(np.argmax(ll))
    if 0 < i < ll.size - 1:
        y0, y1, y2 = ll[i - 1], ll[i], ll[i + 1]
        den = y0 - 2 * y1 + y2
        if den < 0:
            return float(MU[i] + 0.5 * (y0 - y2) / den * (MU[1] - MU[0]))
    return float(MU[i])


def band_result(b, s, lapse=0.0, levels_sel=None, n_boot=200, seed=0):
    lm = None if levels_sel is None else levels_sel(b)
    ll = band_ll(b, s, lapse, lm)
    mu = argmax_mu(ll)
    h = h95_of(mu, s, b["gpop"], lapse)
    rng = np.random.default_rng(seed + b["f0"])
    hb = []
    for _ in range(n_boot):
        kb = [int(rng.binomial(1, (1 - lapse) * ndtr(s * (x - mu))).sum()) for x in b["x"]]
        bb = dict(b, k=kb)
        mub = argmax_mu(band_ll(bb, s, lapse, lm))
        hb.append(h95_of(mub, s, b["gpop"], lapse))
    hb = np.array(hb)
    return dict(mu=float(mu), h95=h, D95=b["sqrt_sn"] / h if h == h else None,
                ci_lo=float(np.nanpercentile(hb, 2.5)), ci_hi=float(np.nanpercentile(hb, 97.5)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("target")
    ap.add_argument("--lapse", type=float, default=0.0)
    ap.add_argument("--nomask", action="store_true")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--nboot", type=int, default=200)
    ap.add_argument("--out", default="")
    a = ap.parse_args()
    bands = prepare(a.target, use_mask=not a.nomask, limit=a.limit)
    s_grid = np.linspace(0.8, 12.0, 57)
    s_hat, tot = fit_target(bands, s_grid, a.lapse)
    # shuffled-g control: permute g across all injections of the target, same s grid
    rng = np.random.default_rng(1)
    allg = np.concatenate([g for b in bands for g in b["g"]])
    perm = rng.permutation(allg)
    sh_bands, i = [], 0
    for b in bands:
        xs = []
        for h0, g in zip(b["h0"], b["g"]):
            gg = perm[i:i + g.size]; i += g.size
            xs.append(np.log(h0 ** 2 * gg))
        sh_bands.append(dict(b, x=xs))
    s_sh, tot_sh = fit_target(sh_bands, s_grid, a.lapse)
    print(f"[{a.target}] bands {len(bands)} s_hat {s_hat:.2f} LL {tot.max():.1f} | shuffled-g s {s_sh:.2f} LL {tot_sh.max():.1f} "
          f"(gain {tot.max() - tot_sh.max():.1f})", flush=True)
    res = []
    for b in bands:
        r = band_result(b, s_hat, a.lapse, n_boot=a.nboot)
        # C11: only the two quietest init levels (rel 0.58, 0.76), pooled s
        r11 = band_result(b, s_hat, a.lapse, levels_sel=lambda bb: [abs(x - 0.58) < 1e-6 or abs(x - 0.76) < 1e-6 for x in bb["rel"]],
                          n_boot=0)
        res.append(dict(f0=b["f0"], D95_log=b["D95_log"], D95_c12=r["D95"], ci=[b["sqrt_sn"] / r["ci_hi"], b["sqrt_sn"] / r["ci_lo"]],
                        D95_c11=r11["D95"], Dc=b["Dc"], masked_frac=b["masked_frac"], k=b["k"], rel=b["rel"],
                        log_ci=[b["sqrt_sn"] / b["row"]["ci_hi"], b["sqrt_sn"] / b["row"]["ci_lo"]] if b["row"].get("ci_hi") else None))
    if a.out:
        json.dump(dict(target=a.target, s_hat=s_hat, s_grid=list(s_grid), ll=list(tot), ll_shuffled=list(tot_sh), lapse=a.lapse,
                       mask=not a.nomask, bands=res), open(a.out, "w"))
    d_log = np.array([r["D95_log"] for r in res]); d12 = np.array([r["D95_c12"] or np.nan for r in res])
    d11 = np.array([r["D95_c11"] or np.nan for r in res]); dc = np.array([r["Dc"] for r in res])
    print(f"median D95 logistic {np.median(d_log):.2f} pooled-refit {np.nanmedian(d12):.2f} C11(0.58+0.76) {np.nanmedian(d11):.2f}")
    print(f"scatter ln(D/Dc) MAD logistic {np.median(np.abs(np.log(d_log/dc) - np.median(np.log(d_log/dc))))*1.4826:.3f} "
          f"pooled-refit {np.nanmedian(np.abs(np.log(d12/dc) - np.nanmedian(np.log(d12/dc))))*1.4826:.3f}")
    r1 = np.log(d11 / d12)
    print(f"C11 vs pooled-refit: median ln ratio {np.nanmedian(r1):+.4f}, MAD {np.nanmedian(np.abs(r1 - np.nanmedian(r1)))*1.4826:.3f}, sd {np.nanstd(r1):.3f}")


if __name__ == "__main__":
    main()
