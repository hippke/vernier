#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Pooled refit (refit.py) for the five Vela Jr configurations, with a protocol-aware seed replay.

The stored Vela Jr rows (ul/velajr/ul_<config>.jsonl) come from three injection runners:
  - original rows without a 'protocol' key:
      pystoch_coarse / pystoch_fine / shv_viterbi: local runner (levels 0.58..1.15; max-plus fd/fdd window drawn from
      the rng before the levels when cols.fd > 5 or cols.fdd > 1; mask_both avoidance in the f draw),
      bsd_fh (first level 0.52) and weave: GPU runner (no extra draws; mask_both avoidance),
      bsd_fh rows with first level 0.60 (20-26 Hz): unknown runner -> excluded (logistic kept);
  - rerun rows with 'protocol' (also the noise-fill rows): same protocol as the original row, but no mask_both avoidance.
Injections are replayed with the same draw order; the pooled fit (probit width s per configuration, offset per band,
Poisson-binomial of the stored k_det, population h0_95) is refit.py's. Shuffled-g control overall and per protocol subset.
ul/velajr/ul_bsd_fh.jsonl holds the FrequencyHough rows after the rerun of 21 sub-bands with the search's survivor caps.

usage: refit_vj.py <config> --out file.json [--nboot N]   (published: ul/velajr/refit_<config>.json; ~6 min per config)"""
import argparse, copy, hashlib, json, math, sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import refit as RF  # noqa: E402

UL = RF.ROOT / "velajr"
PLANS = RF.DATA / "velajr_plans"
BANDS = [(b, 20.0 + 20.0 * b, min(475.0, 40.0 + 20.0 * b)) for b in range(23)]
LOCAL_RUNS = ("pystoch_coarse", "pystoch_fine", "shv_viterbi")


def plan_for(run, f0):
    b = [x for x in BANDS if x[1] <= f0 < x[2]][0]
    return json.loads((PLANS / run / f"b{b[0]:02d}_{int(b[1]):03d}_{int(b[2]):03d}_plan.json").read_text())


def box_range(p):
    fd, fdd = p["box"]["fd"], p["box"]["fdd"]
    assert fd["rule"] == "range" and fdd["rule"] == "range"
    return float(fd["lo"]), float(fd["hi"]), float(fdd["lo"]), float(fdd["hi"])


def mask_both_segs(f0, f1):
    segs = {}
    for det in ("H1", "L1"):
        s = []
        for a, b in RF.LINES[f"{det}_static_merged"]:
            lo, hi = max(float(a), f0), min(float(b), f1)
            if hi > lo:
                s.append((lo, hi))
        segs[det] = s
    return [(max(a1, a2), min(b1, b2)) for a1, b1 in segs["H1"] for a2, b2 in segs["L1"] if min(b1, b2) > max(a1, a2)]


def protocol_of(row, run):
    if row.get("protocol"):
        return row["protocol"], "rerun"
    return ("local" if run in LOCAL_RUNS else "cloud"), "orig"


def replay_vj(row, tau, run):
    f0 = int(row["f_lo"]); f1 = float(f0 + 1)
    seed = int(hashlib.sha256(run.encode()).hexdigest()[:8], 16) % 997
    rng = np.random.default_rng(20261221 + f0 * 1009 + seed)
    p = plan_for(run, f0)
    fd_lo, fd_hi, fdd_lo, fdd_hi = box_range(p)
    proto, src = protocol_of(row, run)
    mboth = [] if src == "rerun" else mask_both_segs(float(f0), f1)
    if proto == "local" and run in LOCAL_RUNS:          # is_maxplus is forced True for these runs in the local runner
        sp0 = p["spectra"][0]
        nfd, nfdd = int(sp0["cols"]["fd"]), int(sp0["cols"]["fdd"])
        if nfd > 5 or nfdd > 1:
            w_fd = (fd_hi - fd_lo) / max(1, nfd) if fd_hi > fd_lo else 0.0
            fd_hw = 2.5 * w_fd if nfd > 5 else 0.5 * (fd_hi - fd_lo)
            fd_c = float(rng.uniform(fd_lo + fd_hw, max(fd_lo + fd_hw, fd_hi - fd_hw))) if fd_hi > fd_lo + 2 * fd_hw else 0.5 * (fd_lo + fd_hi)
            w_fdd = (fdd_hi - fdd_lo) / max(1, nfdd) if fdd_hi > fdd_lo else 0.0
            fdd_hw = 0.5 * w_fdd if nfdd > 1 else 0.5 * (fdd_hi - fdd_lo)
            fdd_c = float(rng.uniform(fdd_lo + fdd_hw, max(fdd_lo + fdd_hw, fdd_hi - fdd_hw))) if fdd_hi > fdd_lo + 2 * fdd_hw else 0.5 * (fdd_lo + fdd_hi)
            a, b = max(fd_lo, fd_c - fd_hw), min(fd_hi, fd_c + fd_hw)
            if b > a:
                fd_lo, fd_hi = a, b
            a2, b2 = max(fdd_lo, fdd_c - fdd_hw), min(fdd_hi, fdd_c + fdd_hw)
            if b2 > a2:
                fdd_lo, fdd_hi = a2, b2
    elif proto == "cloud" and run == "pystoch_fine":
        fd_c = float(rng.uniform(fd_lo, fd_hi))
        fd_hw = min(0.5 * (fd_hi - fd_lo), 1.0e-10)
        fd_lo, fd_hi = max(fd_lo, fd_c - fd_hw), min(fd_hi, fd_c + fd_hw)
    out = []
    for lv in row["levels"]:
        n = lv["n"]
        margin = 0.025; span = (f1 - f0) - 2 * margin; slot = span / n; injs = []
        for i in range(n):
            fa = f0 + margin + i * slot + 0.12 * slot; fb = f0 + margin + (i + 1) * slot - 0.12 * slot
            fv = float(rng.uniform(fa, fb))
            for _ in range(8):
                if not any(a - 1e-3 <= fv <= b + 1e-3 for a, b in mboth):
                    break
                fv = float(rng.uniform(fa, fb))
            fd = float(rng.uniform(fd_lo, fd_hi)) if fd_hi > fd_lo else float(fd_lo)
            fdd = float(rng.uniform(fdd_lo, fdd_hi)) if fdd_hi > fdd_lo else float(fdd_lo)
            ci = float(rng.uniform(-1, 1)); psi = float(rng.uniform(-0.25 * math.pi, 0.25 * math.pi)); rng.uniform(0, 2 * math.pi)
            injs.append(dict(f=fv, fd=fd, fdd=fdd, cosi=ci, psi=psi))
        out.append(injs)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("run")
    ap.add_argument("--out", required=True)
    ap.add_argument("--nboot", type=int, default=200)
    a = ap.parse_args()
    run = a.run
    rows = [json.loads(l) for l in open(UL / f"ul_{run}.jsonl") if l.strip()]
    keep, excl = [], []
    for r in rows:
        if not r.get("levels") or not r.get("D95"):
            continue
        if run == "bsd_fh" and not r.get("protocol") and abs(r["levels"][0]["rel"] - 0.52) > 1e-6:
            excl.append(int(r["f_lo"])); continue
        if run in LOCAL_RUNS and not r.get("protocol") and abs(r["levels"][0]["rel"] - 0.58) > 1e-6:
            excl.append(int(r["f_lo"])); continue
        keep.append(r)
    tmp = Path(a.out).with_suffix(".rows.jsonl")
    tmp.write_text("".join(json.dumps(r) + "\n" for r in keep))
    RF.TARGETS[run] = dict(rows=[str(tmp)], timing="timing_velajr.npz", wedge_tau=0.0, run=run)
    RF.replay = replay_vj
    RF.velajr_box = lambda row: None                     # box handled in replay_vj
    bands = RF.prepare(run)
    s_grid = np.linspace(0.8, 12.0, 57)
    s_hat, tot = RF.fit_target(bands, s_grid)
    rng = np.random.default_rng(1)
    allg = np.concatenate([g for b in bands for g in b["g"]])
    perm = rng.permutation(allg)
    sh, i = [], 0
    for b in bands:
        xs = []
        for h0, g in zip(b["h0"], b["g"]):
            gg = perm[i:i + g.size]; i += g.size
            xs.append(np.log(h0 ** 2 * gg))
        sh.append(dict(b, x=xs))
    s_sh, tot_sh = RF.fit_target(sh, s_grid)
    # per-subset control at s_hat: sum over bands of max-LL(real g) - max-LL(shuffled g)
    sub = {}
    for b, bs in zip(bands, sh):
        key = "%s/%s" % protocol_of(b["row"], run)
        gain = RF.band_ll(b, s_hat).max() - RF.band_ll(bs, s_hat).max()
        d = sub.setdefault(key, dict(n=0, gain=0.0, n_neg=0))
        d["n"] += 1; d["gain"] += float(gain); d["n_neg"] += int(gain < 0)
    print(f"[{run}] bands {len(bands)} excluded {excl} s_hat {s_hat:.2f} LL {tot.max():.1f} | shuffled s {s_sh:.2f} "
          f"LL {tot_sh.max():.1f} gain {tot.max() - tot_sh.max():.1f}", flush=True)
    print("  per subset:", json.dumps(sub), flush=True)
    res = []
    for b in bands:
        r = RF.band_result(b, s_hat, n_boot=a.nboot)
        res.append(dict(f0=b["f0"], D95_log=b["D95_log"], D95_c12=r["D95"],
                        ci=[b["sqrt_sn"] / r["ci_hi"], b["sqrt_sn"] / r["ci_lo"]], Dc=b["Dc"],
                        protocol="%s/%s" % protocol_of(b["row"], run), flags=b["row"].get("flags", [])))
    json.dump(dict(target="velajr_" + run, s_hat=float(s_hat), ll=list(map(float, tot)), ll_shuffled=list(map(float, tot_sh)),
                   gain=float(tot.max() - tot_sh.max()), subsets=sub, excluded=excl, bands=res), open(a.out, "w"))
    d_log = np.array([r["D95_log"] for r in res]); d12 = np.array([r["D95_c12"] or np.nan for r in res])
    dc = np.array([r["Dc"] for r in res])
    mad = lambda x: float(np.nanmedian(np.abs(x - np.nanmedian(x))) * 1.4826)
    print(f"  median D95 logistic {np.median(d_log):.2f} pooled-refit {np.nanmedian(d12):.2f}; scatter ln(D/Dc) "
          f"{mad(np.log(d_log / dc)):.3f} -> {mad(np.log(d12 / dc)):.3f}", flush=True)


if __name__ == "__main__":
    main()
