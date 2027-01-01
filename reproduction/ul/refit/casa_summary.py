#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Summary of the Cas A O4a upper limits (ul/casa/rows/ul_rerun_w*.jsonl): unflagged count, median D95 with bootstrap
95 % CI, ratio to the published Weave depth (87.0 at 200 Hz), measured/certified per band, cost. Writes ul_summary.json
and the figure data file casa_fig_data.json (= ul/casa/figure_data.json) into OUTDIR.
usage: casa_summary.py [OUTDIR]  (default $VERNIER_PAPER_OUT)"""
import json, sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import paperpaths as P  # noqa: E402

UL = sorted((Path(P.UL) / "casa/rows").glob("ul_rerun_w*.jsonl"))
BANDS = Path(P.UL) / "casa/search_bands.jsonl"
ASD = Path(P.DATA) / "o4a/asd_1hz.json"
OUT = Path(sys.argv[1] if len(sys.argv) > 1 else P.OUT)
D_PUB = 87.0
SKIP = {"masked_line_band", "outlier_unresolved", "saturated_line_band", "rerun_pending_noisefill"}


def rows():
    seen, out = {}, []
    for fn in UL:
        for l in fn.read_text().splitlines():
            if l.strip():
                r = json.loads(l)
                seen.setdefault(r["f_lo"], r)          # first row per sub-band (as fig_g347.load_ul)
    return [seen[k] for k in sorted(seen)]


def boot_median(x, n=20000, seed=1):
    rng = np.random.default_rng(seed)
    x = np.asarray(x)
    m = np.median(x[rng.integers(0, len(x), size=(n, len(x)))], axis=1)
    return float(np.percentile(m, 2.5)), float(np.percentile(m, 97.5))


def main():
    rr = rows()
    bands = sorted((json.loads(l) for l in BANDS.read_text().splitlines() if l.strip()), key=lambda b: b["band"])
    good = [r for r in rr if r.get("h0_95") is not None and not (set(r.get("flags", [])) & SKIP)]
    flagged = [r for r in rr if r not in good]
    d = np.array([r["D95"] for r in good])
    S = {"n_rows": len(rr), "n_unflagged": len(good), "n_flagged": len(flagged),
         "flagged": [(r["f_lo"], [f for f in r.get("flags", []) if f in SKIP] or r.get("flags")) for r in flagged]}
    if len(d):
        lo, hi = boot_median(d)
        S.update(median_D95=float(np.median(d)), median_D95_ci95=(lo, hi), ratio_pub=float(np.median(d)) / D_PUB,
                 ratio_pub_ci95=(lo / D_PUB, hi / D_PUB), D95_p10_p90=(float(np.percentile(d, 10)), float(np.percentile(d, 90))))
        meas_cert = np.array([r["D95"] / r["D_cert_95_o4a"] for r in good])
        S["meas_over_cert_median"] = float(np.median(meas_cert))
        S["meas_over_cert_ci95"] = boot_median(meas_cert)
        per_band = []
        for b in bands:
            sel = [r for r in good if r["band"] == b["band"]]
            if not sel:
                continue
            dd = np.array([r["D95"] for r in sel])
            per_band.append({"band": b["band"], "f": (b["f_lo"], b["f_hi"]), "n": len(sel), "median_D95": round(float(np.median(dd)), 2),
                             "D_cert95_o4a": round(b["D_cert_95_o4a"], 2), "meas_over_cert": round(float(np.median(dd)) / b["D_cert_95_o4a"], 3),
                             "median_wall_s": round(float(np.median([r["wall_s"] for r in sel])), 1)})
        S["per_band"] = per_band
        w = np.array([r.get("wall_s", 0.0) for r in rr if r.get("wall_s") is not None])
        S.update(wall_s_sum=float(w.sum()), wall_s_median=float(np.median(w[w > 0])) if (w > 0).any() else None,
                 wall_s_mean=float(w[w > 0].mean()) if (w > 0).any() else None, worker_hours=float(w.sum() / 3600.0),
                 n_inj_median=float(np.median([r["n_inj"] for r in good])), n_levels_median=float(np.median([len(r["levels"]) for r in good])),
                 cpu_fallback_items=sum(1 for r in rr if r.get("cpu_fallback_execs")),
                 maxrss_gb_max=max((r.get("maxrss_gb_proc") or 0) for r in rr))
        fin = sorted(r["finished_at"] for r in rr if r.get("finished_at"))
        S["first_last_finished"] = (fin[0], fin[-1]) if fin else None
    json.dump(S, open(OUT / "ul_summary.json", "w"), indent=1)
    fig = {"note": "Cas A O4a (n4-cert-040@210) figure data, analogous to fig_g347.py inputs; D_PUB = 87.0 (LVK2026SNR, Weave, 200 Hz)",
           "D_PUB": D_PUB, "design": "n4-cert-040@210",
           "ul": [{"f": r["f_lo"] + 0.5, "h0_95": r["h0_95"], "ci_lo": r["ci_lo"], "ci_hi": r["ci_hi"], "D95": r["D95"], "sqrt_sn": r["sqrt_sn"]} for r in good],
           "flagged_f_lo": [r["f_lo"] for r in flagged],
           "bands": [{"band": b["band"], "f_lo": b["f_lo"], "f_hi": b["f_hi"], "D_cert_95_o4a": b["D_cert_95_o4a"],
                      "saturated_tiles_f": [0.5 * (t["f"][0] + t["f"][1]) for t in b.get("saturated_tiles", [])]} for b in bands],
           "outliers_instrumental": "b00 only (all instrumental)"}
    json.dump(fig, open(OUT / "casa_fig_data.json", "w"), indent=1)
    print(json.dumps({k: v for k, v in S.items() if k != "per_band"}, indent=1))


if __name__ == "__main__":
    main()
