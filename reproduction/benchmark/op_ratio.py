#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Vernier paper reproduction: "Op ratio" column of the benchmark table and the operation factors of the text.
# Copyright (C) the Vernier authors. Licence: GPL-3.0-or-later (see the repository LICENSE).
"""Operation ratios: elementary operations of each published pipeline in the one-year box (uniform kernel prices,
one barycentring pass at 202 operations per complex sample) divided by the operations of the Vernier design certified to
the same depth: the upper envelope of the 781 certified designs of the atlas shipped with this release (inclusive operation
count C_incl against the certified depth cert.power.D_P, as vernier.atlas() reports them), interpolated log-linearly in
operations at the pipeline's D90. The atlas is read from python/vernier/data/ of the repository ($VERNIER_ATLAS_DIR
overrides); without the repository the snapshot vernier_certified_ops.json is used (and is checked against the atlas
whenever the atlas is present). The atlas operation counts use the same uniform kernel prices as the pipeline counts
(price set paper-V2: barycentring pass 202 operations per complex sample, semicoherent term at the geometric mean of the
lower and upper as-implemented prices).

Pipeline operation counts:
  Einstein@Home  (geometric mean of the lower/upper as-implemented price sets + geometric mean of the follow-up range)
                 x 4.58 for the line-robust statistic (measured with the public GCT code)
  Weave          same form, x 0.323 (measured 2.192 operations per semicoherent term in the public code against 6.8)
  Viterbi        reference implementation: geometric mean of the cell price range + pass;
                 public code: reference operations x (public core-hours / reference core-hours)
  FrequencyHough public code: reference operations (x 1.9 Hough-update correction, + pass) x core-hour ratio
  PyStoch        counted per operation (front end, folding, map, bin combination)
Also prints the "remaining factor" = wall-clock speed-up / operation ratio quoted in the text.

Usage: python3 op_ratio.py [--json OUT.json]"""
import json
import math
import os
import sys

import numpy as np

import benchcommon as C

T = C.load("published_pipelines.json")
V = C.load("vernier_certified_ops.json")
REF = C.load("reference_values.json")
P = {p["id"]: p for p in T["pipelines"]}
PASS_OPS = 202.0
S_JUL = 2.0 * C.B_HZ * C.YR                      # 9.341e10 complex samples (365.25 d)
checks = []


def check(name, x, ref):
    checks.append((name, x, ref, C.rel(x, ref)))


# ---------------------------------------------------------------- pipeline operation counts
def eah_ops(p):
    lo = hi = fu_lo = fu_hi = 0.0
    T1 = C.T1
    for s in p["box_scaling"]["setups"]:
        Nt, N, nc = s["semicoherent_templates"], s["segments"], s["coherent_results"]
        lo += Nt * N * 2.56 + nc * 926.0 * 2.13
        hi += Nt * N * 2.56 + Nt * 92.0 + nc * 926.0 * 2.33
        f1, f2 = s["f_range_hz"]
        bins = (2e-4 * (f1 + f2) / 2 * 1800 + 16) * 2 * 0.75 * T1 / 1800
        fu = s["stage0_candidates"] * 3 * bins * np.array([1.1e3, 3.1e3]) * 2.2
        fu_lo += fu[0]
        fu_hi += fu[1]
    oc = p["operation_count"]
    check(p["id"] + " ops lower", lo, oc["lower"])
    check(p["id"] + " ops upper", hi, oc["upper"])
    check(p["id"] + " follow-up lower", fu_lo, oc["follow_up"][0])
    check(p["id"] + " follow-up upper", fu_hi, oc["follow_up"][1])
    base = C.gm(lo, hi) + C.gm(fu_lo, fu_hi)
    return base * oc["line_robust_factor"], base


def weave_ops(p):
    b = p["box_scaling"]
    n_semi, N, nc = b["semicoherent_templates"], b["segments"], b["coherent_results"]
    lo = n_semi * N * 6.8 + nc * (795 * 2.13 + 38)
    hi = n_semi * N * 6.8 + nc * (925 * 2.33 + 38)
    fu = 1480 * 1.0 * 5 * (2e-4 * 760 * 1800 + 16) * 2 * 0.75 * C.T1 / 1800 * np.array([1.1e3, 3.1e3]) * 2.2
    oc = p["operation_count"]
    check(p["id"] + " ops lower", lo, oc["lower"])
    check(p["id"] + " ops upper", hi, oc["upper"])
    check(p["id"] + " follow-up lower", fu[0], oc["follow_up"][0])
    return (C.gm(lo, hi) + C.gm(*fu)) * oc["callgrind_factor"]


def viterbi_ref_ops(p):
    b = p["box_scaling"]
    cells, reads = b["cells"], b["reads"]
    lo, hi = cells * (625 + 10) + reads, cells * (629 + 30) + reads
    check("viterbi_reference ops lower", lo, p["operation_count"]["lower"])
    check("viterbi_reference ops upper", hi, p["operation_count"]["upper"])
    inc = C.gm(lo, hi) + PASS_OPS * S_JUL
    check("viterbi_reference ops incl. pass", inc, p["operation_count"]["cost_incl_stored"])
    return inc


def fh_ref_ops_excl():
    """number-count operation model of the band-sampled FrequencyHough configuration on the box (before the 1.9 correction)."""
    TH = 2.5
    P0 = math.exp(-TH) - math.exp(-2 * TH) + math.exp(-3 * TH) / 3
    fs = np.linspace(20, 1500, 75)
    dfb = fs[1] - fs[0]
    Tff = np.minimum(8 * 3600 * np.sqrt(100 / fs), np.sqrt(C.TAU / fs))
    lo = hi = 0.0
    for f, Tf in zip(fs, Tff):
        Nfft = C.T1 * 0.75 / Tf
        n_f = dfb * 10 * Tf
        n_fd = (f / C.TAU) * 2 * Tf * C.T1
        n_fdd = max(1.0, (5 * f / C.TAU ** 2) / (4 / (2 * Tf * C.T1 ** 2)))
        peaks = P0 * dfb * Tf * Nfft * 2
        inc = peaks * n_fd * n_fdd
        integ = n_f * n_fd * n_fdd * 2
        ffts = 2 * Nfft * 2 * (dfb * Tf) * math.log2(max(dfb * Tf, 2)) * 8
        lo += inc * 4 + integ * 1 + ffts
        hi += inc * 8 + integ * 2 + ffts
    reads = 2 * C.B_HZ * C.T1
    return lo + reads, hi + reads


def pystoch_ops(p):
    b = p["box_scaling"]
    fs_in, fs = 16384, 4096
    fft_b = lambda n: 8 * (n / 2) * math.log2(n / 2)
    per_det = [fs_in, fs * 81 * 2, fs * 8 * 9 * 2, fft_b(192 * fs) / 96 + 192 * fs / 96,
               11 * (fft_b(32 * fs) + 3 * 16 * fs + 32 * fs) / 96]
    per_pair = [(6 + 2) * 96 * fs / 96, 54593 * 4 / 96, 54593 * 8 / 96]
    front = (2 * sum(per_det) + sum(per_pair)) * b["T_coinc_s"]
    nf = b["frequency_bins"]
    return front + 898 * nf * 32 + nf * (b["Nmax_1500Hz"] + 1) * 4


# core-hour ratios public / reference (former core) for the public-code operation counts (published_markers.py rules)
cells = P["viterbi_reference"]["box_scaling"]["cells"]
PASS_NS = T["barycentring_pass"]["ns_per_complex_sample_former_core"]
vr, vp = P["viterbi_reference"]["cost_model"], P["viterbi_public"]["cost_model"]
h_vr = (vr["search_s_per_injection_box"] * cells / vr["injection_box_cells"] + cells * PASS_NS * 1e-9) / 3600
h_vp = (vp["front_end_s_per_injection_box"] + vp["tracker_gpu_s_per_injection_box"]) * cells / vp["injection_box_cells"] / 3600
fr, fp = P["fh_reference"]["cost_model"], P["fh_public_cpu"]["cost_model"]
fb = fr["box_operations_excl_pass"]
lo, hi = fh_ref_ops_excl()
check("fh_reference ops lower", lo, fb["lower"])
check("fh_reference ops upper", hi, fb["upper"])
s_b = C.gm(fb["lower"], fb["upper"]) * fb["hough_update_factor"] / fr["injection_box_operations"]
pass_h = C.S_YEAR * PASS_NS * 1e-9 / 3600
h_fr = (fr["peakmap_s"] + fr["hough_s"] * fr["peak_scale"] + fr["candidates_s"]) * s_b / 3600 + pass_h
h_fp = (fr["peakmap_s"] + fr["hough_s"] * fr["peak_scale"] * fp["hough_public_s"] / fp["hough_reference_s"]
        + fr["candidates_s"]) * s_b / 3600 + pass_h

ops = {}
ops["eah_gct4"], eah_2f = eah_ops(P["eah_gct4"])
ops["weave_5d"] = weave_ops(P["weave_5d"])
ops["viterbi_reference"] = viterbi_ref_ops(P["viterbi_reference"])
ops["viterbi_public"] = ops["viterbi_reference"] * h_vp / h_vr
fh_ref_ops = (C.gm(fb["lower"], fb["upper"]) + PASS_OPS * S_JUL) * fb["hough_update_factor"]
ops["fh_public_cpu"] = fh_ref_ops * h_fp / h_fr
ops["pystoch"] = pystoch_ops(P["pystoch"])
check("viterbi_public ops vs stored", ops["viterbi_public"], P["viterbi_public"]["operation_count"]["value_stored"])
check("fh_public_cpu ops vs stored", ops["fh_public_cpu"], P["fh_public_cpu"]["operation_count"]["value_stored"])
check("pystoch ops vs stored", ops["pystoch"], P["pystoch"]["operation_count"]["value_stored"])

# depths (as published_markers.py; stored model outputs and measured ratios)
D = {k: P[k]["depth"]["D90"] for k in ("eah_gct4", "weave_5d", "viterbi_reference", "viterbi_public", "fh_public_cpu", "pystoch")}

# ---------------------------------------------------------------- Vernier reference: certified-design envelope
def envelope(rows):
    out, best = [], -1.0
    for c, d in sorted((float(a), float(b)) for a, b in rows):
        if d > best + 1e-9:
            out.append((c, d))
            best = d
    return np.array(out)


def load_atlas():
    """Certified rows (id, C_incl, D_P) of the shipped atlas, or None when the repository data are not present."""
    d = os.environ.get("VERNIER_ATLAS_DIR", os.path.join(C.HERE, "..", "..", "python", "vernier", "data"))
    rows = []
    try:
        for f in ("frontier.jsonl", "frontier_scafix.jsonl"):
            with open(os.path.join(d, f)) as fh:
                rows += [json.loads(l) for l in fh if l.strip()]
    except OSError:
        return None
    return sorted(([r["id"], r["C_incl"], r["cert"]["power"]["D_P"]] for r in rows if r.get("certified")),
                  key=lambda x: (x[1], x[0]))


ATLAS = load_atlas()
if ATLAS is not None:
    snap = {r[0]: r for r in V["rows"]}
    same = len(ATLAS) == len(snap) and all(snap.get(r[0]) == r for r in ATLAS)
    SRC = (f"atlas python/vernier/data ({len(ATLAS)} certified rows; snapshot vernier_certified_ops.json "
           + ("identical)" if same else "DIFFERS - regenerate it)"))
    REFROWS = ATLAS
else:
    SRC = f"snapshot vernier_certified_ops.json ({len(V['rows'])} certified rows; repository atlas not found)"
    REFROWS = V["rows"]
E = envelope([(c, d) for _, c, d in REFROWS])


def c_at(Dq, env=E):
    return float(10.0 ** np.interp(Dq, env[:, 1], np.log10(env[:, 0])))


# ---------------------------------------------------------------- ratios and report
LABEL = {"eah_gct4": "Einstein@Home (GCT + 4)", "weave_5d": "Weave (LVK O4a)", "fh_public_cpu": "FrequencyHough (public CPU)",
         "viterbi_reference": "Viterbi (reference implementation)", "viterbi_public": "Viterbi (public code)", "pystoch": "PyStoch"}
PAPER = REF["paper_text_op_factors"]
PKEY = {"eah_gct4": "Einstein@Home", "weave_5d": "Weave", "fh_public_cpu": "public FrequencyHough",
        "viterbi_reference": "reference Viterbi implementation", "viterbi_public": "public Viterbi pipeline", "pystoch": "PyStoch"}
SPK = {"eah_gct4": "Einstein@Home GCT + 4", "weave_5d": "Weave (LVK O4a", "fh_public_cpu": "FrequencyHough (public code, CPU)",
       "viterbi_public": "Viterbi (public code)", "pystoch": "PyStoch"}
ratio = {}
print("Op ratio = pipeline operations / operations of the certified Vernier design at the same D90")
print(f"(reference: {SRC}; upper envelope C_incl vs cert.power.D_P, {len(E)} envelope points, log-linear interpolation "
      "in operations)\n")
print(f"{'pipeline':36s} {'D90':>7s} {'pipeline ops':>12s} {'Vernier ops':>12s} {'ratio':>9s} {'2 s.f.':>7s} {'paper':>6s}  remaining (speed-up / ratio)")
for k in ("pystoch", "viterbi_public", "fh_public_cpu", "weave_5d", "eah_gct4", "viterbi_reference"):
    cv = c_at(D[k])
    ratio[k] = ops[k] / cv
    pv = PAPER[PKEY[k]]
    rem = ""
    if k in SPK:
        s = REF["figure_speedups"][SPK[k]]["speedup"]
        rem = f"{s:9.4g} / {ratio[k]:.4g} = {s / ratio[k]:.3g}"
    flag = "" if C.sig(ratio[k]) == pv else "  <-- differs"
    print(f"{LABEL[k]:36s} {D[k]:7.2f} {ops[k]:12.4g} {cv:12.4g} {ratio[k]:9.4g} {C.sig(ratio[k]):7g} {pv:6g}  {rem}{flag}")
r_nolr = ratio["eah_gct4"] / P["eah_gct4"]["operation_count"]["line_robust_factor"]
print(f"{'Einstein@Home without line-robust statistic':36s} {'':7s} {eah_2f:12.4g} {'':12s} {r_nolr:9.4g} {C.sig(r_nolr):7g} "
      f"{PAPER['Einstein@Home without line-robust statistic']:6g}")
rems = [REF["figure_speedups"][SPK[k]]["speedup"] / ratio[k] for k in ("weave_5d", "eah_gct4", "fh_public_cpu", "pystoch")]
rem_v = REF["figure_speedups"][SPK["viterbi_public"]]["speedup"] / ratio["viterbi_public"]
print(f"\nremaining factor (speed-up / op ratio): Weave, Einstein@Home, FrequencyHough, PyStoch {min(rems):.3g} - {max(rems):.3g} "
      f"(paper {REF['paper_text_remaining_factor']['Weave, Einstein@Home, FrequencyHough, PyStoch']}); "
      f"public Viterbi {rem_v:.3g} (paper {REF['paper_text_remaining_factor']['public Viterbi']})")

nd = sum(1 for k in ratio if C.sig(ratio[k]) != PAPER[PKEY[k]]) + (C.sig(r_nolr) != PAPER["Einstein@Home without line-robust statistic"])
mx = max(checks, key=lambda c: c[3])
print(f"\n{len(checks)} input checks against stored values; max relative difference {mx[3]:.2e} ({mx[0]})")
print(f"{7 - nd} of 7 operation factors equal the paper's values at 2 significant figures")

if len(sys.argv) > 2 and sys.argv[1] == "--json":
    json.dump(dict(op_ratio=ratio, ops=ops, D90=D, eah_without_line_robust=r_nolr, reference=SRC,
                   vernier_ops_at_D90={k: c_at(D[k]) for k in D},
                   remaining_factor={k: REF["figure_speedups"][SPK[k]]["speedup"] / ratio[k] for k in SPK},
                   checks=[dict(name=a, recomputed=b, stored=c, rel=d) for a, b, c, d in checks]),
              open(sys.argv[2], "w"), indent=1, default=float)
