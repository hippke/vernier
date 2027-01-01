#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Vernier paper reproduction: published-pipeline markers of Fig. 1 and the benchmark table.
# Copyright (C) the Vernier authors. Licence: GPL-3.0-or-later (see the repository LICENSE).
"""Recompute the published-pipeline markers of Fig. 1 and of the benchmark table (top block) from
published_pipelines.json:

  1. one-year-box template counts of the Einstein@Home and Weave configurations from the published grids
     (phase metric + lattice formulas) and the Viterbi depth from the stored tracker detection probabilities;
  2. core-hours on the former core from the kernel unit prices, then x MACH to the reference core (as the Fig. 1 script);
  3. comparison with the stored markers that the Fig. 1 script reads ($VERNIER_PAPER_DATA/benchmark/*.json);
  4. iso-depth speed-ups against the Vernier CPU envelope (cpu_measured_d90.json, log-linear interpolation, as the
     figure script) and comparison with the figure's speed-up file and the paper's table;
  5. the Kaggle open markers (S x Vernier time at the code's D90) and the speed-up ranges quoted in the text.

Usage: python3 published_markers.py [--json OUT.json]      (VERNIER_PAPER_DATA defaults to ../data)
Exit status 1 if any recomputed marker differs from its stored value by more than 1e-6 (relative)."""
import json
import math
import sys

import numpy as np

import benchcommon as C

T = C.load("published_pipelines.json")
REF = C.load("reference_values.json")
P = {p["id"]: p for p in T["pipelines"]}
MACH = T["machine_factor"]["MACH"]
KR = T["cloud_to_former_kernel_ratios"]
R_SEMI, R_COH, R_FP64 = KR["dram_streaming_sum"]["ratio"], KR["fftw_coherent_2F"]["ratio"], KR["scalar_fp64"]["ratio"]
PASS_NS = T["barycentring_pass"]["ns_per_complex_sample_former_core"]
TOL = 1e-6
checks = []          # (name, recomputed, stored, rel)


def check(name, x, ref):
    r = C.rel(x, ref)
    checks.append((name, x, ref, r))
    return r


# ---------------------------------------------------------------- 0. derived kernel ratios and MACH
kr = T["cloud_to_former_kernel_ratios"]
check("ratio dram_streaming_sum", kr["dram_streaming_sum"]["cloud_value"] / kr["dram_streaming_sum"]["former_value"], R_SEMI)
check("ratio fftw_coherent_2F", kr["fftw_coherent_2F"]["former_value"] / kr["fftw_coherent_2F"]["cloud_value"], R_COH)
check("ratio scalar_fp64", kr["scalar_fp64"]["former_value"] / kr["scalar_fp64"]["cloud_value"], R_FP64)
mt = T["machine_factor"]["kernel_ratio_table"]
mach_geo = math.exp(sum(r["shapes"] * math.log(r["geo_mean_ratio"]) for r in mt) / sum(r["shapes"] for r in mt))
mach_n = sum(r["shapes"] for r in mt)

# ---------------------------------------------------------------- 1a. Einstein@Home: template counts from the published grids
def eah_counts(pipe):
    cfg = pipe["published_configuration"]["setups"]
    if pipe["id"] == "eah_15d":   # the 20-500 Hz setup applied to the whole box
        s = dict(cfg[0])
        s["f_hz"] = [20, 1500]
        s["templates"] = cfg[0]["templates"] * (1500 ** 3 - 20 ** 3) / (500 ** 3 - 20 ** 3)
        cfg = [s]
    out = []
    for s in cfg:
        Tc = s["coherence_time_h"] * 3600.0
        Np = s["segments"]
        f1, f2 = s["f_hz"]
        N = int(round(C.T1 / Tc))
        Tc2 = C.T1 / N
        Vp = C.vol_box(f1, f2, kdd=7.0)
        Vo = C.vol_box(f1, f2)
        Nt = s["templates"] * (Vo / Vp) * C.sqrtdet(Tc2, N) / C.sqrtdet(Tc, Np)
        ncoh = s["templates"] / (s["refinement_fd"] * s["refinement_fdd"]) * (Vo / Vp) * C.sqrtdet(Tc2, 1) / C.sqrtdet(Tc, 1) * N
        ncand = pipe["box_scaling"]["stage0_candidates_per_pixel"] * (f2 - f1) / 0.5 * 1000
        out.append(dict(N=N, Tc_d=Tc2 / C.DAY, N_t=Nt, N_coh=ncoh, ncand=ncand, f=(f1, f2)))
    return out


def eah_core_h(pipe, setups):
    u = pipe["cost_model"]["units"]
    fu_c = u["follow_up_s_per_candidate"]["value"] * R_COH
    tot = 0.0
    for s in setups:
        N = s["N"]
        tS = (u["tau_S_s"]["intercept"] + u["tau_S_s"]["slope_per_segment"] * N) * R_SEMI
        tB = (u["tau_B_s"]["intercept"] + u["tau_B_s"]["slope_per_segment"] * N) * R_FP64
        tF = u["tau_F_s"]["value"] * R_COH
        tot += s["N_t"] * N * tS + s["N_t"] * tB + s["N_coh"] * 2.0 * tF + s["ncand"] * fu_c
    tot += (1e5 * C.B_HZ / 0.05) * (u["tau_R_s"]["value"] * R_FP64)
    return tot / 3600.0


# ---------------------------------------------------------------- 1b. Weave
def weave_counts(pipe):
    cfg = pipe["published_configuration"]
    N = int(round(C.T1 / (cfg["coherence_time_d"] * C.DAY)))
    Tc = C.T1 / N
    fs = np.linspace(20, 1500, 51)
    sd_s, sd_c = C.sqrtdet(Tc, N), C.sqrtdet(Tc, 1)
    n_semi = sum(C.n_a3(sd_s, C.vol_box(a, b), cfg["mismatch_semicoherent"]) for a, b in zip(fs[:-1], fs[1:]))
    n_coh = sum(C.n_a3(sd_c, C.vol_box(a, b), cfg["mismatch_coherent"]) * N for a, b in zip(fs[:-1], fs[1:]))
    return dict(N=N, Tc_d=Tc / C.DAY, n_semi=n_semi, n_coh=n_coh)


def weave_core_h(pipe, c):
    u = pipe["cost_model"]["units"]
    wall, fc = u["wall_single_thread_s"], u["coherent_time_fraction"]
    tau_coh = fc * wall / u["coherent_results"] * R_COH
    tau_term = (wall - u["barycentring_pass_s"] - fc * wall) / (u["semicoherent_templates"] * u["segments"]) * R_SEMI
    return (c["n_semi"] * c["N"] * tau_term + c["n_coh"] * tau_coh) / 3600.0, tau_term, tau_coh


# ---------------------------------------------------------------- 1c. Viterbi depth from stored detection probabilities
def viterbi_d90(pipe):
    bx = pipe["box_scaling"]
    Dg = np.array(bx["D_grid"])
    Pd = sum(b["weight"] * np.array(b["pd"]) for b in bx["bands"])
    i = np.nonzero((Pd[:-1] >= 0.9) & (Pd[1:] < 0.9))[0][-1]
    return float(np.exp(np.interp(0.9, [Pd[i + 1], Pd[i]], np.log([Dg[i + 1], Dg[i]]))))


# ---------------------------------------------------------------- 2. markers (former-core core-hours)
res = {}
for pid in ("eah_gct4", "eah_15d"):
    p = P[pid]
    st = eah_counts(p)
    for a, b in zip(st, p["box_scaling"]["setups"]):
        check(f"{pid} segments f{a['f'][0]}-{a['f'][1]}", a["N"], b["segments"])
        check(f"{pid} semicoherent templates f{a['f'][0]}-{a['f'][1]}", a["N_t"], b["semicoherent_templates"])
        check(f"{pid} coherent results f{a['f'][0]}-{a['f'][1]}", a["N_coh"], b["coherent_results"])
    res[pid] = dict(core_h_former=eah_core_h(p, st), D90=p["depth"]["D90"], counts=st)
for pid in ("weave_5d", "weave_7p5d"):
    p = P[pid]
    c = weave_counts(p)
    check(f"{pid} segments", c["N"], p["box_scaling"]["segments"])
    check(f"{pid} semicoherent templates", c["n_semi"], p["box_scaling"]["semicoherent_templates"])
    check(f"{pid} coherent results", c["n_coh"], p["box_scaling"]["coherent_results"])
    h, tt, tc = weave_core_h(p, c)
    res[pid] = dict(core_h_former=h, D90=p["depth"]["D90"], tau_term_ns=tt * 1e9, tau_coh_ns=tc * 1e9, counts=c)

cells = P["viterbi_reference"]["box_scaling"]["cells"]
vr = P["viterbi_reference"]["cost_model"]
D_vr = viterbi_d90(P["viterbi_reference"])
check("viterbi_reference D90 from stored pd", D_vr, P["viterbi_reference"]["depth"]["D90"])
res["viterbi_reference"] = dict(core_h_former=(vr["search_s_per_injection_box"] * cells / vr["injection_box_cells"]
                                               + cells * PASS_NS * 1e-9) / 3600.0, D90=D_vr)
vp = P["viterbi_public"]["cost_model"]
dv = P["viterbi_public"]["depth"]
res["viterbi_public"] = dict(core_h_former=(vp["front_end_s_per_injection_box"] / vp["injection_box_cells"] * cells
                                            + vp["tracker_gpu_s_per_injection_box"] * cells / vp["injection_box_cells"]) / 3600.0,
                             D90=D_vr * dv["injection_box_D90_public"] / dv["injection_box_D90_reference"])

fr = P["fh_reference"]["cost_model"]
fb = fr["box_operations_excl_pass"]
s_b = C.gm(fb["lower"], fb["upper"]) * fb["hough_update_factor"] / fr["injection_box_operations"]
pass_h = C.S_YEAR * PASS_NS * 1e-9 / 3600.0
re_search = fr["peakmap_s"] + fr["hough_s"] * fr["peak_scale"] + fr["candidates_s"]
D_fr = P["fh_reference"]["depth"]["D90_model"] * P["fh_reference"]["depth"]["measured_depth_factor"]
res["fh_reference"] = dict(core_h_former=re_search * s_b / 3600.0 + pass_h, D90=D_fr)
fp = P["fh_public_cpu"]["cost_model"]
off_search = fr["peakmap_s"] + fr["hough_s"] * fr["peak_scale"] * fp["hough_public_s"] / fp["hough_reference_s"] + fr["candidates_s"]
df = P["fh_public_cpu"]["depth"]
res["fh_public_cpu"] = dict(core_h_former=off_search * s_b / 3600.0 + pass_h,
                            D90=D_fr * df["injection_box_D90_public"] / df["injection_box_D90_reference"])

pc = P["pystoch"]["cost_model"]
pb = P["pystoch"]["box_scaling"]
res["pystoch"] = dict(core_h_former=(pc["front_end_s"] / pc["front_end_segments_in_job"] * pb["segments"]
                                     + pc["dirty_map_s_in_job"] * pb["frequency_bins"] / pc["frequency_bins_in_job"]
                                     + pc["geometry_s"]) / 3600.0, D90=P["pystoch"]["depth"]["D90"])
for k, v in res.items():
    v["core_h_reference"] = v["core_h_former"] * MACH

# ---------------------------------------------------------------- 3. compare with the stored figure inputs
W = C.paper_data("benchmark/wall_model.json")
PC = C.paper_data("benchmark/public_code_markers.json")
PY = C.paper_data("benchmark/pystoch_marker.json")
stored = {}
if W is not None:
    mk = {m["key"]: m for m in W["markers"]}
    for pid in ("eah_gct4", "eah_15d", "weave_5d", "weave_7p5d"):
        m = mk[P[pid]["figure_key"]]
        stored[pid] = (m["core_h"], m["D90"])
if PC is not None:
    mk = {m["key"]: m for m in PC["markers"]}
    for pid in ("viterbi_public", "fh_public_cpu"):
        m = mk[P[pid]["figure_key"]]
        stored[pid] = (m["fig2_core_h"], m["D90"])
    rm = PC["reimplemented"]
    stored["viterbi_reference"] = (rm["viterbi"]["core_h"], rm["viterbi"]["D90"])
    stored["fh_reference"] = (rm["fh"]["core_h"], rm["fh"]["D90"])
if PY is not None:
    m = PY["markers"][0]
    stored["pystoch"] = (m["fig2_core_h"], m["D90"])
for pid, (h, D) in stored.items():
    check(f"{pid} former-core core-hours vs stored marker", res[pid]["core_h_former"], h)
    check(f"{pid} D90 vs stored marker", res[pid]["D90"], D)

# ---------------------------------------------------------------- 4. iso-depth speed-ups
env = C.measured_envelope()
FIGKEY = {"eah_gct4": "Einstein@Home GCT + 4", "eah_15d": "Einstein@Home GCT, 15-d", "weave_5d": "Weave (LVK O4a",
          "weave_7p5d": "Weave, Vela Jr", "viterbi_public": "Viterbi (public code)",
          "fh_public_cpu": "FrequencyHough (public code, CPU)", "pystoch": "PyStoch"}
spd = {}
if env is not None:
    for pid, fk in FIGKEY.items():
        tv = C.t_vernier(res[pid]["D90"], env)
        spd[pid] = dict(vernier_core_h=tv, speedup=res[pid]["core_h_reference"] / tv)
        ref = REF["figure_speedups"][fk]
        check(f"{pid} reference-core core-hours vs figure", res[pid]["core_h_reference"], ref["core_h"])
        check(f"{pid} Vernier core-hours vs figure", tv, ref["vernier_core_h"])
        check(f"{pid} speed-up vs figure", spd[pid]["speedup"], ref["speedup"])

# ---------------------------------------------------------------- 5. Kaggle open markers
kag = C.paper_data("benchmark/kaggle_markers.json")
kag_rows, kag_ranges = [], {}
if kag is not None:
    fr_ = np.array(kag["frontier"])
    for q in kag["points"]:
        tv = float(np.exp(np.interp(np.log(q["D90"]), np.log(fr_[:, 0]), np.log(fr_[:, 1]))))
        S = q["t_code_cpu_s"] / tv
        check(f"kaggle {q['key']} Vernier time on the competition box", tv, q["t_vernier_cpu_s_at_D90"])
        check(f"kaggle {q['key']} speed-up S", S, q["S"])
        x = S * C.t_vernier(q["D90"], env) if env is not None else float("nan")
        kag_rows.append(dict(key=q["key"], code=q["code"], D90=q["D90"], S=S, figure_x_core_h=x))
        kag_ranges.setdefault(q["code"].split(" (")[0].replace(" PyFstat", ""), []).append(S)

# ---------------------------------------------------------------- report
def fmt(x):
    return f"{x:.4g}" if isinstance(x, float) else str(x)

print("Machine factor: MACH = %.2f (kernel table: geometric mean over %d shapes = %.4f)" % (MACH, mach_n, mach_geo))
print("\nPublished-pipeline markers (core-hours of the one-year box)")
print(f"{'pipeline':22s} {'D90':>8s} {'former core h':>14s} {'reference h':>12s} {'Vernier h':>11s} {'speed-up':>10s}  paper (D90 / h / speed-up)")
PT = REF["paper_benchmark_table"]
for pid, fk in FIGKEY.items():
    r = res[pid]
    s = spd.get(pid, {})
    pt = PT.get(fk)
    ps = f"{pt['D90']} / {pt['pipeline_h']:.3g} / {pt['speedup']:.2g}" if pt else "(Fig. 1 variant)"
    print(f"{pid:22s} {r['D90']:8.3f} {r['core_h_former']:14.4g} {r['core_h_reference']:12.4g} "
          f"{s.get('vernier_core_h', float('nan')):11.4g} {s.get('speedup', float('nan')):10.4g}  {ps}")
    if pt:
        for name, x, y in (("D90", r["D90"], pt["D90"]), ("pipeline h", r["core_h_reference"], pt["pipeline_h"]),
                           ("speed-up", s.get("speedup", float("nan")), pt["speedup"])):
            ok = (round(x, 1) == y) if name == "D90" else (C.sig(x, 2 if name == "speed-up" else 3) == C.sig(y, 2 if name == "speed-up" else 3))
            if not ok:
                print(f"    PAPER ROUNDING MISMATCH {name}: recomputed {x:.4g}, paper {y}")
for pid in ("viterbi_reference", "fh_reference"):
    r = res[pid]
    print(f"{pid:22s} {r['D90']:8.3f} {r['core_h_former']:14.4g} {r['core_h_reference']:12.4g}   (reference implementation, not a figure marker)")
if kag_rows:
    print("\nKaggle open markers (iso-depth speed-up S on the four-month competition box, transferred to the one-year curve)")
    for k in kag_rows:
        print(f"  {k['code']:26s} {k['key']:18s} D90 {k['D90']:6.2f}  S {k['S']:7.2f}  Fig. 1 x = {k['figure_x_core_h']:.4g} h")
    for code, ss in kag_ranges.items():
        print(f"  {code:26s} S range {min(ss):.1f} - {max(ss):.1f}  (2 s.f.: {C.sig(min(ss))}-{C.sig(max(ss))})")
    print("  paper text:", REF["paper_text_kaggle_speedups"])

bad = [c for c in checks if not (c[3] <= TOL)]
mx = max(checks, key=lambda c: c[3] if np.isfinite(c[3]) else -1)
print(f"\n{len(checks)} checks against stored values; max relative difference {mx[3]:.2e} ({mx[0]}); "
      f"{len(bad)} above {TOL:g}")
for c in bad:
    print(f"   DIFF {c[0]}: recomputed {fmt(c[1])} stored {fmt(c[2])} rel {c[3]:.2e}")
if env is None:
    print("NOTE: cpu_measured_d90.json not found under", C.paper_data_dir(), "- speed-ups not computed")
if len(sys.argv) > 2 and sys.argv[1] == "--json":
    json.dump(dict(markers=res, speedups=spd, kaggle=kag_rows, machine_factor=dict(MACH=MACH, kernel_geo_mean=mach_geo),
                   checks=[dict(name=a, recomputed=b, stored=c, rel=d) for a, b, c, d in checks]),
              open(sys.argv[2], "w"), indent=1, default=float)
sys.exit(1 if bad else 0)
