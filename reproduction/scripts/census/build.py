# SPDX-License-Identifier: GPL-3.0-or-later
"""Compute effort reported by gravitational-wave searches on real detector data.

Reads nothing; the entries below are transcribed from the papers (verbatim quotes in sources/quotes.md).
Writes searches.csv, secondary.csv, table.md and figures/cumulative_compute.{pdf,png} next to this file.

Normalisation
-------------
All resources are converted to peak single-precision (FP32) FLOP that the hardware could deliver in the
reported time, then expressed in reference core-years: one core of an AMD EPYC 7402 (Zen 2, 2.8 GHz base,
2 x 256-bit FMA = 32 FP32 FLOP/cycle -> 89.6 GFLOP/s), i.e. 1 ref core-hour = 3.2256e14 FLOP,
1 ref core-year = 8766 ref core-hours = 2.83e18 FLOP.
Check of the GPU/CPU conversion: Dunn et al. 2022 (2201.00451) measured a 64x speed-up of the resampling
F-statistic on an NVIDIA P100 over one Xeon Gold 6140 core. The peak FP32 ratio is 9300/147.2 = 63.

Cost
----
Rental-equivalent cost in EUR at the time of the search (year of arXiv v1 minus ~0.5 yr is ignored), per native
hour of the stated resource; see RATES. Volunteer (Einstein@Home) computing is priced as if rented.
"""
import csv
import os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REF_GFLOPS = 89.6                      # EPYC 7402 core, FP32 peak
REF_FLOP_PER_H = REF_GFLOPS * 1e9 * 3600
H_PER_YR = 8766.0

# peak FP32 GFLOP/s per core (CPU) or per device (GPU), and cost class
HW = {
    "E5-2670":      (41.6,  "cpu"),   # Sandy Bridge 2.6 GHz, AVX without FMA: 16 FLOP/cycle (LSC "SU")
    "E5-2680v4":    (76.8,  "cpu"),   # Broadwell 2.4 GHz, AVX2 FMA: 32
    "E5-2640v4":    (76.8,  "cpu"),
    "Gold6140":     (147.2, "cpu"),   # Skylake-SP 2.3 GHz, AVX-512 2 FMA: 64
    "Plat8360Y":    (153.6, "cpu"),   # Ice Lake-SP 2.4 GHz, 64
    "EPYC7402":     (89.6,  "cpu"),   # reference
    "EPYC7702":     (64.0,  "cpu"),   # Zen 2 2.0 GHz base (TTU Nocona)
    "Power9":       (50.0,  "cpu"),   # 8335-GTH core, approx.
    "core":         (80.0,  "cpu"),   # unspecified x86 core (AVX2 FMA at ~2.5 GHz)
    "thread":       (40.0,  "thread"),  # one SMT hardware thread = half an unspecified core
    "EaH-CPU":      (80.0,  "cpu"),   # average Einstein@Home volunteer CPU core
    "P100":         (9300., "gpu_dc_old"),
    "V100":         (15700., "gpu_dc_old"),
    "A100":         (19500., "gpu_dc_new"),
    "GPU-dc":       (15000., "gpu_dc_new"),  # unspecified data-centre GPU (2024)
    "RTX2070S":     (9060., "gpu_consumer"),
    "EaH-GPU":      (9060., "gpu_consumer"),  # 'a single GPU' in E@H papers, taken as RTX 2070 Super class
}

# EUR per native hour, by year (rental/cloud-spot or HPC full-cost equivalent at the time)
RATES = {
    "cpu":          {2016: 0.030, 2019: 0.025, 2022: 0.025, 2024: 0.020},
    "thread":       {2016: 0.015, 2019: 0.0125, 2022: 0.0125, 2024: 0.010},
    "gpu_dc_old":   {2016: 0.80, 2019: 0.60, 2022: 0.50, 2024: 0.40},
    "gpu_dc_new":   {2016: 2.00, 2019: 2.00, 2022: 1.50, 2024: 1.00},
    "gpu_consumer": {2016: 0.30, 2019: 0.25, 2022: 0.20, 2024: 0.15},
}


def rate(cls, year):
    r = RATES[cls]
    return r[max(y for y in r if y <= year)]


CATS = [
    "Einstein@Home, all-sky",
    "Einstein@Home, directed",
    "CW all-sky, clusters (LVK, Falcon)",
    "CW all-sky binaries (BinarySkyHough)",
    "CW directed / targeted / Sco X-1",
    "Transients (CBC, bursts) and other",
]

# (arXiv, v1 date, short name, data, category index, [(amount_hours, hw), ...], stated text, basis, note)
# basis: reported = total stated by the paper; derived = product of numbers stated in the paper;
#        budget = stated cap; bound = stated upper bound ("<~"); approx = order of magnitude statement
E = [
 ("1704.03719", "2017-04-12", "Sco X-1, Viterbi (LVK)", "O1", 4, [(3e3, "core")],
  "<~3e3 CPU-hr", "bound", ""),
 ("1705.06202", "2017-05-17", "PyCBC CBC search on OSG (LVK)", "O1", 5, [(2e7, "core")],
  "'tens of millions of CPU hours' for PyCBC in O1", "approx", "infrastructure paper; 2e7 taken as the lower end"),
 ("1707.02669", "2017-07-10", "Einstein@Home low-frequency all-sky", "O1", 0, [(1.9e6 * 8, "EaH-CPU")],
  "1.9 M work units x ~8 CPU-h", "derived", "1804.03392 quotes ~6e5 CPU-days for the same search; follow-ups not included"),
 ("1812.11656", "2018-12-31", "15 SNRs + Fomalhaut b, Weave (LVK)", "O1", 4, [(15 * 1e5 + 1e6, "core")],
  "most searches ~1e5 core-h, Cas A >1e6", "derived", "15 x 1e5 + 1e6"),
 ("1903.01901", "2019-03-05", "All-sky isolated NS: FrequencyHough, SkyHough, TD F-stat (LVK)", "O2", 2,
  [(35.7e6, "E5-2670")], "9 + 2.5 + 24.2 MSU", "reported", "1 MSU = 1e6 E5-2670 core-h"),
 ("1902.05530", "2019-02-14", "Loosely coherent all-sky, 20-200 Hz (Dergachev & Papa)", "O1", 2, [(30e3 * 24, "core")],
  "~30 thousand core-days (first stage, ATLAS)", "reported", "first stage only"),
 ("1903.09119", "2019-03-21", "Einstein@Home Cas A, Vela Jr., G347.3", "O1", 1, [(3e6 * 8, "EaH-CPU")],
  "3 M work units x ~8 CPU-h", "derived", ""),
 ("1906.12040", "2019-06-28", "Sco X-1, Viterbi J-statistic (LVK)", "O2", 4, [(3e5 + 1e6, "P100")],
  "<~3e5 GPU-hr search + <~1e6 GPU-hr simulations", "bound", "P100 on OzSTAR"),
 ("1910.05097", "2019-10-11", "Galactic Center, BSD FrequencyHough", "O2", 4, [(200, "E5-2640v4")],
  "~200 core-h", "reported", ""),
 ("2001.08411", "2020-01-23", "All-sky binaries, BinarySkyHough", "O2", 3, [(1e4, "Power9")],
  "10000 CPU-hours (Power9 + V100)", "reported", "GPU time not stated separately"),
 ("2003.00072", "2020-02-28", "12 SNRs (Lindblom & Owen)", "O2", 4, [(12 * 1e5, "core")],
  "~1e5 core-h per search, 12 searches", "derived", ""),
 ("2006.06907", "2020-06-12", "5 LMXBs, Viterbi J-statistic", "O2", 4, [(1005, "Gold6140"), (4623, "P100")],
  "5 CPU-h + 23 GPU-h search; 1000 CPU-h + 4600 GPU-h thresholds", "reported", ""),
 ("2009.12260", "2020-09-25", "Einstein@Home all-sky", "O2", 0, [(8e6 * 8, "EaH-CPU")],
  "8 M work units x 8 CPU-h ('of order 10 000 CPU-years')", "derived", ""),
 ("2105.11641", "2021-05-25", "15 young SNRs, BSD + 2 Viterbi pipelines (LVK)", "O3a", 4, [(15 * 3 * 1e2, "core")],
  "~1e2 core-hr per source per pipeline", "derived", "15 sources x 3 pipelines; post-processing excluded"),
 ("2106.08925", "2021-06-16", "Hierarchical CBC search", "O1+O2", 5, [(824 + 547, "core")],
  "824 + 547 CPU core-h", "reported", ""),
 ("2107.12109", "2021-07-26", "IMBH candidates, Bayes coherence ratio", "O2", 5, [(6e5, "core")],
  "0.6 M core-h incl. tests", "reported", ""),
 ("2109.09255", "2021-09-20", "20 accreting ms X-ray pulsars, Viterbi (LVK)", "O3", 4,
  [(1530, "Gold6140"), (4140, "P100")], "30+500+1000 CPU-h, 40+4000+100 GPU-h", "reported", ""),
 ("2111.15116", "2021-11-30", "Cas A + Vela Jr., Weave (LVK)", "O3a", 4, [(3e6, "core")],
  "budget <= 3e6 CPU core-h incl. follow-up", "budget", ""),
 ("2201.00451", "2022-01-03", "4 MSPs in Omega Cen, GPU F-statistic pilot", "O2", 4, [(17.2, "P100")],
  "17.2 GPU-h", "reported", ""),
 ("2202.10598", "2022-02-22", "Falcon all-sky atlas", "O3a", 2, [(36e6, "thread")],
  ">36 M CPU-hours", "reported", "'CPU' taken as hardware thread, as in the 2024 atlas"),
 ("2204.04523", "2022-04-09", "Galactic Center, BSD FrequencyHough (LVK)", "O3", 4, [(2 * 500, "E5-2640v4")],
  "~500 core-h per detector", "derived", "2 detectors"),
 ("2212.02829", "2022-12-06", "CNN, mass-asymmetric CBC", "O3", 5, [(2000, "E5-2680v4")],
  "~2000 CPU-h", "reported", ""),
 ("2303.04109", "2023-03-07", "Einstein@Home deep all-sky", "O3", 0, [(2000 * H_PER_YR, "EaH-GPU")],
  ">2000 years on a single GPU (55.7 M work units)", "reported", "average volunteer GPU"),
 ("2310.19964", "2023-10-30", "NS 1987A in SNR 1987A", "O3", 4, [(1.2e6, "EPYC7702")],
  "~1.2e6 core-h on TTU Nocona", "reported", ""),
 ("2401.12912", "2024-01-23", "CNN CBC, three mass ranges", "O3", 5, [(3 * 2000, "E5-2680v4")],
  "~2000 CPU-h per search", "derived", "3 searches"),
 ("2401.13173", "2024-01-24", "Falcon expanded all-sky atlas", "O3", 2, [(281e6, "thread")],
  ">281 M CPU-hours (CPU = execution thread)", "reported", ""),
 ("2407.17052", "2024-07-24", "Planetary-mass PBH binaries, GFH", "O3a", 5, [(2400, "core")],
  "~2400 core-h", "reported", ""),
 ("2408.14573", "2024-08-26", "Einstein@Home Vela Jr. + G347.3", "O2+O3a", 1,
  [(3e6 * 8, "EaH-CPU"), ((9e8 + 7e8 + 7e9) / 3600, "core")],
  "3 M work units x 8 CPU-h; follow-ups 9e8+7e8+7e9 CPU-s", "derived", ""),
 ("2409.16196", "2024-09-24", "Binaries with long orbital periods, BinarySkyHough", "O3", 3, [(8.2e4, "Plat8360Y")],
  "~82 000 CPU-h (Xeon 8360Y + A100)", "reported", "GPU time not stated separately"),
 ("2412.19883", "2024-12-27", "GWAK neural-network burst search", "O3", 5, [(4500, "GPU-dc")],
  "4500 GPU-h for 10 000 yr of time slides", "reported", "background stage only"),
 ("2503.07863", "2025-03-10", "Sco X-1, 5-vector resampling", "O3", 4, [(148195, "core")],
  "148 195 CPU h", "reported", ""),
 ("2503.09731", "2025-03-12", "Einstein@Home Cas A + Vela Jr.", "O2", 1, [(5.7e6 * 8, "EaH-CPU")],
  "5.7 M work units x ~8 CPU-h", "derived", ""),
 ("2503.11503", "2025-03-14", "Falcon loosely coherent, Orion spur", "O3", 2, [(1.2e6, "thread")],
  "<1.2 M CPU-thread hours incl. follow-up", "bound", ""),
 ("2508.20073", "2025-08-27", "Einstein@Home high-frequency all-sky", "O3", 0, [(1100 * H_PER_YR, "RTX2070S")],
  "1100 GPU-years (RTX 2070 Super)", "reported", "~1/5 on ATLAS"),
 ("2509.07352", "2025-09-09", "Vector-boson clouds: 2 remnant BHs + Cyg X-1 (LVK)", "O4a", 4,
  [(2 * (1e2 + 1e4) + 6e4, "core")], "O(1e2)+O(1e4) core-h per remnant; O(6e4) for Cyg X-1", "derived", ""),
 ("2512.10803", "2025-12-11", "Targeted eccentric search, GW200105", "O3", 5,
  [(1834 + 1683 + 1754 + 25597 + 24929 + 26637, "core")], "5271 + 77163 CPU-h", "reported", ""),
 ("2512.15672", "2025-12-17", "Einstein@Home CCOs Cas A, Vela Jr., G347.3", "O3a(+O3b,O4a)", 1,
  [(8e6 * 8, "EaH-CPU")], "8 M work units x ~8 CPU-h (or ~20 GPU-min)", "derived", "CPU-equivalent"),
 ("2605.14728", "2026-05-14", "Wide parameter-space binaries, BinarySkyHough", "O3", 3, [(10.15e6, "EPYC7402")],
  "10.15e6 CPU core-h (EPYC 7402 + A100)", "reported", "GPU time not stated separately"),
 ("2608.07312", "2026-08-07", "Spotlight searches on radiometer candidates", "O4a", 4, [(1.2e6, "core")],
  "~1.2e6 CPU core-h", "reported", ""),
 ("2609.16238", "2026-09-14", "Sub-solar-mass binaries, BinaryGFH-v2", "O4a+O4b", 5, [(350 + 4000, "core")],
  "350 CPU-h search + 4000 CPU-h injections", "reported", ""),
]

# Numbers that appear only as quotations in other papers, projections, or collaboration-wide totals
SECONDARY = [
 ("2202.11024 (via 2412.05369)", "2022", "Sub-solar-mass CBC search (Nitz & Wang)", "O3",
  "'approximately 2.2e8 core days'", "quoted by others; unit looks implausible (6e5 core-years)"),
 ("2212.01477? (via 2407.17052)", "2022", "LVK O3a sub-solar-mass matched-filter search", "O3a",
  "'~900 million core-hours'", "quoted by others"),
 ("2201.00697 (via 2407.17052, 2410.01348, 2503.03748)", "2022", "LVK O3 all-sky FrequencyHough", "O3",
  "'1e7 core-hours'", "quoted by others; not stated in the LVK paper"),
 ("1606.00660", "2016", "Expected O1 all-sky costs (Walsh et al.)", "O1 (projection)",
  "PowerFlux 6.8, TD F-stat 1.6, FrequencyHough 0.9, SkyHough 0.9, Einstein@Home 100-170 MSU", "projection"),
 ("1710.00460", "2017", "Einstein@Home Cas A O1 (Ming et al. 2017 set-up)", "O1",
  "'approximately 2.7e5 core-day'", "quoted by others"),
 ("1709.08767", "2017", "LVK O3 total data analysis (estimate)", "O3", "'0.5 billion SUs'", "projection"),
 ("2111.06987", "2021", "LVK O3 total data analysis", "O3",
  "'~700 million CPU core-hours per year' for ~80 searches (E5-2670 reference)", "collaboration-wide"),
 ("1707.02667? (via 1902.05530)", "2017", "LVK O1 all-sky low-frequency search, first stage", "O1",
  "'about 13 thousand core-days'", "quoted by Dergachev & Papa"),
 ("1707.02669 (via 1804.03392)", "2017", "Einstein@Home O1 low-frequency all-sky", "O1", "'~6e5 CPU days'",
  "cross-check of the derived entry (1.5e7 CPU-h)"),
 ("2011.14995", "2020", "LIGO workflows on the Open Science Grid", "O3", "peak 4.5 M core-h per month; >240k GPU-h in one year (RIFT)",
  "collaboration-wide usage"),
 ("2203.13406", "2022", "Deep follow-up of GW151226 (parameter estimation)", "O1", "37.6k core-h", "PE, not a search"),
 ("2509.06445", "2025", "Typical all-sky CW budget", "-", "'about 100 million CPU hours or 1 million GPU hours'",
  "review statement"),
 ("2207.09326", "2022", "Planned BinaryWeave Sco X-1 search", "O3 (plan)", "23.5-43.2 M core-h (34-63 MSU, 2.7-5 EM)",
  "projection"),
 ("2508.16423", "2025", "Einstein@Home 'bucket' all-sky", "O3",
  "10 M work units; 30% ATLAS, 25% Raven/Viper, 45% E@H; no hours", "not quantifiable"),
 ("2408.14573 / 2512.15672 Stage 0", "-", "Einstein@Home work units", "-", "8 CPU-h or 20 GPU-min per work unit",
  "used for derived entries"),
]


def process():
    rows = []
    for (ax, date, name, data, cat, res, stated, basis, note) in E:
        year = int(date[:4])
        flop = sum(h * HW[hw][0] * 1e9 * 3600 for h, hw in res)
        eur = sum(h * rate(HW[hw][1], year) for h, hw in res)
        native = " + ".join(f"{h:.3g} h {hw}" for h, hw in res)
        rows.append(dict(arxiv=ax, date=date, search=name, data=data, category=CATS[cat], cat=cat,
                         stated=stated, native=native, basis=basis, note=note,
                         ref_core_h=flop / REF_FLOP_PER_H, ref_core_yr=flop / REF_FLOP_PER_H / H_PER_YR,
                         flop=flop, eur=eur))
    return rows


def write_tables(rows):
    with open(os.path.join(HERE, "searches.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["arxiv", "date_v1", "search", "data", "category", "stated_compute", "native_resources",
                    "basis", "note", "ref_core_hours_EPYC7402", "ref_core_years_EPYC7402", "peak_FP32_FLOP",
                    "cost_EUR"])
        for r in sorted(rows, key=lambda r: r["date"]):
            w.writerow([r["arxiv"], r["date"], r["search"], r["data"], r["category"], r["stated"], r["native"],
                        r["basis"], r["note"], f"{r['ref_core_h']:.4g}", f"{r['ref_core_yr']:.4g}",
                        f"{r['flop']:.3e}", f"{r['eur']:.0f}"])
    with open(os.path.join(HERE, "secondary.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["source", "year", "search", "data", "stated", "status"])
        w.writerows(SECONDARY)

    def eur(x):
        if x >= 1e6:
            return f"{x/1e6:.1f} M"
        if x >= 1e3:
            return f"{x/1e3:.0f} k"
        return f"{x:.0f}"

    lines = ["| # | arXiv (v1) | Search | Data | Reported compute | Basis | Ref. core-years (EPYC 7402) "
             "| Peak FP32 FLOP | Est. cost (EUR) |",
             "|---|---|---|---|---|---|---|---|---|"]
    for i, r in enumerate(sorted(rows, key=lambda r: -r["flop"]), 1):
        lines.append(f"| {i} | {r['arxiv']} ({r['date'][:7]}) | {r['search']} | {r['data']} | {r['stated']} "
                     f"| {r['basis']} | {r['ref_core_yr']:.3g} | {r['flop']:.1e} | {eur(r['eur'])} |")
    tot_f = sum(r["flop"] for r in rows)
    lines.append(f"| | | **Total ({len(rows)} searches)** | | | | **{tot_f/REF_FLOP_PER_H/H_PER_YR:.3g}** "
                 f"| **{tot_f:.1e}** | **{eur(sum(r['eur'] for r in rows))}** |")
    open(os.path.join(HERE, "table.md"), "w").write("\n".join(lines) + "\n")


def figure(rows):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import matplotlib.dates as mdates
    from datetime import date

    PT = 1.0 / 72.27
    FS = 10.0
    plt.rcParams.update({"text.usetex": True, "text.latex.preamble": r"\usepackage{txfonts}",
                         "font.family": "serif", "font.size": FS, "axes.labelsize": FS,
                         "xtick.labelsize": FS, "ytick.labelsize": FS, "legend.fontsize": FS - 1,
                         "pdf.fonttype": 42})
    cols = ["#1b6ca8", "#7fb3d5", "#c0392b", "#e67e22", "#27ae60", "#8e44ad"]

    def d2num(s):
        return mdates.date2num(date.fromisoformat(s))

    t0, t1 = d2num("2017-01-01"), d2num("2026-12-31")
    grid = np.linspace(t0, t1, 4000)
    stacks = []
    for c in range(len(CATS)):
        ev = sorted((d2num(r["date"]), r["ref_core_yr"]) for r in rows if r["cat"] == c)
        y = np.zeros_like(grid)
        for t, v in ev:
            y[grid >= t] += v
        stacks.append(y)
    stacks = np.array(stacks)

    fig, (ax, bx) = plt.subplots(2, 1, figsize=(523.5307 * PT, 523.5307 * PT * 0.95), sharex=True,
                                 gridspec_kw=dict(height_ratios=[1.25, 1.0], hspace=0.06))
    ax.stackplot(grid, stacks / 1e3, colors=cols, labels=[c.replace("&", r"\&") for c in CATS],
                 alpha=0.9, lw=0)
    ax.set_ylabel(r"Cumulative compute [$10^3$ ref.\ core-years]")
    ax.set_xlim(t0, t1)
    ax.set_ylim(0, stacks.sum(0).max() / 1e3 * 1.08)
    ax.legend(loc="upper left", frameon=False)
    sec = ax.secondary_yaxis("right", functions=(lambda y: y * 1e3 * H_PER_YR * REF_FLOP_PER_H / 1e21,
                                                 lambda f: f * 1e21 / (H_PER_YR * REF_FLOP_PER_H) / 1e3))
    sec.set_ylabel(r"Peak FP32 FLOP [$10^{21}$]")

    for r in rows:
        mk = {"reported": "o", "derived": "s", "budget": "v", "bound": "v", "approx": "D"}[r["basis"]]
        bx.scatter(d2num(r["date"]), r["ref_core_yr"], s=22, marker=mk, color=cols[r["cat"]],
                   edgecolor="k", lw=0.4, zorder=3)
    big = sorted(rows, key=lambda r: -r["flop"])[:8]
    off = {"2408.14573": (-46, -9), "2503.09731": (-14, 6), "2512.15672": (-10, 7)}
    for r in big:
        bx.annotate(r["arxiv"], (d2num(r["date"]), r["ref_core_yr"]), xytext=off.get(r["arxiv"], (4, 2)),
                    textcoords="offset points", fontsize=7)
    bx.set_yscale("log")
    bx.set_ylabel(r"Per search [ref.\ core-years]")
    bx.set_ylim(1e-3, 5e5)
    sec2 = bx.secondary_yaxis("right", functions=(lambda y: y * H_PER_YR * REF_FLOP_PER_H,
                                                  lambda f: f / (H_PER_YR * REF_FLOP_PER_H)))
    sec2.set_ylabel(r"Peak FP32 FLOP")
    from matplotlib.lines import Line2D
    bx.legend(handles=[Line2D([], [], ls="", marker=m, color="0.5", mec="k", mew=0.4, label=l)
                       for m, l in [("o", "reported total"), ("s", "derived (work units, per target)"),
                                    ("v", "budget or upper bound"), ("D", "order of magnitude")]],
              loc="lower right", frameon=False, ncol=2)
    bx.grid(True, which="major", axis="y", lw=0.3, color="0.8")
    bx.xaxis.set_major_locator(mdates.YearLocator())
    bx.xaxis.set_major_formatter(mdates.DateFormatter("%Y"))
    bx.set_xlabel(r"Date of arXiv submission (v1)")
    os.makedirs(os.path.join(HERE, "figures"), exist_ok=True)
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(HERE, "figures", f"cumulative_compute.{ext}"), bbox_inches="tight", dpi=200)


if __name__ == "__main__":
    rows = process()
    write_tables(rows)
    figure(rows)
    tot = sum(r["flop"] for r in rows)
    print(f"{len(rows)} searches, total {tot:.3e} FLOP = {tot/REF_FLOP_PER_H/H_PER_YR:.4g} ref core-years, "
          f"EUR {sum(r['eur'] for r in rows):,.0f}")
    for c in range(len(CATS)):
        s = sum(r["flop"] for r in rows if r["cat"] == c)
        print(f"  {CATS[c]:40s} {s/REF_FLOP_PER_H/H_PER_YR:12.4g} ref core-yr  ({s/tot:5.1%})")
