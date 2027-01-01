# SPDX-License-Identifier: GPL-3.0-or-later
"""Table tab:measured and the numbers quoted with it (Sect. 5.2) from plans/index.json.

Prints, for the measured Vernier designs of Fig. 1: injection-measured depth D90, full-run time on one reference CPU core
(AMD EPYC 4565P) and on one A100 (40 GB); the ratio of measured to certified depth over all designs; the A100 speed-up plan
for plan between D90 ~ 16 and 95; and the RTX 5060 speed-up at equal measured depth between D90 = 68 and 95: time of the
CPU curve drawn in Fig. 1 (smooth fit of the measured points, from fig_vernier_sensitivity_speed.py) over the measured
RTX 5060 envelope (log-linear interpolation between the measured RTX points).
Usage: python3 table_measured.py [path/to/plans/index.json]
"""
import contextlib, io, json, os, runpy, sys, tempfile
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
IDX = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "plans", "index.json")
PAPER_ROWS = [3.2, 8.3, 16.5, 23.9, 33.5, 38.0, 55.3, 84.9, 113.2, 127.9, 133.5, 137.6]


def fmt_t(s):
    if s < 60:
        return f"{s:.2g} s"
    if s < 3600:
        return f"{s / 60:.2g} min"
    h = s / 3600
    return f"{h:.2g} h" if h < 1e4 else f"{h:.2g} h".replace("e+0", "e").replace("e+", "e")


def envelope(pts):
    """Upper envelope (time ascending, depth strictly increasing)."""
    out, best = [], -1.0
    for t, d in sorted(pts):
        if d > best:
            out.append((t, d)); best = d
    return np.array([p[0] for p in out]), np.array([p[1] for p in out])


def t_at(D, env):
    t, d = env
    return 10 ** np.interp(D, d, np.log10(t)) if d[0] <= D <= d[-1] else np.nan


def main():
    P = json.load(open(IDX))["plans"]
    print("tab:measured   D90   CPU core   A100")
    for D in PAPER_ROWS:
        e = min(P, key=lambda e: abs(e["D90"] - D))
        print(f"  {e['D90']:6.1f}  {fmt_t(e['core_s']):>12s}  {fmt_t(e['a100_card_s']):>12s}   ({e['plan']})")
    r = [e["D90"] / e["D_cert"] for e in P]
    print(f"measured / certified depth: {min(r):.2f} to {max(r):.2f}  (paper: 1.03 to 1.93)")
    a = [e["core_s"] / e["a100_card_s"] for e in P if 15.0 <= e["D90"] <= 95.5 and e.get("a100_card_s")]
    print(f"A100 plan for plan, D90 16-95: {min(a):.0f} to {max(a):.0f}  (paper: 4 to 62)")
    rtx = envelope([(e["rtx5060_card_s"], e["rtx5060_D90"]) for e in P if e.get("rtx5060_card_s")])
    g = np.linspace(68.0, 95.0, 271)
    # CPU curve as drawn in Fig. 1: run the figure script (output to a temporary folder) and take its smooth fit
    with tempfile.TemporaryDirectory() as tmp:
        os.environ.setdefault("MPLBACKEND", "Agg"); os.environ["VERNIER_PAPER_OUT"] = tmp
        sys.path.insert(0, HERE)
        with contextlib.redirect_stdout(io.StringIO()):
            fig = runpy.run_path(os.path.join(HERE, "fig_vernier_sensitivity_speed.py"))
    xs, ys, _ = fig["CURVES"]["EPYC CPU"]
    ok = np.isfinite(ys); xs, ys = xs[ok], np.maximum.accumulate(ys[ok])
    t_fit = lambda D: 3600.0 * 10 ** xs[np.argmax(ys >= D)] if ys[0] <= D <= ys[-1] else np.nan   # core-h -> s
    q = np.array([t_fit(D) / t_at(D, rtx) for D in g])
    print(f"RTX 5060 at equal depth, D90 68-95 (Fig. 1 CPU curve / measured RTX envelope): {np.nanmin(q):.1f} to {np.nanmax(q):.1f}"
          "  (paper: 8 to 13)")
    top = max(P, key=lambda e: e["D90"])
    print(f"top depth {top['D90']:.1f}: CPU {top['core_s'] / 3600:.2g} core-h, RTX 5060 {top['rtx5060_card_s'] / 3600:.2g} card-h")


if __name__ == "__main__":
    main()
