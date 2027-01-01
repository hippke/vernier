# SPDX-License-Identifier: GPL-3.0-or-later
"""Graphics-card hours of the LIGO O4a validation searches (Table tab:bench, bottom block; Sects. 6.1-6.3).

Recomputes, from the stored production and re-timing records in data/o4a_timing/ and ul/*/search_bands.jsonl:
  Vela Jr, four lighter configurations: sum of the per-band production walls on one A100 (each band's wall includes
    reading its SFTs): 14.9 / 11.0 / 62.4 / 30.7 min.
  Vela Jr, Weave configuration: production ran on an A100 (17 bands with an earlier build) and an L4 (3 bands); the L4 part
    is converted with the per-tile L4/A100 factor measured during that campaign (2.09). A100 re-timing of a tile sample
    with the release code (two passes on the same card, ratio of sums, first tile of every region excluded as warm-up)
    scales the whole search: 25.7 A100 card-hours.
  G347.3-0.5: production on L4 cards (60.4 card-hours, sum of the per-band walls); A100 re-timing of 318 tiles in two
    passes: 16.2 A100 card-hours.
  Cas A: production on one A100 below 424.5 Hz (12.1 card-hours) and on an L4 above (11.8 card-hours); the L4 part is
    converted with the L4/A100 ratio measured on 36 identical tiles (3.81): 15.2 A100-equivalent card-hours.
95 % intervals: bootstrap over timed tiles within frequency regions (as in the original analysis).
Usage: python3 o4a_card_hours.py [--json OUT.json]
"""
import json, random, sys
from collections import defaultdict
import paperpaths as P

L4_OVER_A100_VELAJR_CAMPAIGN = 2.09     # per-tile factor measured in the Vela Jr production campaign (stored constant)


def rows(fn):
    return [json.loads(l) for l in open(fn) if l.strip()]


def boot_pass1(pairs, nb=4000, seed=1):
    """pairs: (region, new, ref) in run order; ratio of sums, bootstrap over tiles within regions."""
    byr = defaultdict(list)
    for g, a, b in pairs:
        byr[g].append((a, b))
    rnd = random.Random(seed)
    est = sum(a for _, a, _ in pairs) / sum(b for _, _, b in pairs)
    bs = []
    for _ in range(nb):
        sa = sb = 0.0
        for g, v in byr.items():
            for _ in range(len(v)):
                a, b = v[rnd.randrange(len(v))]
                sa += a; sb += b
        bs.append(sa / sb)
    bs.sort()
    return est, bs[int(0.025 * nb)], bs[int(0.975 * nb)]


def ratio_pass1(target):
    """Re-timing pass 1 vs the stored production walls of the same tiles."""
    rt = [r for r in rows(P.data("o4a_timing", "a100_retime_tiles.jsonl")) if r["target"] == target and "pass1" in r]
    rt.sort(key=lambda r: r["pass1"]["order"])
    seen, pairs = set(), []
    for r in rt:
        k = (r["stem"], str(r["region"]))
        warm = k not in seen
        seen.add(k)
        if warm or "production" not in r:
            continue
        if r["pass1"]["status"] != "ok" or r["production"]["status"] != "ok":
            continue
        pairs.append((str(r["region"]), r["pass1"]["wall_s"], r["production"]["wall_s"]))
    return (len(pairs),) + boot_pass1(pairs)


def ratio_pass2(target, nb=2000):
    """Re-timing pass 2 (release code) vs pass 1 on the same tiles and card."""
    rt = [r for r in rows(P.data("o4a_timing", "a100_retime_tiles.jsonl")) if r["target"] == target
          and "pass1" in r and "pass2" in r and r["pass1"]["status"] == "ok" and r["pass2"]["status"] == "ok"]
    keys = sorted((r["stem"], tuple(r["region"]), r["tile"]) for r in rt)
    by = {(r["stem"], tuple(r["region"]), r["tile"]): r for r in rt}
    first = {}
    for k in keys:
        first[k[:2]] = min(first.get(k[:2], k[2]), k[2])
    use = [k for k in keys if k[2] != first[k[:2]]]
    byreg = defaultdict(list)
    for k in use:
        byreg[k[:2]].append(k)
    ratio = lambda ks: sum(by[k]["pass2"]["wall_s"] for k in ks) / sum(by[k]["pass1"]["wall_s"] for k in ks)
    r0 = ratio(use)
    random.seed(1)
    bs = sorted(ratio([random.choice(v) for v in byreg.values() for _ in v]) for _ in range(nb))
    return len(use), r0, bs[int(0.025 * nb)], bs[int(0.975 * nb) - 1]


def main():
    res = {}
    vb = rows(P.data("o4a_timing", "velajr_search_bands.jsonl"))
    for cfg in ("pystoch_coarse", "shv_viterbi", "pystoch_fine", "bsd_fh"):
        res[f"Vela Jr {cfg} [A100 min]"] = round(sum(r["wall_s"] for r in vb if r["config"] == cfg) / 60.0, 1)
    small_h = sum(r["wall_s"] for r in vb if r["config"] != "weave") / 3600.0

    vt = rows(P.data("o4a_timing", "velajr_weave_tiles.jsonl"))
    a100_h = sum(r["wall_s"] for r in vt if r["device"] == "A100") / 3600.0
    l4_h = sum(r["wall_s"] for r in vt if r["device"] == "L4") / 3600.0
    eq = a100_h + l4_h / L4_OVER_A100_VELAJR_CAMPAIGN
    n1, r1, lo1, hi1 = ratio_pass1("velajr_weave")
    n2, r2, lo2, hi2 = ratio_pass2("velajr_weave")
    h1 = round(r1 * eq, 2)
    weave_h = h1 * r2
    res["Vela Jr weave: production A100 h / L4 h / A100-equivalent h"] = [round(a100_h, 2), round(l4_h, 2), round(eq, 2)]
    res["Vela Jr weave: re-timing ratios (tiles) pass1/production, pass2/pass1"] = [[n1, round(r1, 4), round(lo1, 4), round(hi1, 4)],
                                                                                   [n2, round(r2, 4), round(lo2, 4), round(hi2, 4)]]
    res["Vela Jr weave [A100 h]"] = round(weave_h, 1)
    res["Vela Jr all five [A100 h]"] = round(weave_h + small_h, 1)

    gb = rows(P.ul("g347", "search_bands.jsonl"))
    g_l4 = sum(r["wall_s"] for r in gb) / 3600.0
    n1, r1, lo1, hi1 = ratio_pass1("g347")
    n2, r2, lo2, hi2 = ratio_pass2("g347")
    g_h1 = round(r1 * round(g_l4, 2), 2)
    res["G347.3 production [L4 h], tiles"] = [round(g_l4, 1), sum(r["n_tiles"] for r in gb)]
    res["G347.3 re-timing ratios (tiles) pass1/production, pass2/pass1"] = [[n1, round(r1, 4), round(lo1, 4), round(hi1, 4)],
                                                                            [n2, round(r2, 4), round(lo2, 4), round(hi2, 4)]]
    res["G347.3 [A100 h]"] = round(g_h1 * r2, 1)

    cb = rows(P.ul("casa", "search_bands.jsonl"))
    b20 = rows(P.data("o4a_timing", "casa_b20_tiles.jsonl"))
    xp = rows(P.data("o4a_timing", "casa_l4_vs_a100_tiles.jsonl"))
    ratio_l4 = sum(r["l4_wall_s"] for r in xp) / sum(r["a100_wall_s"] for r in xp)
    same = sum(r["l4_surv"] == r["a100_surv"] and r["l4_n_cands"] == r["a100_n_cands"] for r in xp)
    c_a100 = (sum(r["wall_s"] for r in cb if r["band"] < 20) + sum(r["wall_s"] for r in b20 if r["device"] == "A100")) / 3600.0
    c_l4 = (sum(r["wall_s"] for r in b20 if r["device"] == "L4") + sum(r["wall_s"] for r in cb if r["band"] > 20)) / 3600.0
    res["Cas A production [A100 h, L4 h], tiles"] = [round(c_a100, 1), round(c_l4, 1), sum(r["n_tiles"] for r in cb)]
    res["Cas A L4/A100 ratio (tiles, identical results)"] = [round(ratio_l4, 2), len(xp), same]
    res["Cas A [A100-equivalent h]"] = round(c_a100 + c_l4 / ratio_l4, 1)

    paper = {"Vela Jr pystoch_coarse [A100 min]": 14.9, "Vela Jr shv_viterbi [A100 min]": 11.0,
             "Vela Jr pystoch_fine [A100 min]": 62.4, "Vela Jr bsd_fh [A100 min]": 30.7, "Vela Jr weave [A100 h]": 25.7,
             "G347.3 [A100 h]": 16.2, "Cas A [A100-equivalent h]": 15.2}
    for k, v in res.items():
        tag = "" if k not in paper else ("  paper %s  %s" % (paper[k], "OK" if abs(paper[k] - v) < 1e-9 else "DIFFERS"))
        print(f"{k:72s} {v}{tag}")
    if "--json" in sys.argv:
        json.dump(res, open(sys.argv[sys.argv.index("--json") + 1], "w"), indent=1)
    return 0 if all(abs(paper[k] - res[k]) < 1e-9 for k in paper) else 1


if __name__ == "__main__":
    sys.exit(main())
