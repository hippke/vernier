# SPDX-License-Identifier: GPL-3.0-or-later
"""Plans (vernier-plan/1): canonical bytes, hash, schema and semantic validation.

The plan is the only interface planner -> certifier -> executor. Its hash is the SHA-256 of canonical_bytes(plan):
JSON with sorted keys, no whitespace, ASCII, Python's shortest round-trip float repr, ints kept as ints. Plan files
may be pretty-printed; the Python API always passes canonical_bytes to vn_plan_load_json, and the certificate's
plan_sha256 is sha256(plan). Re-loading and re-dumping a plan never changes its hash.
"""
import hashlib
import json
import math

from . import impls as _impls
from .schema import SchemaError, schema_errors

COMBINER_VARIANTS = {
    "INCOH_DIRECT": {"auto", "row", "blk64", "bcc", "child_batch", "shared"},
    "INCOH_TREE": {"auto", "fdmt", "mc_fdmt", "cs_fdmt"},
    "COH_SEGCOMB": {"auto", "rec", "sincos", "d4", "xfft"},
    "COH_DIRECT": {"auto", "span_fft", "zoom", "dft"},
    "MAXPLUS_TRACK": {"auto", "vanherk", "naive"},
}
INCOHERENT = {"INCOH_DIRECT", "INCOH_TREE", "MAXPLUS_TRACK"}
REL_TOL = 1e-9


def canonical_bytes(plan):
    return json.dumps(plan, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def sha256(plan):
    return hashlib.sha256(canonical_bytes(plan)).hexdigest()


def load(path):
    with open(path) as f:
        return json.load(f)


def dump(plan, path, pretty=True):
    """Write a plan; pretty=False writes the canonical bytes themselves."""
    with open(path, "wb") as f:
        if pretty:
            f.write(json.dumps(plan, indent=1, sort_keys=False, allow_nan=False).encode("ascii") + b"\n")
        else:
            f.write(canonical_bytes(plan))


def _close(a, b):
    return math.isclose(a, b, rel_tol=REL_TOL, abs_tol=0.0)


def check_semantics(plan):
    """Rules the JSON Schema cannot express. Returns a list of error strings (empty if the plan is consistent)."""
    err = []
    for path, kernel, variant, name in _impls.plan_impls(plan):  # ABI 3 (P1): impl names must be registered
        if _impls.impl_id(kernel, variant, name) is None:
            err.append(f"{path}/impl: '{name}' is not a registered implementation of {kernel}/{variant}")
    box, data, stages = plan["box"], plan["data"], plan["stages"]
    spectra = {s["id"]: s for s in plan["spectra"]}
    if len(spectra) != len(plan["spectra"]):
        err.append("spectra: ids are not unique")
    if not box["f"][0] < box["f"][1]:
        err.append("box/f: need f_lo < f_hi")
    if box["fd"]["rule"] == "range" and not box["fd"]["lo"] <= box["fd"]["hi"]:
        err.append("box/fd: need lo <= hi")
    if box["fdd"]["rule"] == "range" and not box["fdd"]["lo"] <= box["fdd"]["hi"]:
        err.append("box/fdd: need lo <= hi")
    if box["fdd"]["rule"] == "braking" and box["fdd"].get("region", "polytope") == "curved":   # exact curved braking region (plan.c)
        if box.get("rect_at_fmax") != "per_tile":
            err.append('box/fdd/region: "curved" needs a per-tile box (rect_at_fmax "per_tile")')
        if not (box["fdd"]["n_lo"] >= 0.0 and box["fdd"]["n_hi"] >= box["fdd"]["n_lo"]):
            err.append('box/fdd/region: "curved" needs 0 <= n_lo <= n_hi')
    if box["fdd"]["rule"] == "braking" and box["fdd"].get("age_tau_s") is not None:   # age-consistent region (plan.c)
        if not box["fdd"]["age_tau_s"] > 0:
            err.append("box/fdd/age_tau_s: must be > 0")
        if box.get("rect_at_fmax") != "per_tile":
            err.append('box/fdd/age_tau_s: the age-consistent region needs a per-tile box (rect_at_fmax "per_tile")')
        if box["fd"]["rule"] != "age":
            err.append("box/fdd/age_tau_s: the age-consistent region needs the fd age rule (spin-down, fd <= 0)")
        if not (box["fdd"]["n_lo"] >= 0.0 and box["fdd"]["n_hi"] > box["fdd"]["n_lo"]):
            err.append("box/fdd/age_tau_s: the age-consistent region needs 0 <= n_lo < n_hi")
    if box.get("rect_at_fmax") == "per_tile":   # per-tile box (plan.c semantics / anchor_rules)
        if box.get("source", "isolated") != "isolated":
            err.append('box/rect_at_fmax: "per_tile" needs an isolated source')
        try:
            from .twins_bank import plan_bank_geom
            for k in range(len(stages)):
                if plan_bank_geom(plan, k)["anchored"]:
                    err.append(f'stages/{k}: anchored banks (provider columns) are not supported with a "per_tile" box')
        except (KeyError, ValueError, ZeroDivisionError):
            pass
    w = data["window_gps"]
    T_read = data["T_read"]
    if not w[0] < w[1]:
        err.append("data/window_gps: need start < end")
    elif w[1] - w[0] < T_read * (1 - REL_TOL):
        err.append("data: window shorter than T_read")
    for sid, s in spectra.items():
        seg = s["segments"]
        if seg["select"] == "list" and "list" not in seg:
            err.append(f"spectra/{sid}: select 'list' needs 'list'")
        n = seg.get("count", len(seg.get("list", [])))
        read = T_read * s.get("read_factor", 1.0)
        if n and n * s["T_seg"] > read * (1 + REL_TOL) and seg["select"] != "list":
            err.append(f"spectra/{sid}: count x T_seg = {n * s['T_seg']} exceeds the data read ({read})")
        if s["kind"] == "zoom" and not s.get("lazy", False):
            err.append(f"spectra/{sid}: zoom spectra are computed on survivors: set lazy = true")
        if s["kind"] in ("dib", "h4", "sc_a") and s["emit"] != "power":  # fft_seg may emit complex (W3)
            err.append(f"spectra/{sid}: kind {s['kind']} emits power")
        if s.get("antenna", "per_detector") == "ab":
            if s["kind"] not in ("fft_seg", "sc_a") or s.get("emit") != "power":
                err.append(f"spectra/{sid}: antenna 'ab' needs an fft_seg / sc_a power provider")
            if float(s.get("min_valid_frac", 0.0) or 0.0) > 0.0:
                err.append(f"spectra/{sid}: antenna 'ab' excludes min_valid_frac")
            if s.get("lazy"):
                err.append(f"spectra/{sid}: antenna 'ab' is not available for lazy spectra")
        if "keep_mask" in s:   # explicit term keep mask of a per-detector power provider (CPU only)
            km = s["keep_mask"]
            if s["kind"] not in ("fft_seg", "sc_a") or s.get("emit") != "power":
                err.append(f"spectra/{sid}: keep_mask needs an fft_seg / sc_a power provider")
            if s.get("antenna", "per_detector") == "ab":
                err.append(f"spectra/{sid}: keep_mask needs antenna 'per_detector' or 'f'")
            if s.get("lazy"):
                err.append(f"spectra/{sid}: keep_mask is not available for lazy spectra")
            if not isinstance(km, list) or not km or any(v not in (0, 1) or isinstance(v, bool) for v in km):
                err.append(f"spectra/{sid}: keep_mask must be a non-empty array of 0/1")
        if "term_weight" in s:   # per-term weights of a per-detector or antenna 'f' power provider (CPU)
            tw = s["term_weight"]
            if s["kind"] not in ("fft_seg", "sc_a") or s.get("emit") != "power":
                err.append(f"spectra/{sid}: term_weight needs an fft_seg / sc_a power provider")
            if s.get("antenna", "per_detector") == "ab":
                err.append(f"spectra/{sid}: term_weight needs antenna 'per_detector' or 'f'")
            if s.get("lazy"):
                err.append(f"spectra/{sid}: term_weight is not available for lazy spectra")
            if (not isinstance(tw, list) or not tw or
                    any(isinstance(v, bool) or not isinstance(v, (int, float)) or not (0.0 < v <= 1.0) for v in tw)):
                err.append(f"spectra/{sid}: term_weight must be a non-empty array of numbers in (0, 1]")
        if s.get("antenna", "per_detector") == "f":   # antenna 'f': 4-dof F-statistic channels of sc_a (CPU only)
            if s["kind"] != "sc_a" or s.get("emit") != "power":
                err.append(f"spectra/{sid}: antenna 'f' needs an sc_a power provider")
            if float(s.get("min_valid_frac", 0.0) or 0.0) > 0.0:
                err.append(f"spectra/{sid}: antenna 'f' excludes min_valid_frac")
            if s.get("lazy"):
                err.append(f"spectra/{sid}: antenna 'f' is not available for lazy spectra")
            if s.get("storage", "f32") != "f32":
                err.append(f"spectra/{sid}: antenna 'f' needs storage f32")
        if s.get("col_shift", "none") == "per_segment":
            cols = s.get("cols") or {}
            if s["kind"] != "fstat_seg":
                err.append(f"spectra/{sid}: col_shift 'per_segment' needs kind 'fstat_seg'")
            if int(cols.get("fd", 1)) < 2 or int(cols.get("fdd", 1)) != 1:
                err.append(f"spectra/{sid}: col_shift 'per_segment' needs cols.fd >= 2 and cols.fdd == 1")
            if s.get("lazy"):
                err.append(f"spectra/{sid}: col_shift 'per_segment' is not available for lazy spectra")
        if plan["prep"].get("merge_detectors") and s["kind"] in ("fft_seg", "dib", "h4", "sc_a"):
            err.append(f"spectra/{sid}: kind {s['kind']} requires prep.merge_detectors = false (per-detector band series)")
    K = len(stages)
    for i, st in enumerate(stages):
        k = st["k"]
        where = f"stages/{i}"
        if k != i:
            err.append(f"{where}: k = {k}, expected {i} (stages are 0..K in order)")
        if not _close(st["N"] * st["T"], st["L"]):
            err.append(f"{where}: N T = {st['N'] * st['T']} != L = {st['L']}")
        sp = spectra.get(st["spectra"])
        if sp is None:
            err.append(f"{where}: unknown spectra id {st['spectra']!r}")
        elif (sp.get("col_shift", "none") == "per_segment"
              and st["combine"]["kind"] not in ("INCOH_DIRECT", "COH_SEGCOMB")):
            # stack2 review (plan.c semantics): other combiners read the unshifted column (vn_col_lookup_find)
            err.append(f"{where}: spectra col_shift 'per_segment' needs combine.kind INCOH_DIRECT or COH_SEGCOMB")
        if i > 0:
            prev = stages[i - 1]
            # Only T is monotone (some designs shorten the span at a later stage)
            if st["T"] < prev["T"] * (1 - REL_TOL):
                err.append(f"{where}: need T_k <= T_k+1")
        lazy_read = sp is not None and sp.get("lazy", False) and sp.get("read_factor", 1.0) > 1.0
        if st["L"] > T_read * (1 + REL_TOL) and not lazy_read:
            err.append(f"{where}: L > T_read needs lazy spectra with read_factor > 1 (zoom)")
        if "segments" in st and "count" in st["segments"] and st["segments"]["count"] != st["N"]:
            err.append(f"{where}: segments.count != N")
        # combiner
        c = st["combine"]
        var = c.get("variant", "auto")
        if var not in COMBINER_VARIANTS[c["kind"]]:
            err.append(f"{where}: variant {var!r} is not a variant of {c['kind']}")
        if sp is not None:
            if c["kind"] == "MAXPLUS_TRACK" and sp["emit"] == "complex":
                # Fused coherent-HMM blocks (G fine complex segments per block, T = G T_seg)
                if "G" not in c:
                    err.append(f"{where}: MAXPLUS_TRACK on complex spectra needs G (fine segments per block)")
                elif not _close(st["T"], c["G"] * sp["T_seg"]):
                    err.append(f"{where}: T = {st['T']} != G T_seg = {c['G'] * sp['T_seg']}")
            elif c["kind"] in INCOHERENT:
                if sp["emit"] != "power":
                    err.append(f"{where}: {c['kind']} needs power spectra")
                if not _close(st["T"], sp["T_seg"]):
                    err.append(f"{where}: {c['kind']} needs T = spectra T_seg")
            if c["kind"] == "COH_SEGCOMB":
                if sp["emit"] != "complex":
                    err.append(f"{where}: COH_SEGCOMB needs complex spectra")
                if "G" not in c:
                    err.append(f"{where}: COH_SEGCOMB needs G (fine segments per block)")
                elif not _close(st["T"], c["G"] * sp["T_seg"]):
                    err.append(f"{where}: T = {st['T']} != G T_seg = {c['G'] * sp['T_seg']}")
        wnd = st.get("wander", {})
        tolerant = any(wnd.get("delta", [0, 0])) or wnd.get("J", 0) > 0
        if tolerant and c["kind"] != "MAXPLUS_TRACK":
            err.append(f"{where}: delta > 0 or J > 0 requires combine.kind MAXPLUS_TRACK")
        if wnd.get("J", 0) > 0 and wnd.get("J_cells", 0) < 1:
            err.append(f"{where}: J = 1 needs J_cells >= 1")
        if "blocktab" in c:
            if c["kind"] != "COH_SEGCOMB" or var != "rec":
                err.append(f"{where}: combine.blocktab needs COH_SEGCOMB variant 'rec'")
            if i == 0:
                err.append(f"{where}: combine.blocktab needs a children stage (k >= 1)")
        # bank
        b = st["bank"]
        if i == 0 and b["kind"] == "children":
            err.append(f"{where}: stage 0 has a full bank, not children")
        if i > 0:
            if b["kind"] != "children":
                err.append(f"{where}: stages k >= 1 use bank kind 'children'")
            for key in ("lattice", "enclosure", "m_max"):
                if key not in b:
                    err.append(f"{where}: children bank needs {key!r}")
            if b.get("enclosure") == "rect_window" and "win" not in b:
                err.append(f"{where}: rect_window needs win")
            if b.get("enclosure") == "path_tube" and stages[i - 1]["combine"]["kind"] != "MAXPLUS_TRACK":
                err.append(f"{where}: path_tube children need a MAXPLUS_TRACK parent stage")
        for d, w in enumerate(b.get("win", [])):  # I7b: [lo, hi] pairs
            if isinstance(w, list) and len(w) == 2 and w[0] > w[1]:
                err.append(f"{where}: bank/win/{d}: need lo <= hi")
        lat = b.get("lattice", b["kind"])
        if lat in ("a3star", "a2star"):
            if b.get("metric", "none") == "none" or "mu" not in b:
                err.append(f"{where}: lattice {lat} needs metric and mu")
        # selector
        s = st["select"]
        final = i == K - 1
        if s["kind"] == "chi2_tail" and ("q" not in s or "dof" not in s):
            err.append(f"{where}: chi2_tail needs q and dof")
        sp_i = spectra.get(st.get("spectra"))
        if sp_i is not None and sp_i.get("antenna", "per_detector") == "ab":
            if "dof" in s and int(s["dof"]) != 2 * int(st["N"]):
                err.append(f"{where}: antenna 'ab' stage needs dof = 2 N = {2 * int(st['N'])}, got {s['dof']}")
        if s["kind"] == "union_final" and not final:
            err.append(f"{where}: union_final only at the final stage")
        if s["kind"] == "union_final" and "alpha" not in s:
            err.append(f"{where}: union_final needs alpha")
        if final and s["kind"] not in ("union_final", "empirical"):
            err.append(f"{where}: final stage selector must be union_final (certified) or empirical")
    return err


def validate(plan):
    """Raise SchemaError unless the plan satisfies vernier-plan/1 and the semantic rules."""
    errs = schema_errors(plan, "vernier-plan/1")
    if errs:
        raise SchemaError("plan (schema)", errs)
    errs = check_semantics(plan)
    if errs:
        raise SchemaError("plan (semantics)", errs)
    return plan


def uncertifiable_reasons(plan):
    """Why a run of this plan can only be 'measured only' (empty list: certifiable)."""
    out = []
    wf = (plan.get("meta") or {}).get("weightfix")
    wf_ok = isinstance(wf, dict) and int(wf.get("version", 0) or 0) >= 1 and isinstance(wf.get("base"), dict)
    for sp in plan.get("spectra", []):
        if sp.get("term_weight"):
            # a weighted plan is certifiable only with the gap-aware weighted certificate
            # (vernier.weighted_gapcert, planner_adapters atlas route): meta.weightfix (base thresholds, mark_weights) and
            # the per-tile weighted adapt_dof (adapt_dof + q_t) on every stage that reads the weighted provider.
            # Without them (hand-weighted plans, the weighted-plan guard) the weighted law has no certificate on gapped data.
            stg = [st for st in plan.get("stages", []) if st.get("spectra") == sp["id"]]
            if not wf_ok:
                out.append(f"spectra {sp['id']}: term_weight without meta.weightfix (no gap-aware weighted certificate: "
                           "family certificates of the weighted chi2 law assume gap-free data and measured below their "
                           "depth on gapped data)")
            elif not all(st["select"].get("adapt_dof") and st["select"].get("q_t") for st in stg):
                out.append(f"spectra {sp['id']}: term_weight stages need the weighted adapt_dof (gapseg.adapt_plan) for "
                           "the gap-aware weighted certificate")
    # soundness: non-central segments.select 'list' providers (every certificate law assumes the bank's
    # centred contiguous span; gap_law / gapseg took the reference metric from the selected segments)
    from . import gap_law as _gl
    out += _gl.list_selection_reasons(plan)
    for st in plan["stages"]:
        s = st["select"]
        if s["kind"] == "empirical":
            out.append(f"stage {st['k']}: empirical selector")
        if s.get("cap", {}).get("overflow") == "drop_lowest":
            out.append(f"stage {st['k']}: cap overflow policy drop_lowest")
        bt = (st.get("combine") or {}).get("blocktab")
        if bt is not None and not (float(bt.get("hr_fd", 0.0)) > 0.0 and float(bt.get("hr_fdd", 0.0)) > 0.0):
            # shared block table: the certificate's capture term (vernier.blocktab.stage_capture) needs the drift bounds that the
            # executor enforces; without them the reference-drift error is unbounded
            out.append(f"stage {st['k']}: combine.blocktab without drift bounds hr_fd, hr_fdd > 0")
    return out
