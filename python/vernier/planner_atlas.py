# SPDX-License-Identifier: GPL-3.0-or-later
"""Frontier atlas (python/vernier/data/frontier.jsonl): certified rows and search designs as Vernier plans."""
import importlib.resources
import copy
import json
import math
import os
import re
from pathlib import Path

from . import planner_shapes as _shapes

_REPO_ROOT = Path(__file__).resolve().parents[2]


def default_atlas_path():
    """Resolve the default certified atlas path ($VERNIER_ATLAS, package data, or source-tree fallback)."""
    env = os.environ.get("VERNIER_ATLAS")
    if env:
        return Path(env)
    try:
        pkg_path = Path(str(importlib.resources.files("vernier").joinpath("data", "frontier.jsonl")))
        if pkg_path.is_file():
            return pkg_path
    except Exception:
        pass
    pkg_direct = Path(__file__).resolve().parent / "data" / "frontier.jsonl"
    if pkg_direct.is_file():
        return pkg_direct
    return _REPO_ROOT / "atlas" / "frontier.jsonl"


DEFAULT_ATLAS_PATH = default_atlas_path()
_ATLAS_CACHE = {}

PASS_CENTRAL_B = 202.0
DAY = 86400.0
REF_B = _shapes.REF_B


def _coerce_ladder(row):
    """Extract a clean [(T_k, L_k), ...] ladder from an atlas map.json row."""
    raw = row.get("ladder") or []
    tr = float(row.get("T_read") or 0.0)
    t0 = float(row.get("T0") or 0.0)
    if raw:
        lad = [(float(a), float(b)) for a, b in raw if a and b and a > 0 and b > 0]
        if lad:
            if tr <= 0:
                tr = max(b for _, b in lad)
            return lad, tr
    # Fallback for rows whose label had truncated stages (e.g., R11 decade H, M2_C)
    if tr <= 0:
        s = float(row.get("S") or 0.0)
        tr = s / (2.0 * REF_B) if s > 0 else 365.0 * DAY
    tr = min(_shapes.YEAR, max(1.0, tr))
    if t0 <= 0 or t0 > tr:
        fam = row.get("fam", "")
        if fam == "H":
            t0 = min(tr, 2.0 * DAY)
        elif fam == "C":
            t0 = min(tr, 10.0 * DAY)
        else:
            t0 = tr
    if t0 < tr * 0.99:
        return [(t0, tr), (tr, tr)], tr
    return [(tr, tr)], tr


# An atlas row's embedded `plan` is a design TEMPLATE. The planner conforms it before
# certifying (AtlasShapeAdapter._plan_from_row_impl: conform_dechirp_cell + conform_plan -- the inter-segment drift
# lattice and sc_R = 0 of ss_chain StackSlide stages, the MTF de-chirp cell prep.tile.dfd, child windows covering the
# decoded parent cells, the final threshold sized to alpha, caps), and the row's certificate and depth belong to that
# conformed plan (AtlasEntry.to_design). Run as-is, a template can deliver nothing near its D: injection runs of the raw
# templates of unify-0370 / unify-0388 (ss_chain, sc_a cols.fd 2 / 20: stage-0 bank anchored on the 2 provider columns,
# 1.3e-3 / 2.5e-3 of the drift lattice, noise-free stage 0 retains 0 of lambda) and sj-n3-e1500-r0-n3_k6_fex1_st4
# (mtf: no de-chirp cell, child windows [1,1,1] instead of [1,2,3], x_fin 97.8 instead of the certified 106.5)
# measured 0-1 detections at D_cert. Fail closed: refuse_atlas_template() stops injection harnesses and measured-only
# runs from executing a template whose plan hash is not its certificate's plan hash.
_TEMPLATE_INDEX = {}


def _template_index():
    """{sha256(template plan): (row id, certificate plan_sha256 or None)} over the shipped atlas files (cached)."""
    from . import plan as _plan
    paths = [default_atlas_path()]
    for extra in ("frontier_scafix.jsonl", "frontier_twodof.jsonl"):
        p = paths[0].parent / extra
        if p.is_file():
            paths.append(p)
    key = tuple(str(p.resolve()) for p in paths if p.is_file())
    if key in _TEMPLATE_INDEX:
        return _TEMPLATE_INDEX[key]
    # building costs ~4 s (parse + hash ~1500 plans); a small on-disk copy keyed by the files' size and mtime makes it
    # ~10 ms for later processes (injection workers fork one child per run)
    import hashlib
    stamp = hashlib.sha256(json.dumps([[k, os.stat(k).st_size, os.stat(k).st_mtime_ns] for k in key]).encode()).hexdigest()
    cdir = Path(os.environ.get("VERNIER_CACHE_DIR") or (Path.home() / ".cache" / "vernier"))
    cfile = cdir / f"atlas_template_index_{stamp[:20]}.json"
    try:
        with open(cfile) as f:
            idx = {k: tuple(v) for k, v in json.load(f).items()}
        _TEMPLATE_INDEX[key] = idx
        return idx
    except (OSError, ValueError):
        pass
    idx = {}
    for p in paths:
        if not p.is_file():
            continue
        with open(p) as f:
            for line in f:
                if not line.strip():
                    continue
                r = json.loads(line)
                pl = r.get("plan")
                if not isinstance(pl, dict):
                    continue
                c = r.get("cert")
                idx[_plan.sha256(pl)] = (str(r.get("id")), c.get("plan_sha256") if isinstance(c, dict) else None)
    _TEMPLATE_INDEX[key] = idx
    try:
        cdir.mkdir(parents=True, exist_ok=True)
        tmp = cfile.with_suffix(f".tmp{os.getpid()}")
        with open(tmp, "w") as f:
            json.dump(idx, f)
        os.replace(tmp, cfile)
    except OSError:
        pass
    return idx


def atlas_template_row(plan_doc):
    """Id of the atlas row whose embedded design template is byte-identical (canonical plan sha256) to plan_doc while
    the row's certificate belongs to another plan (the conformed one) or the row has none; else None."""
    from . import plan as _plan
    try:
        sha = _plan.sha256(plan_doc)
    except (TypeError, ValueError):
        return None
    hit = _template_index().get(sha)
    if hit is None or hit[1] == sha:
        return None
    return hit[0]


def refuse_atlas_template(plan_doc, what="run"):
    """Raise ValueError when plan_doc is an atlas row's unconformed design template (atlas_template_row). Override for
    deliberate template studies: VERNIER_ALLOW_ATLAS_TEMPLATE=1."""
    if os.environ.get("VERNIER_ALLOW_ATLAS_TEMPLATE") == "1":
        return
    rid = atlas_template_row(plan_doc)
    if rid is not None:
        raise ValueError(
            f"{what}: this plan is the embedded design template of atlas row {rid!r}, not its certified plan; the row's "
            f"depth and certificate belong to the conformed plan (vernier.atlas() entry .to_design(), or the planner). "
            f"Set VERNIER_ALLOW_ATLAS_TEMPLATE=1 to run the template deliberately.")


def atlas_row_truncated(row):
    """Why a label-only atlas row cannot be translated faithfully ('' if it can). Ladders parsed from truncated labels
    can omit stages:
      - 'K=n L/d=a,b,...' with fewer than n values (C family: the coherent ladder stops early, e.g. unify-0539:
        3 of 9 levels, last T = 140 d of 365 d; unify-0167: 5 of 9, 228 d);
      - a coherent-final (C) row whose last coherent L < 0.95 T_read;
      - an H row whose label announces '| fine h_F x d' but whose ladder has no stage with T ~ h_F (unify-0126:
        the fine stage is lost, the plan ends with the 4.2-d semicoherent stage).
    Such rows certify a depth that the translated plan does not deliver; the planner rejects them."""
    lab = str(row.get("label", "") or "")
    lad = row.get("ladder") or []
    try:
        lad = [(float(a), float(b)) for a, b in lad]
    except (TypeError, ValueError):
        lad = []
    m = re.search(r"K=(\d+)\s+L/d=([0-9.,]+)", lab)
    if m:
        vals = [v for v in m.group(2).split(",") if v.strip()]
        if len(vals) < int(m.group(1)):
            return f"label lists {len(vals)} of K={m.group(1)} coherent levels"
    fam = str(row.get("family", row.get("fam", "")))
    tr = float(row.get("T_read") or 0.0)
    if fam == "C" and lad and tr > 0 and max(b for _, b in lad) < 0.95 * tr:
        return f"last coherent level {max(b for _, b in lad) / 86400.0:.1f} d < 0.95 T_read"
    mf = re.search(r"\|\s*fine\s+h_F\s+([0-9.]+)\s*d", lab)
    if fam == "H" and mf and lad:
        hf = float(mf.group(1)) * 86400.0
        if not any(abs(a - hf) <= 0.1 * hf for a, _ in lad):
            return f"fine stage h_F = {mf.group(1)} d missing from the ladder"
    if fam == "SS-chain" or str(row.get("shape", "")) == "ss_chain":
        why = ss_chain_label_mismatch(row)
        if why:
            return why
    why = n4_label_mismatch(row)
    if why:
        return why
    return ""


def ss_chain_label_mismatch(row):
    """SS-chain label completeness check: the label lists the design's stages '[M .. gam .. J .. L ..] > ...' and their pass
    probabilities ('pass probs p_0, ..., p_{K-2}'). A truncated label leaves the plan with fewer stages or default
    thresholds, i.e. not the certified design."""
    lab = str(row.get("label", "") or "")
    if "[M " not in lab:
        return ""
    n_st = len(re.findall(r"\[M \d+ gam [0-9.]+ J \d+ L \d+\]", lab))
    if lab.count("[M ") != n_st:
        return f"label cut inside the stage list ({n_st} complete of {lab.count('[M ')} stages)"
    lad = row.get("ladder") or (row.get("plan") or {}).get("stages") or []
    if lad and len(lad) != n_st:
        return f"label lists {n_st} stages, ladder has {len(lad)}"
    if n_st > 1:
        m = re.search(r"pass probs\s+([0-9.eE+-]+(?:\s*,\s*[0-9.eE+-]+)*)", lab)
        toks = [t.strip() for t in m.group(1).split(",")] if m else []
        ok = len(toks) == n_st - 1
        for t in toks:
            try:
                ok = ok and not t.endswith(".") and float(t) > 0.0
            except ValueError:
                ok = False
        if not ok:
            return f"label cut before the {n_st - 1} pass probabilities"
    return ""


_N4_STAGE_RE = re.compile(r"\[G=(\d+) L=([0-9.]+)d mu=([0-9.]+) p=([0-9.]+(?:[eE][+-]?\d+)?|UB)\]")


def n4_label_mismatch(row):
    """Check that a label-only N4 (SC-BCC) row's translated plan matches the stage list in its label
    ('[G=96 L=152.5d mu=0.301 p=4.2e-04] > ... > [G=1 L=... mu=0.032 p=UB] | tK=...'). Returns why the row's plan is not its
    certified design ('' when the label has no N4 stage list or the plan matches it: same number of stages, N_k = G_k,
    mu_k and the non-final tails equal to the label's rounding)."""
    lab = str(row.get("label", "") or "")
    params = row.get("params")
    if "[G=" not in lab or (isinstance(params, dict) and "Tp_d" in params):
        return ""      # rows with N4 params are translated by n4_to_plan (faithful); labels of those rows are cut
    st_l = _N4_STAGE_RE.findall(lab)
    if lab.count("[G=") > len(st_l) or not st_l or st_l[-1][3] != "UB":
        return f"N4 label truncated: {len(st_l)} complete stage(s), final stage missing"
    plan = row.get("plan")
    if not isinstance(plan, dict) or not plan.get("stages"):
        return ""
    ps = plan["stages"]
    if len(ps) != len(st_l):
        return f"N4 label lists {len(st_l)} stages, the translated plan has {len(ps)}"
    for k, ((G, _L, mu, p), st) in enumerate(zip(st_l, ps)):
        if int(st.get("N", 0)) != int(G):
            return f"N4 stage {k}: G = {G} in the label, N = {st.get('N')} in the plan"
        mu_p = float(st.get("bank", {}).get("mu", 0.0))
        if abs(mu_p - float(mu)) > 6e-4:
            return f"N4 stage {k}: mu = {mu} in the label, {mu_p:.4f} in the plan"
        if p != "UB":
            q = st.get("select", {}).get("q")
            if q is None or abs(math.log(float(q) / float(p))) > 0.06:
                return f"N4 stage {k}: p = {p} in the label, q = {q} in the plan"
    return ""


def _parse_unify_label(label, shape):
    """Extract explicit spectra oversampling, tree, mismatch, and per-stage p metadata from atlas row label strings."""
    s = str(label or "")
    out = {}
    m = re.search(r"\bS_sub[ =]+(\d+)", s)
    if m:
        out["P_spec"] = _shapes._snap_P(min(16, 2 * max(1, int(m.group(1)))))
    elif shape in ("h", "ss_chain"):
        m_gam = re.search(r"\bgam[ =]+(\d+)", s)
        if m_gam:
            out["P_spec"] = _shapes._snap_P(min(8, max(2, int(m_gam.group(1)))))
    m_ps = re.search(r"\bP_?s[ =]+(\d+)", s)
    if m_ps:
        out["P_fine_spec"] = _shapes._snap_P(min(64, max(4, int(m_ps.group(1)))))
    m_lt = re.search(r"\bL_tr[ =]+(\d+)", s)
    if m_lt:
        out["L_tree"] = max(1, min(14, int(m_lt.group(1))))
    m_gi = re.search(r"\bG_inc[ =]+(\d+)", s)
    if m_gi:
        out["G_inc"] = max(1, int(m_gi.group(1)))
    m_cs = re.search(r"\bCS\(R=(\d+)\)", s)
    if m_cs:
        out["tree_Ms"] = max(0, min(3, int(m_cs.group(1))))
    if shape == "ss_chain":
        m_js = re.search(r"\bJ_s[ =]+(\d+)", s)
        if m_js:
            out["coarse_cols_fd"] = max(1, min(4096, int(m_js.group(1))))
    elif shape == "h":
        m_lz = re.search(r"\bLz[ =]+(\d+)", s)
        if m_lz:
            out["coarse_cols_fd"] = max(1, min(4096, int(m_lz.group(1))))
    m_pp = re.search(r"pass probs\s+([0-9.eE+-]+)", s)
    ps_all = [float(x) for x in re.findall(r"\bp[ =]+([0-9]+(?:\.[0-9]+)?(?:[eE][+-]?\d+)?)", s)]
    if m_pp:
        try:
            ps_all.insert(0, float(m_pp.group(1)))
        except ValueError:
            pass
    ps_ok = [p for p in ps_all if 1e-30 < p < 0.5]
    if ps_ok:
        out["p_stages"] = ps_ok
    if shape == "coherent_prefix":
        m_mu_list = re.search(r"\bmu[ =]+([0-9.,eE+-]+)", s)
        m_sig = re.search(r"\bsigma_e[ =]+([0-9.eE+-]+)", s)
        if m_mu_list:
            mus = []
            for tok in m_mu_list.group(1).split(","):
                tok = tok.strip()
                if not tok:
                    continue
                try:
                    v = float(tok)
                    if 0.005 <= v <= 1.0:
                        mus.append(v)
                except ValueError:
                    pass
            if mus:
                out["mu0"] = max(0.01, min(0.5, mus[0]))
                if len(mus) > 1:
                    out["mu_stages"] = [max(0.01, min(0.5, v)) for v in mus]
        elif m_sig:
            out["mu0"] = max(0.01, min(0.5, float(m_sig.group(1))))
        m_ts = re.search(r"\bTs[ =]+([0-9.eE+-]+)\s*d\b", s)
        if m_ts:
            try:
                ts_d = float(m_ts.group(1))
                if 0.05 <= ts_d <= 365.0:
                    out["T_fine_target"] = ts_d * DAY
            except ValueError:
                pass
        # Coherent dof=4 2F thresholds x=x0,x1,... -> exact survival probabilities q_k = (1 + x/2) * exp(-x/2)
        if "p_stages" not in out:
            m_xs = re.search(r"\bx[ =]+([0-9.,eE+-]+)", s)
            if m_xs:
                qs = []
                for tok in m_xs.group(1).split(","):
                    tok = tok.strip()
                    if not tok or tok.endswith("."):
                        continue
                    try:
                        xv = float(tok)
                        if 1.0 <= xv <= 120.0:
                            qv = (1.0 + 0.5 * xv) * math.exp(-0.5 * xv)
                            if 1e-30 < qv < 0.9:
                                qs.append(qv)
                    except ValueError:
                        pass
                if qs:
                    out["p_stages"] = qs
    return out


def unify_p_stages_defaulted(row):
    """Fail-closed check: a label-only fdmt_subcoh_zoom row whose label records only p0 would be built
    with the planner's default pass probability (q = 1e-6, build_plan_from_ladder) at every intermediate stage, not the
    certified design's p_k, so the row's D does not hold for the plan as built. Returns the reason when the row's plan
    has intermediate chi2_tail stages whose thresholds the label does not give, else None."""
    if _shapes.canonical_shape(row.get("shape") or row.get("fam", "")) != "fdmt_subcoh_zoom":
        return None
    if not str(row.get("id", "")).startswith("unify-"):   # label-only rows only (parameterised rows are exact)
        return None
    if (row.get("params") or {}).get("p_stages"):
        return None
    plan = row.get("plan") or {}
    mids = [s for s in plan.get("stages", [])[:-1] if (s.get("select") or {}).get("kind") == "chi2_tail"][1:]
    if not mids:
        return None
    parsed = _parse_unify_label(row.get("label", ""), "fdmt_subcoh_zoom")
    if len(parsed.get("p_stages") or []) > 1:
        return None
    return (f"atlas row {row.get('id')} runs {len(mids)} intermediate stage(s) at the default q "
            f"{sorted({s['select'].get('q') for s in mids})} (label gives only p0), not the certified p_k: measured-only")


def _row_plan_from_unify(row):
    shape = _shapes.canonical_shape(row.get("fam", ""))
    lad, tr = _coerce_ladder(row)
    t_max = max(tr, max(b for _, b in lad))
    # Cap window to 1 year (reference problem)
    if t_max > _shapes.YEAR:
        scale = _shapes.YEAR / t_max
        lad = [(min(a * scale, b * scale), b * scale) for a, b in lad]
        tr = min(tr, _shapes.YEAR)
    parsed = _parse_unify_label(row.get("label", ""), shape)
    p0 = row.get("p0")
    mu_fin = row.get("mu_fin")
    p_stages = parsed.get("p_stages") or ([float(p0)] if p0 and 0 < float(p0) < 0.5 else None)
    if "mu_stages" in parsed:
        ml = list(parsed["mu_stages"])
        mu_stages = [ml[min(i, len(ml) - 1)] for i in range(max(1, len(lad)))]
        if mu_fin and 0 < float(mu_fin) < 2:
            mu_stages[-1] = float(mu_fin)
    elif mu_fin and 0 < float(mu_fin) < 2:
        mu_stages = [parsed.get("mu0", 0.3)] * (len(lad) - 1) + [float(mu_fin)]
    elif "mu0" in parsed:
        mu_stages = [parsed["mu0"]] * max(1, len(lad))
    else:
        mu_stages = None
    kw = {}
    for k in ("P_spec", "P_fine_spec", "coarse_cols_fd", "L_tree", "G_inc", "tree_Ms", "T_fine_target"):
        if k in parsed:
            kw[k] = parsed[k]
    return _shapes.build_plan_from_ladder(
        shape,
        lad,
        tr,
        box=_shapes.ATLAS_BOX,
        data_layout=_shapes.REF_DATA_LAYOUT,
        price_set="paper-V2",
        objective="b_incl",
        budget=float(row.get("C_incl") or row.get("C_excl") or 1e12),
        p_stages=p_stages,
        mu_stages=mu_stages,
        meta={
            "atlas_source": row.get("src", "UNIFY"),
            "family": row.get("fam", ""),
            "label": str(row.get("label", ""))[:200],
        },
        **kw,
    )


def _atlas_entry(entry_id, source, shape, family, certified, c_excl, c_incl, depth, plan_doc, params=None, label=""):
    stages = plan_doc["stages"]
    t_read = float(plan_doc.get("meta", {}).get("T_read_logical", plan_doc["data"]["T_read"]))
    t0 = float(stages[0]["T"])
    tk = float(stages[-1]["T"])
    delta = int(stages[0].get("wander", {}).get("delta", [0, 0])[0])
    ladder = [[round(float(s["T"]), 4), round(float(s["L"]), 4)] for s in stages]
    rec = {
        "id": entry_id,
        "source": source,
        "shape": shape,
        "family": family,
        "certified": bool(certified),
        "C_excl": float(c_excl),
        "C_incl": float(c_incl),
        "D": float(depth),
        "T_read": t_read,
        "T_0": t0,
        "T_K": tk,
        "delta": delta,
        "ladder": ladder,
        "label": str(label)[:240],
        "plan": plan_doc,
    }
    if params is not None:
        rec["params"] = params
    return rec


# Certifier rule an atlas row's `certified` flag refers to: the current rule is the rigorous refinement-stage
# survivor bound of cert.py (correlated arb bound, never above Q14). A row whose `cert_rule` differs is flagged and
# must be re-certified with cert.py before it is used as certified.
CERT_RULE = "correlated-1"


def row_cert_current(row):
    """True if the row is certified under the current certifier rule (CERT_RULE)."""
    return bool(row.get("certified")) and row.get("cert_rule") == CERT_RULE


def stale_certified_rows(rows=None):
    """Rows marked certified under an older certifier rule (no or old `cert_rule`): re-certify before use."""
    rows = load_atlas() if rows is None else rows
    return [r for r in rows if r.get("certified") and r.get("cert_rule") != CERT_RULE]


def _row_for_law(row, law):
    """A row certified under cos2/1 read under linear/1 falls back to its linear/1 depth and certificate
    (recert.D_main_linear / recert_linear), so linear/1 certificates reproduce exactly. A linear/1 row stays valid
    under cos2/1 (1 - m <= cos^2(sqrt m)); it is used as stored. Rows lowered to their own re-derivation keep the
    0.1.0 values (recert.D_v010, cert_v010) for the linear/1 legacy reproduction mode only."""
    from . import retained as _ret
    rl = (row.get("recert") or {}).get("law", _ret.LINEAR)
    if law == _ret.LINEAR and "D_v010" in (row.get("recert") or {}):
        # legacy 0.1.0 reproduction (not a certified mode): the depth / certificate stored by 0.1.0, which lay above
        # the row's own re-derivation (recert.D_main) and were lowered to it
        out = dict(row, D=float(row["recert"]["D_v010"]))
        if "cert_v010" in row:
            out["cert"] = row["cert_v010"]
        out.pop("cert_v010", None)
        if isinstance(row.get("params"), dict) and row["params"].get("strip_shift"):
            # strip-shift rows (bank shift "strip", residue-averaged certificate): 0.1.0 ran stage 0 with "per_segment"
            out["params"] = {k: v for k, v in row["params"].items() if k != "strip_shift"}
            if isinstance(row.get("plan"), dict):
                plan = copy.deepcopy(row["plan"])
                if plan["stages"][0]["bank"].get("shift") == "strip":
                    plan["stages"][0]["bank"]["shift"] = "per_segment"
                out["plan"] = plan
        return out
    if law != _ret.LINEAR or rl == _ret.LINEAR:
        return row
    rec = row["recert"]
    out = dict(row, D=float(rec["D_before"]), recert=row.get("recert_linear"))
    out.pop("recert_linear", None)
    if "cert_linear" in row:
        out["cert"] = row["cert_linear"]
    out.pop("cert_linear", None)
    return out


def row_uses_antenna_ab(r):
    """The row's design uses dominant-response (antenna 'ab', 2-dof) coarse stages."""
    par = r.get("params")
    if isinstance(par, dict) and par.get("ab"):
        return True
    for sp in (r.get("plan") or {}).get("spectra", []):
        if sp.get("antenna", "per_detector") == "ab":
            return True
    return False


def row_uses_antenna_f(r):
    """The row's design uses antenna 'f' (4-dof F-statistic sc_a) coarse stages."""
    if r.get("antenna_f"):
        return True
    for sp in (r.get("plan") or {}).get("spectra", []):
        if sp.get("antenna", "per_detector") == "f":
            return True
    return False


def _scafix_rows():
    """Certified antenna 'f' variants of the long-segment sc_a designs (N3 / MTF / SS-chain), shipped next to
    the default atlas in data/frontier_scafix.jsonl. Loaded with the default atlas unless antenna_f=False."""
    if "_scafix" not in _ATLAS_CACHE:
        rows = []
        try:
            p = Path(str(importlib.resources.files("vernier").joinpath("data", "frontier_scafix.jsonl")))
            if p.is_file():
                from . import retained as _ret
                with open(p) as f:
                    rows = [_row_for_law(json.loads(line), _ret.current()) for line in f if line.strip()]
        except (ModuleNotFoundError, FileNotFoundError):
            rows = []
        _ATLAS_CACHE["_scafix"] = rows
    return _ATLAS_CACHE["_scafix"]


def load_atlas(path=None, antenna_ab=False, antenna_f=None, keep_mask=False):
    """Load frontier.jsonl into memory (cached by resolved path and retained-power law; honours $VERNIER_ATLAS). Rows
    whose design uses antenna 'ab' (2-dof) stages are returned only with antenna_ab=True (planner knob `antenna_ab`,
    CPU only)."""
    from . import retained as _ret
    p = Path(path) if path else default_atlas_path()
    law = _ret.current()
    key = (str(p.resolve()), law)
    if key in _ATLAS_CACHE:
        rows = _ATLAS_CACHE[key]
        return _with_options(rows, path, antenna_ab, antenna_f, keep_mask)
    if not p.is_file():
        raise FileNotFoundError(f"atlas file not found: {p}")
    rows = []
    with open(p) as f:
        for line in f:
            if line.strip():
                rows.append(_row_for_law(json.loads(line), law))
    _ATLAS_CACHE[key] = rows
    return _with_options(rows, path, antenna_ab, antenna_f, keep_mask)


def _with_options(rows, path, antenna_ab, antenna_f, keep_mask=False):
    """Option rows of the default atlas: 2-dof rows (antenna_ab, default off) and antenna 'f' rows
    (antenna_f: default on, i.e. None = $VERNIER_ANTENNA_F != "0")."""
    if antenna_f is None:
        antenna_f = os.environ.get("VERNIER_ANTENNA_F", "1") != "0"
    out = [r for r in rows if (antenna_ab or not row_uses_antenna_ab(r)) and (antenna_f or not row_uses_antenna_f(r))]
    if path is None:
        if antenna_ab:
            out = out + _twodof_rows()
        if antenna_f and not os.environ.get("VERNIER_ATLAS"):   # a custom atlas ($VERNIER_ATLAS) is taken as is
            out = out + _scafix_rows()
        if keep_mask and not os.environ.get("VERNIER_ATLAS"):
            out = out + _keep_rows()
    return out


def _keep_rows():
    """Certified keep-mask designs (N2 family certifier with the keep override: dof 2 x kept, keep thresholds,
    kept-term capture), shipped in data/frontier_keep.jsonl; reference box only (rows carry the keep plan and no
    params); used only with the planner knob keep_mask."""
    if "_keep" not in _ATLAS_CACHE:
        rows = []
        try:
            p = Path(str(importlib.resources.files("vernier").joinpath("data", "frontier_keep.jsonl")))
            if p.is_file():
                with open(p) as f:
                    rows = [json.loads(line) for line in f if line.strip()]
        except (ModuleNotFoundError, FileNotFoundError):
            rows = []
        _ATLAS_CACHE["_keep"] = rows
    return _ATLAS_CACHE["_keep"]


def _twodof_rows():
    """Certified designs with dominant-response (2-dof) coarse stages, shipped next to the default atlas in
    data/frontier_twodof.jsonl (family N2 law with the antenna_ab retained factor); used only with antenna_ab=True."""
    if "_twodof" not in _ATLAS_CACHE:
        rows = []
        try:
            p = Path(str(importlib.resources.files("vernier").joinpath("data", "frontier_twodof.jsonl")))
            if p.is_file():
                with open(p) as f:
                    rows = [json.loads(line) for line in f if line.strip()]
        except (ModuleNotFoundError, FileNotFoundError):
            rows = []
        _ATLAS_CACHE["_twodof"] = rows
    return _ATLAS_CACHE["_twodof"]


def row_executable(r):
    """False for atlas rows flagged certified-but-not-executable ("executable": false): the conformed reference plan
    exceeds the executor's int32 children-bank reach (bank.c region_cbox, twins_bank.children_reach). The row keeps
    its D and certificate; the planner never picks it."""
    return r.get("executable", True) is not False


def nearest_seeds(
    atlas, budget, shape=None, objective="core_s", n=12, box=None,
    require_params=False, table=None, time_costs=None, certified_only=False,
):
    """Return up to n atlas seeds nearest in log-budget (directly in wall-clock time when `time_costs` is given,
    else scaled by box volume ratio), plus safe below-budget (and certified) feasible seeds."""
    cost_key = "C_excl" if objective == "b_excl" else "C_incl"

    pool = [r for r in atlas if r.get(cost_key, 0.0) > 0]
    if shape is not None:
        sh = _shapes.canonical_shape(shape)
        pool = [r for r in pool if r["shape"] == sh]
    if require_params:
        pool = [r for r in pool if r.get("params") is not None]
    if certified_only:
        pool = [r for r in pool if r.get("certified")]
    # rows flagged not executable (the executor's int32 children reach, twins_bank.children_reach) are never seeds
    pool = [r for r in pool if row_executable(r)]
    if not pool:
        return []

    # P5: seed directly in measured wall-clock time when time_costs is available (also on degenerate boxes,
    # whose time_costs are the rows' prices on the box in the objective's units)
    if time_costs and (objective in ("core_s", "wall_s", "wall_1t", "wall_8t") or
                       (box is not None and _shapes.box_is_degenerate(box))):
        timed_pool = [r for r in pool if r["id"] in time_costs]
        if timed_pool:
            bud = max(1e-12, float(budget))
            log_b = math.log(bud)
            by_dist = sorted(
                timed_pool,
                key=lambda r: (abs(math.log(max(1e-12, time_costs[r["id"]][0])) - log_b), -time_costs[r["id"]][1]),
            )
            selected = list(by_dist[:n])
            seen = {r["id"] for r in selected}
            # Always include top certified feasible rows so uncertified rows never crowd out the Pareto frontier
            cert_below = sorted(
                [r for r in timed_pool if r.get("certified") and time_costs[r["id"]][0] <= bud * (1.0 + 1e-9) and r["id"] not in seen],
                key=lambda r: (-time_costs[r["id"]][1], time_costs[r["id"]][0]),
            )
            for r in cert_below[: max(4, n // 2)]:
                selected.append(r)
                seen.add(r["id"])
            feas_below = sorted(
                [r for r in timed_pool if time_costs[r["id"]][0] <= bud * (1.0 + 1e-9) and r["id"] not in seen],
                key=lambda r: (-time_costs[r["id"]][1], time_costs[r["id"]][0]),
            )
            selected.extend(feas_below[: max(4, n // 2)])
            return selected

    vol_ratio = _shapes.box_volume_ratio(box) if box is not None else 1.0
    if objective in ("core_s", "wall_s", "wall_1t", "wall_8t"):
        from . import prices as _prices
        b_per_ns = _prices.table_b_per_ns(table) if table is not None else _prices.REFERENCE_BASELINE["b_per_ns_ref"]
        scale8 = _prices.table_metadata(table)["scale8"] if (table is not None and objective == "wall_8t") else (
            _prices.REFERENCE_BASELINE["default_scale8"] if objective == "wall_8t" else 1.0
        )
        eff_budget = max(1.0, float(budget) * scale8 * b_per_ns * 1e9 / max(1e-12, vol_ratio))
    else:
        eff_budget = max(1.0, float(budget) / max(1e-12, vol_ratio))

    log_b = math.log(eff_budget)
    by_dist = sorted(pool, key=lambda r: (abs(math.log(max(1.0, r[cost_key])) - log_b), -r["D"]))
    selected = list(by_dist[:n])
    seen = {r["id"] for r in selected}

    below = sorted(
        [r for r in pool if r[cost_key] <= 0.7 * eff_budget and r["id"] not in seen],
        key=lambda r: (-r["D"], -r[cost_key]),
    )
    selected.extend(below[: max(2, n // 2)])
    return selected


def frontier_curve(atlas, budgets, objective="b_incl", certified_only=True):
    """Compute the Pareto frontier D(budget) over the atlas for a list of budgets."""
    cost_key = "C_excl" if objective == "b_excl" else "C_incl"
    rows = [r for r in atlas if (not certified_only or r.get("certified")) and r.get(cost_key, 0.0) > 0]
    out = []
    for bud in budgets:
        feas = [r for r in rows if r[cost_key] <= bud * (1.0 + 1e-9)]
        if not feas:
            out.append({"budget": float(bud), "D": 0.0, "winner": None})
        else:
            w = max(feas, key=lambda r: (r["D"], -r[cost_key]))
            out.append({"budget": float(bud), "D": float(w["D"]), "winner": w["id"], "shape": w["shape"], "cost": float(w[cost_key])})
    return out
