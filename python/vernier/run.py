# SPDX-License-Identifier: GPL-3.0-or-later
"""Run a plan: hash checks, tiles over a process pool (threads inside each tile), merge, conformance, run report.

    res = run(plan, data, certificate, nthreads=4, processes=2, out_dir="runs/x")
    res.report            # vernier-run-report/1 (also out_dir/run.report.json)
    res.candidates        # merged candidates (also out_dir/candidates.npz), tile order, deterministic

Every tile is checkpointed by the C executor (out_dir/tiles/tile_*.vnt); a second call with the same out_dir resumes:
finished tiles are read back, the rest is computed. Workers are started with the 'spawn' method (OpenMP is not
fork-safe) and each opens the plan and the data set itself.
"""
import json
import os
import platform
import resource
import time
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from pathlib import Path

import numpy as np

from . import __version__, cert as certmod, lowlevel, plan as planmod, prices, report as reportmod

CAND_FIELDS = ("tile", "f", "fd", "fdd", "stat", "chain", "cluster", "flags", "cluster_size", "shift_id")
EXEC_UNCERTIFIED = 1
EXEC_NO_CHECKPOINT = 2


class RunResult:
    def __init__(self, report, candidates, out_dir, tiles):
        self.report, self.candidates, self.out_dir, self.tiles = report, candidates, Path(out_dir), tiles

    def __repr__(self):
        return (f"RunResult({self.report['status']!r}, {self.report['candidates']['n']} candidates, "
                f"{len(self.tiles)} tiles, out_dir={str(self.out_dir)!r})")


# ---- workers -----------------------------------------------------------------------------------------------------
_W = {}


def data_content_sha256(desc):
    """Content id of a resolved lowlevel.Data description (decision I8): SHA-256 over, per detector block, its name,
    start times and bins ('arrays'), or over the bytes of every SFT file in the given order ('sft_files'). Stored in
    the tile checkpoints (a resume with other content is refused) and part of the default run directory name."""
    import hashlib
    h = hashlib.sha256(b"vernier-data-content/1\n")
    if desc.get("source", "sft_files") == "sft_files":
        for p in desc["sft_paths"]:
            h.update(str(len(str(p))).encode() + b"\n")
            with open(p, "rb") as f:
                for chunk in iter(lambda: f.read(1 << 22), b""):
                    h.update(chunk)
    else:
        for b in desc["arrays"]:
            h.update(str(b["detector"]).encode() + b"\n")
            h.update(memoryview(np.ascontiguousarray(b["t_start"], dtype=np.float64)).cast("B"))
            h.update(memoryview(np.ascontiguousarray(b["bins"], dtype=np.complex64)).cast("B"))
    return h.hexdigest()


def _worker_init(job, cplan=None):
    ll = lowlevel.load(job["lib"])
    if job["mock"]:
        ll.mock(True, job.get("crash_tile", -1))
    _W["ll"] = ll
    _W["plan"] = cplan if cplan is not None else lowlevel.Plan(ll, job["plan_bytes"])
    _W["data"] = lowlevel.Data(ll, job["data"]) if job["data"] is not None else None
    _W["job"] = job


def _run_tile(t):
    job, ll = _W["job"], _W["ll"]
    out = lowlevel.execute_tile(ll, _W["plan"], _W["data"], t, nthreads=job["nthreads"],
                                arena_bytes=job["arena_bytes"], flags=job["flags"],
                                cert_plan_sha256=job["cert_plan"], cert_data_sha256=job["cert_data"],
                                cert_K=job["cert_K"], checkpoint_dir=job["ckpt"],
                                data_content_sha256=job["content"],
                                prep_cache_dir=job.get("prep_cache_dir"),
                                base_content_sha256=job.get("base_content"),
                                inject=job.get("inject"), backend=job.get("backend", 0))
    out["maxrss"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
    return out


# ---- helpers -----------------------------------------------------------------------------------------------------
def _load_json(x):
    if x is None or isinstance(x, dict):
        return x
    with open(x) as f:
        return json.load(f)


_HOST_CPU_CACHE = None


def host_info(threads, processes):
    global _HOST_CPU_CACHE
    if _HOST_CPU_CACHE is None:
        cpu, flags = platform.processor() or platform.machine(), []
        try:
            with open("/proc/cpuinfo") as f:
                for line in f:
                    if line.startswith("model name") and cpu in ("", platform.machine(), platform.processor()):
                        cpu = line.split(":", 1)[1].strip()
                    if line.startswith("flags"):
                        have = set(line.split(":", 1)[1].split())
                        flags = [x for x in ("sse4_2", "avx", "avx2", "fma", "avx512f") if x in have]
                        break
        except OSError:
            pass
        _HOST_CPU_CACHE = (cpu or "unknown", tuple(flags))
    cpu, flags = _HOST_CPU_CACHE
    return {"cpu": cpu, "flags": list(flags), "threads": int(threads), "processes": int(processes)}


def machine_info(session_state=None):
    """I9: the run report's machine block: prices.machine_fingerprint plus, when a session record exists
    (prices.session_start_check(state_path) at session start; path from `session_state` or VERNIER_SESSION_STATE),
    its reference score and a CPU-change flag against the recorded fingerprint. Never runs the benchmark itself."""
    fp = prices.machine_fingerprint()
    m = {"fingerprint_id": fp["fingerprint_id"], "cpu_model": fp["cpu_model"], "host_key": fp["host_key"],
         "mhz": fp.get("max_mhz") or fp.get("base_mhz") or fp.get("cpu_mhz"), "flags": list(fp["flags"]),
         "cores": int(fp["cores"]), "memory_gib": fp.get("memory_gib"), "kernel": fp.get("kernel", ""),
         "ref_cpu": prices.REFERENCE_CPU, "ref_score": None, "session": None, "session_fingerprint_id": None,
         "cpu_changed": None}
    path = session_state or os.environ.get("VERNIER_SESSION_STATE")
    if path and Path(path).is_file():
        try:
            rec = json.loads(Path(path).read_text())
            sfp = rec.get("fingerprint", {})
            m["session"] = str(path)
            m["session_fingerprint_id"] = sfp.get("fingerprint_id")
            m["cpu_changed"] = sfp.get("fingerprint_id") != fp["fingerprint_id"]
            if not m["cpu_changed"]:
                m["ref_score"] = float(rec.get("reference_score"))
        except (OSError, ValueError, TypeError):
            pass
    return m


def _sum_counted(dicts):
    out = {"units": {}, "fft_calls": {}, "ns": {}}
    for d in dicts:
        for key in out:
            for k, v in d[key].items():
                out[key][k] = out[key].get(k, 0) + v
    return out


CELL_DUP = 1 << 8   # per-tile cell union (run level, not set by the executor): row kept from a template reported by several cells


def _final_rows(cand):
    """Indices of the rows the I5 check covers: final-stage candidates (cap-declared cluster heads of earlier stages
    live in the padded tile box without final-stage clipping, so two tiles may both declare one template)."""
    n = len(cand["f"])
    keep = np.ones(n, bool)
    if "flags" in cand:
        decl = (np.asarray(cand["flags"]).astype(np.uint32) & np.uint32(1)) != 0
        if "chain" in cand and np.asarray(cand["chain"]).ndim == 2 and np.asarray(cand["chain"]).shape[1] > 0:
            decl &= ~np.isfinite(np.asarray(cand["chain"])[:, -1])
        keep &= ~decl
    return np.flatnonzero(keep)


def template_groups(cand, rows, ftol=1e-9, fdtol=1e-18, fddtol=1e-27):
    """Group ids of `rows` by template: rows whose (f, fd, fdd) agree within tolerances far below any grid step
    (the same lattice point; neighbouring cells compute it from different centre tracks, so fd / fdd differ in the
    last bits, e.g. 3e-25 Hz/s vs an fd step of 1.8e-14). Hierarchical gap clustering f -> fd -> fdd, so groups of
    any size and rows of other templates with equal f / fd in between are handled (adjacent-pair tests are not)."""
    n = len(rows)
    gid = np.zeros(n, np.int64)
    for key, tol in (("f", ftol), ("fd", fdtol), ("fdd", fddtol)):
        v = np.asarray(cand[key], np.float64)[rows]
        order = np.lexsort((v, gid))
        vs, gs = v[order], gid[order]
        new = np.ones(n, bool)
        if n > 1:
            new[1:] = (gs[1:] != gs[:-1]) | (np.diff(vs) > tol)
        gid = np.empty(n, np.int64)
        gid[order] = np.cumsum(new) - 1
    return gid


def duplicate_candidates(cand, ftol=1e-9, fdtol=1e-18, fddtol=1e-27):
    """Pairs (a, b) of candidates of different tiles at the same template (decision I5: must be none, final-stage
    children are clipped with tile faces); for each template reported by several tiles, the first row with every
    other row of another tile. Templates are compared on (f, fd, fdd) within tolerances far below any grid step."""
    n = len(cand["f"])
    if n < 2:
        return []
    tile = np.asarray(cand["tile"])
    if tile.min() == tile.max():
        return []
    rows = _final_rows(cand)
    if len(rows) < 2:
        return []
    gid = template_groups(cand, rows, ftol, fdtol, fddtol)
    order = np.lexsort((rows, gid))
    out = []
    g_s, r_s = gid[order], rows[order]
    starts = np.flatnonzero(np.r_[True, g_s[1:] != g_s[:-1]])
    ends = np.r_[starts[1:], len(order)]
    for a, b in zip(starts, ends):
        if b - a < 2:
            continue
        mem = r_s[a:b]
        out += [(int(mem[0]), int(m)) for m in mem[1:] if tile[m] != tile[mem[0]]]
    return out


def merge_candidates(results, cell_group=None, stats=None):
    """Concatenate tile candidates in tile order; duplicates across tiles are an error (decision I5), except at the
    fd / fdd cell faces of a per-tile box: `cell_group` maps tile id -> its f tile for plans whose f tiles
    are cut into several cells. The cells' padded bank regions overlap by the covering pad at every stage (that keeps
    every source's rule chain inside its own cell), so a template near a cell face is evaluated by each cell whose
    padded region holds it; the merge keeps the union: per template the row with the highest statistic (ties: the
    lowest tile id), flagged CELL_DUP, and drops the other copies. `stats` (a dict, optional) receives
    "cell_face_duplicates" = the number of dropped copies."""
    results = sorted(results, key=lambda r: r["tile"])
    out = {}
    for name in CAND_FIELDS:
        parts = [r["candidates"][name] for r in results]
        if name == "chain":
            K = max((p.shape[1] for p in parts), default=0)
            out[name] = np.concatenate(parts) if parts else np.zeros((0, K), np.float32)
        else:
            out[name] = np.concatenate(parts) if parts else np.zeros(0)
    n_cell = 0
    dups = duplicate_candidates(out)
    if dups and cell_group:
        tile = np.asarray(out["tile"])
        rows = _final_rows(out)
        gid = template_groups(out, rows)
        drop, bad = [], []
        bygroup = {}
        for k, r in zip(gid.tolist(), rows.tolist()):
            bygroup.setdefault(k, []).append(r)
        for mem in bygroup.values():
            if len(mem) < 2 or len({int(tile[m]) for m in mem}) < 2:
                continue
            ft = {cell_group.get(int(tile[m])) for m in mem}
            if None in ft or len(ft) != 1:
                bad.append((mem[0], mem[1]))
                continue
            stat = np.asarray(out["stat"])[mem]
            best = mem[int(np.lexsort((tile[mem], -stat))[0])]
            drop += [m for m in mem if m != best]
            out["flags"][best] = np.asarray(out["flags"][best]).astype(out["flags"].dtype) | CELL_DUP
        if not bad:
            keep = np.ones(len(tile), bool)
            keep[drop] = False
            out = {k: v[keep] for k, v in out.items()}
            n_cell = len(drop)
            dups = []
        else:
            dups = bad
    if dups:
        a, b = dups[0]
        raise RuntimeError(f"merge: {len(dups)} candidate(s) reported by two tiles (first: tiles {int(out['tile'][a])} "
                           f"and {int(out['tile'][b])} at f = {out['f'][a]!r}); final-stage clipping failed (I5)")
    if stats is not None:
        stats["cell_face_duplicates"] = n_cell
    return out


def cell_groups(plan, cplan, tile_ids):
    """{tile: f-tile key} for a per-tile box whose f tiles are cut into several fd / fdd cells
    (the cells of one f tile share its f range exactly); None for every other plan. Rectangle boxes clip their final
    stage with all tile faces, so a duplicate there stays an I5 error."""
    if plan["box"].get("rect_at_fmax") != "per_tile" or len(tile_ids) < 2:
        return None
    keys = {}
    for t in tile_ids:
        g = cplan.tile(t)
        keys[int(t)] = (float(g["f"][0]), float(g["f"][1]))
    if len(set(keys.values())) == len(keys):
        return None
    return keys


def conformance_summary(results, plan, cert=None):
    """Run-level conformance from tile conformance (sums of counts; per-tile bounds checked in C, box bounds here)."""
    K = len(plan["stages"])
    confs = [r["conformance"] for r in results]
    cert_K = [float(x) for x in cert["q14"]["bank"]] if cert else None
    per = []
    box_ok = True
    for k in range(K):
        ev = sum(c["evaluated"][k] for c in confs)
        Kb = cert_K[k] if cert_K else None
        if Kb is not None and ev > Kb:
            box_ok = False
        mb = plan["stages"][k]["bank"].get("m_max") if k > 0 else None
        per.append({"k": k, "evaluated": int(ev), "K_bound": int(Kb) if Kb is not None else None,
                    "max_children": int(max((c["max_children"][k] for c in confs), default=0)),
                    "m_bound": int(mb) if mb is not None else None,
                    "survivors": int(sum(c["survivors"][k] for c in confs)),
                    "E0_survivors_bound": None, "survivor_ratio": None,
                    "cap_overflows": int(sum(c["cap_overflows"][k] for c in confs)),
                    "clusters_declared": int(sum(c["clusters_declared"][k] for c in confs)),
                    "x_used": float(plan["stages"][k]["select"]["x"])})
    thresholds_ok = all(c["thresholds_ok"] for c in confs) and all(
        _x_conforms(plan["stages"][k]["select"], c["x_used"][k], (c.get("dof_used") or [0] * K)[k])
        for c in confs for k in range(K))
    return {"plan_hash_ok": bool(confs) and all(c["plan_hash_ok"] for c in confs),
            "data_hash_ok": bool(confs) and all(c["data_hash_ok"] for c in confs),
            "counts_ok": bool(confs) and all(c["counts_ok"] for c in confs) and box_ok and cert is not None,
            "thresholds_ok": bool(confs) and bool(thresholds_ok),
            "per_stage": per}


def _x_conforms(sel, x_used, dof_used):
    """The tile used the plan's threshold, or (with adapt_dof) the fp32 round-up of Q^-1_{chi2, dof_used}(q_t) with
    0 < dof_used < the plan's dof."""
    x_plan = np.float32(sel["x"])
    if not sel.get("adapt_dof") or not dof_used:
        return abs(x_used - x_plan) == 0
    if not (0 < int(dof_used) < int(sel["dof"])):
        return False
    from scipy import stats
    xa = float(stats.chi2.isf(float(sel["q_t"]), int(dof_used)))
    xf = np.float32(xa)
    if float(xf) < xa:
        xf = np.nextafter(xf, np.float32(np.inf))
    xf = min(xf, x_plan)
    return abs(np.float32(x_used) - xf) <= np.spacing(xf) * 4   # C isf vs scipy: ~1e-12 relative


def cost_summary(results, plan, table=None, wall_s=0.0, peak_rss=0, cert=None):
    """Cost section of the run report: units per stage (k = -1: the pass), b incl / excl via prices.cost, tiling
    overhead of the pass against the paper convention (2 B T_read samples)."""
    K = len(plan["stages"])
    prep = _sum_counted([r["counters"]["prep"] for r in results])
    stages = [_sum_counted([r["counters"]["stages"][k] for r in results]) for k in range(K)]
    rows = []
    priced_total = {"incl": 0.0, "excl": 0.0, "pass": 0.0, "missing": []}
    for k, c in [(-1, prep)] + list(enumerate(stages)):
        row = {"k": k, "units": {u: int(v) for u, v in c["units"].items()},
               "fft_calls": {str(cls): int(v) for cls, v in c["fft_calls"].items()},
               "ns": float(sum(c["ns"].values()))}
        if table is not None:
            pc = prices.cost(c, table)
            row["b"] = pc["incl"]
            for key in ("incl", "excl", "pass"):
                priced_total[key] += pc[key]
            priced_total["missing"] += [m for m in pc["missing"] if m not in priced_total["missing"]]
        rows.append(row)
    B = plan["box"]["f"][1] - plan["box"]["f"][0]
    conv = 2.0 * B * plan["data"]["T_read"]
    n_pass = prep["units"].get("pass_sample", 0)
    p = table["units"].get("pass_sample", {}).get("b") if table is not None else None
    cpu_s = float(sum(r["counters"]["cpu_ns"] for r in results) / 1e9)
    out = {"core_s": cpu_s, "price_set": table["name"] if table is not None else "none",
           "b_incl": priced_total["incl"], "b_excl": priced_total["excl"], "pass_b": priced_total["pass"],
           "tiling_overhead_b": max(0.0, (n_pass - conv) * p) if p is not None else 0.0,
           "tiling_overhead": n_pass / conv if conv > 0 else None,
           "predicted_b_incl": float(cert["cost"]["E0_b_incl"]) if cert else None,
           "b_measured_cg": None,
           "unpriced_units": priced_total["missing"],
           "per_stage": rows,
           "wall_s": float(wall_s),
           "cpu_s": cpu_s,
           "pass_reused": any(bool(r.get("pass_reused")) for r in results),
           "peak_rss_bytes": int(peak_rss),
           "peak_tile_bytes": int(max((r["counters"]["peak_bytes"] for r in results), default=0))}
    return out


def normalise_inject(inject, tref, base_content=None):
    """(normalised injections at the plan reference time tref, W2 content hash) of a list of injection dicts.
    Signal-model extension keys (fddd, dphi) enter the normalised dicts and the hash only when used, so cubic injections
    keep their hash (checkpoints, default run directory names) unchanged."""
    import hashlib, math
    norm_inject = []
    for x in inject:
        f0 = float(x.get("f", x.get("f0", x.get("Freq", 0.0))))
        fd = float(x.get("fd", x.get("f1dot", 0.0)))
        fdd = float(x.get("fdd", x.get("f2dot", 0.0)))
        phi0 = float(x["phi0"])
        fddd = float(x.get("fddd", x.get("f3dot", 0.0)))
        itref = x.get("ref_time_gps", x.get("refTime", tref))
        dt_ref = tref - float(itref)
        if dt_ref != 0.0:
            cyc = f0 * dt_ref + 0.5 * fd * dt_ref * dt_ref + (fdd * dt_ref ** 3) / 6.0
            if fddd != 0.0:
                cyc += fddd * dt_ref ** 4 / 24.0
            phi0 = math.fmod(phi0 + 2.0 * math.pi * (cyc - math.floor(cyc)), 2.0 * math.pi)
            f0 = f0 + fd * dt_ref + 0.5 * fdd * dt_ref * dt_ref + fddd * dt_ref ** 3 / 6.0
            fd = fd + fdd * dt_ref + 0.5 * fddd * dt_ref * dt_ref
            fdd = fdd + fddd * dt_ref
        ni = {"f": f0, "fd": fd, "fdd": fdd, "h0": float(x["h0"]),
              "cosi": float(x["cosi"]), "psi": float(x["psi"]), "phi0": phi0}
        if fddd != 0.0:   # signal-model extension keys only when used: cubic injections keep their hash
            ni["fddd"] = fddd
        if x.get("dphi") is not None and len(x["dphi"]) > 0:
            tab = np.ascontiguousarray(x["dphi"], dtype=np.float64)
            if not float(x["dphi_dt"]) > 0.0:
                raise ValueError("run: inject dphi_dt must be > 0")
            ni["dphi"] = tab
            ni["dphi_t0"] = float(x["dphi_t0_gps"]) - tref
            ni["dphi_dt"] = float(x["dphi_dt"])
        norm_inject.append(ni)
    h = hashlib.sha256(b"vernier-w2-inject/1\n")
    if base_content:
        h.update(base_content.encode())
    hj = []
    for ni in norm_inject:
        if "dphi" in ni:
            ni = dict(ni, dphi=hashlib.sha256(ni["dphi"].tobytes()).hexdigest())
        hj.append(ni)
    h.update(json.dumps(hj, sort_keys=True, separators=(",", ":")).encode())
    content = h.hexdigest()
    return norm_inject, content


# ---- the run -----------------------------------------------------------------------------------------------------
def run(plan, data=None, certificate=None, nthreads=None, processes=None, out_dir=None, uncertified=False,
        tiles=None, arena_bytes=0, price_table=None, lib=None, mock=False, _crash_tile=-1, session_state=None,
        prep_cache_dir=None, inject=None, backend=0, persist=True):
    """Execute a plan and write out_dir/{candidates.npz, run.report.json, tiles/}.

    plan, certificate, price_table: dicts or paths. data: a vernier-data/1 description (path or dict, docs/
    DATA_FORMAT.md) or a resolved lowlevel.Data description dict (or None with mock).
    A certified run needs the certificate; uncertified=True runs without one ("measured only").
    nthreads: OpenMP threads per tile (default 1); processes: worker processes over tiles (default 1 = in-process).
    tiles: subset of tile ids (default all). mock: use the executor's synthetic primitives (tests only).
    prep_cache_dir: W2 band-series cache directory shared across runs/injections of the same noise realisation.
    inject: optional list of source-frame SSB CW injections ({f/Freq, fd/f1dot, fdd/f2dot, h0, cosi, psi, phi0}).
        Test/injection-only signal-model extensions (opt-in, the search model stays cubic): fddd/f3dot [Hz/s^3]
        and a tabulated extra GW phase dphi [rad] on GPS times dphi_t0_gps + i dphi_dt (SSB time; linear
        interpolation, clamped). Without them the injection, its hash and the run are unchanged.
    """
    t_start = time.monotonic()
    plan = _load_json(plan)
    if uncertified or certificate is None:
        # An atlas row's raw design template is not its certified plan (a certified run is refused by the plan
        # hash anyway); measured-only runs of a template are refused too, unless VERNIER_ALLOW_ATLAS_TEMPLATE=1
        from .planner_atlas import refuse_atlas_template
        refuse_atlas_template(plan, "run")
    plan = planmod.validate(plan)
    cert = _load_json(certificate)
    table = prices.check_table(_load_json(price_table)) if price_table is not None else None
    if cert is None and not uncertified:
        raise ValueError("run: a certificate is required (or uncertified=True for a 'measured only' run)")
    if cert is not None:
        # the plan hash is checked by the C executor (VN_EHASH), everything else here
        errs = [e for e in certmod.check_against_plan(cert, plan) if not e.startswith("plan_sha256")]
        if errs and not uncertified:
            raise ValueError("run: certificate does not match the plan:\n  " + "\n  ".join(errs))
    if data is None and not mock:
        raise ValueError("run: a data set description is required")
    if data is not None and (not isinstance(data, dict) or data.get("schema") == "vernier-data/1"):
        # A vernier-data/1 description (path or dict) is resolved for the plan's sky by ephem's loader
        from .ephem import load_data_description
        sky = plan["box"]["sky"]
        data = load_data_description(data, (sky["ra"], sky["dec"]))
    nthreads = int(nthreads or 1)
    processes = int(processes or 1)
    pbytes = planmod.canonical_bytes(plan)
    psha = planmod.sha256(plan)
    base_content = data_content_sha256(data) if (data is not None and (persist or inject or prep_cache_dir is not None)) else None
    content = base_content
    norm_inject = None
    if inject:
        norm_inject, content = normalise_inject(inject, float(plan["box"]["ref_time_gps"]), base_content)
    if prep_cache_dir is not None:
        Path(prep_cache_dir).mkdir(parents=True, exist_ok=True)
    if persist:
        out_dir = Path(out_dir or (f"vernier_run_{psha[:12]}_{content[:12]}" if content else f"vernier_run_{psha[:12]}"))
        ckpt = out_dir / "tiles"
        ckpt.mkdir(parents=True, exist_ok=True)
    else:
        out_dir = Path(out_dir) if out_dir is not None else Path("")
        ckpt = None
    ll = lowlevel.load(lib)
    if cert is not None and not uncertified:
        if (cert.get("meta") or {}).get("exec_global_surv_dedup") and not ll.exec_global_surv_dedup():
            raise ValueError(
                "run: certificate requires global survivor de-duplication, "
                "which this executor library does not provide"
            )
    cplan = lowlevel.Plan(ll, pbytes)
    if cplan.sha256 != psha:
        raise RuntimeError("plan hash differs between C and Python (canonical bytes)")
    n_tiles = cplan.n_tiles()
    tile_ids = list(range(n_tiles)) if tiles is None else sorted({int(t) for t in tiles})
    if any(t < 0 or t >= n_tiles for t in tile_ids):
        raise ValueError(f"run: tile ids must be in [0, {n_tiles})")
    flags = EXEC_UNCERTIFIED if (uncertified or cert is None) else 0
    if not persist:
        flags |= EXEC_NO_CHECKPOINT
    job = {"lib": str(ll.path), "mock": bool(mock), "crash_tile": int(_crash_tile), "plan_bytes": pbytes,
           "data": data, "nthreads": nthreads, "arena_bytes": int(arena_bytes or 0),
           "flags": flags,
           "cert_plan": cert["plan_sha256"] if cert else None,
           "cert_data": cert["data_layout_sha256"] if cert else None,
           # int64 for C (bounds above 2^62 cannot be reached by any run; q14 instance bounds reach 1e25)
           "cert_K": [min(int(float(x)), 1 << 62) for x in cert["q14"]["bank"]] if cert else None,
           "ckpt": str(ckpt) if ckpt is not None else None, "content": content, "base_content": base_content,
           "prep_cache_dir": str(prep_cache_dir) if prep_cache_dir is not None else None,
           "inject": norm_inject, "backend": backend}
    eff_proc = min(processes, max(1, len(tile_ids)))
    if eff_proc == 1:
        prev = ll.mock(True, _crash_tile) if mock else None
        try:
            _worker_init(job, cplan=cplan)
            use_pool = (len(tile_ids) > 1 and nthreads > 1 and not (mock and _crash_tile >= 0)
                        and hasattr(ll.lib, "vn_x_execute_tiles")
                        and str(backend).lower() not in ("3", "gpu", "cuda"))  # GPU tiles run via whole-tile executor below
            use_gpu_batch = (
                not mock
                and not job.get("prep_cache_dir")
                and not job.get("inject")
                and (backend in (3, "gpu", "cuda") if not isinstance(backend, str)
                     else backend.lower() in ("gpu", "cuda"))
                and len(tile_ids) > 1
                and ll.lib.vn_gpu_exec_get_mode() == 2
                and ll.lib.vn_gpu_plan_eligible(_W["plan"].ptr)
            )
            if use_pool:
                results = lowlevel.execute_tiles(
                    ll, _W["plan"], _W["data"], tile_ids, nthreads=job["nthreads"],
                    arena_bytes=job["arena_bytes"], flags=job["flags"],
                    cert_plan_sha256=job["cert_plan"], cert_data_sha256=job["cert_data"],
                    cert_K=job["cert_K"], checkpoint_dir=job["ckpt"],
                    data_content_sha256=job["content"],
                    prep_cache_dir=job.get("prep_cache_dir"),
                    base_content_sha256=job.get("base_content"),
                    inject=job.get("inject"), backend=job.get("backend", 0))
                rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
                for out in results:
                    out["maxrss"] = rss
            elif use_gpu_batch:
                results, _gstats = lowlevel.execute_tiles_gpu(
                    ll, _W["plan"], _W["data"], tile_ids, nthreads=job["nthreads"],
                    arena_bytes=job["arena_bytes"], flags=job["flags"],
                    cert_plan_sha256=job["cert_plan"], cert_data_sha256=job["cert_data"],
                    cert_K=job["cert_K"], checkpoint_dir=job["ckpt"],
                    data_content_sha256=job["content"],
                )
                rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
                for r in results:
                    r["maxrss"] = rss
            else:
                results = [_run_tile(t) for t in tile_ids]
        finally:
            if mock:
                ll.mock(prev, -1)
            _W.clear()
    else:
        ctx = get_context("spawn")
        with ProcessPoolExecutor(max_workers=eff_proc, mp_context=ctx, initializer=_worker_init,
                                 initargs=(job,)) as ex:
            results = list(ex.map(_run_tile, tile_ids))
    mstats = {}
    candidates = merge_candidates(results, cell_groups(plan, cplan, tile_ids), mstats)
    n_cell_dups = int(mstats.get("cell_face_duplicates", 0))
    if persist:
        np.savez(out_dir / "candidates.npz", **candidates)
    wall = time.monotonic() - t_start
    peak_rss = max([r["maxrss"] for r in results] + [resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024])
    conf = conformance_summary(results, plan, cert)
    cost = cost_summary(results, plan, table, wall, peak_rss, cert)
    machine = machine_info(session_state)
    cost["threads"] = nthreads
    rs = machine["ref_score"]
    cost["core_s_norm"] = cost["core_s"] * rs if rs else None
    cost["wall_s_norm"] = cost["wall_s"] * rs if rs else None
    dsha = cert["data_layout_sha256"] if cert is not None and conf["data_hash_ok"] else None
    rep = reportmod.build_run_report(
        plan_sha256=psha, cert_sha256=certmod.sha256_file_bytes(cert) if cert else None,
        software={"version": __version__, "abi": ll.build_info()["abi"],
                  "build": {**ll.build_info(), "cffi_mode": ll.mode, "library": str(ll.path)}},
        host=host_info(nthreads, processes), seed=plan["rng"]["seed"], conformance=conf, cost=cost,
        candidates={"path": "candidates.npz", "n": int(len(candidates["f"])),
                    "clusters_declared": conf["per_stage"][-1]["clusters_declared"],
                    "cell_face_duplicates": n_cell_dups},
        tiles={"n": n_tiles, "done": len(results), "resumed": sum(r["resumed"] for r in results)},
        data={"layout_sha256": dsha, "line_mask_sha256": plan["data"].get("line_mask_sha256")},
        uncertifiable=planmod.uncertifiable_reasons(plan), machine=machine, validate_schema=persist)
    if persist:
        with open(out_dir / "run.report.json", "w") as f:
            json.dump(rep, f, indent=1)
    return RunResult(rep, candidates, out_dir, results)
