# SPDX-License-Identifier: GPL-3.0-or-later
"""Command line: vernier {validate,hash,info,plan,certify,lean-emit,run,calibrate,test,accept,bench}."""
import argparse
import json
import os
import sys

# Subcommands whose argument parsing belongs to their module: `vernier plan ...` -> vernier.planner.cli_plan(argv),
# `vernier calibrate ...` -> vernier.prices.cli_calibrate(argv), `vernier test|accept ...` -> vernier.accept,
# `vernier bench ...` -> vernier.bench.cli_bench(argv).
DELEGATED = {"plan": ("planner", "cli_plan"), "calibrate": ("prices", "cli_calibrate"),
             "test": ("accept", "cli_test"), "accept": ("accept", "cli_accept"), "bench": ("bench", "cli_bench")}


def _delegate(cmd, argv):
    import importlib
    mod, fn = DELEGATED[cmd]
    rc = getattr(importlib.import_module(f"{__package__}.{mod}"), fn)(list(argv))
    return 0 if rc is None else int(rc)


def _validate(path):
    from . import cert, plan, prices, report
    from .schema import SchemaError, detect
    with open(path) as f:
        doc = json.load(f)
    name = detect(doc)
    fn = {"vernier-plan/1": plan.validate, "vernier-cert/1": cert.validate,
          "vernier-run-report/1": report.validate, "vernier-calibration/1": report.validate_calibration,
          "vernier-prices/1": prices.check_table}[name]
    try:
        fn(doc)
    except SchemaError as e:
        print(f"{path}: INVALID {name}\n{e}")
        return 1
    extra = f" sha256 {plan.sha256(doc)}" if name == "vernier-plan/1" else ""
    print(f"{path}: valid {name}{extra}")
    return 0


def _run(a):
    from .run import run
    data = None
    if a.data:
        with open(a.data) as f:
            data = json.load(f)
        if data.get("schema") == "vernier-data/1":
            data = a.data  # B7: resolved by vernier.ephem.load_data_description (paths relative to the file)
    tiles = [int(t) for t in a.tiles.split(",")] if a.tiles else None
    with open(a.plan) as f:
        if json.load(f).get("box", {}).get("source") == "binary_circ":  # binary module, measured only
            from .binary.run import run_files
            rep, _ = run_files(a.plan, data, out_dir=a.out, tiles=tiles, nthreads=a.threads)
            print(f"{rep['status']}: {rep['candidates']['n']} candidates (loudest {rep['candidates']['loudest']}), "
                  f"{len(rep['tiles'])} tiles, wall {rep['wall_s']:.2f} s")
            return 0
    res = run(a.plan, data=data, certificate=a.cert, nthreads=a.threads, processes=a.processes, out_dir=a.out,
              uncertified=a.uncertified, tiles=tiles, arena_bytes=a.arena_bytes, price_table=a.prices, mock=a.mock)
    rep = res.report
    c = rep["cost"]
    print(f"{rep['status']}: {rep['candidates']['n']} candidates, {rep['tiles']['done']}/{rep['tiles']['n']} tiles "
          f"({rep['tiles']['resumed']} resumed), wall {c['wall_s']:.2f} s, b incl {c['b_incl']:.4g} "
          f"({c['price_set']}); report {res.out_dir / 'run.report.json'}")
    return 0


def _certify(a):
    from . import cert, plan
    p = plan.load(a.plan)
    layout = None
    if a.layout:
        with open(a.layout) as f:
            layout = json.load(f)
    kw = {}
    if a.prices and os.path.isfile(a.prices):
        with open(a.prices) as f:
            kw["price_table"] = json.load(f)
    elif a.prices:
        kw["price_set"] = a.prices
    c = cert.certify(p, layout, alpha=a.alpha, p_det=a.p_det, **kw)
    out = a.out or (os.path.splitext(os.path.splitext(a.plan)[0])[0] + ".cert.json")
    with open(out, "w") as f:
        json.dump(c, f, indent=1)
    print(f"{out}: size <= {c['size']['total']['hi']} (alpha {c['alpha']}), depth D_P {c['power']['D_P']} at p_det "
          f"{c['p_det']}, E0 cost {float(c['cost']['E0_b_incl']):.4g} b ({c['cost']['price_set']})")
    return 0


def _lean_emit(a):
    from . import cert, lean_emit
    c = cert.validate(lean_emit.load_cert(a.cert, row=a.row))
    ns, text = lean_emit.emit(c, name=a.name)
    if a.out:
        with open(a.out, "w") as f:
            f.write(text)
        print(f"{a.out}: Lean instance Vernier.{ns}.guarantee")
    elif not a.check:
        sys.stdout.write(text)
    if a.check:
        try:
            r = lean_emit.check(c, project_dir=a.project, name=a.name)
        except RuntimeError as e:
            print(f"vernier lean-emit: {e}", file=sys.stderr)
            return 2
        if r["ok"]:
            print(f"Lean check OK: Vernier.{ns}.guarantee ({r['path']}), axioms [{', '.join(r['axioms'])}], "
                  f"{r['seconds']} s")
            return 0
        print(f"Lean check FAILED for {r['path']}:\n{r['log']}", file=sys.stderr)
        return 1
    return 0


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    if argv and argv[0] in DELEGATED:
        return _delegate(argv[0], argv[1:])
    ap = argparse.ArgumentParser(prog="vernier", description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    v = sub.add_parser("validate", help="validate plan / cert / run report / calibration / price table files")
    v.add_argument("files", nargs="+")
    h = sub.add_parser("hash", help="print the SHA-256 of a plan's canonical bytes")
    h.add_argument("plan")
    sub.add_parser("info", help="library build information")
    r = sub.add_parser("run", help="execute a plan over its tiles (checkpointed; rerun to resume)")
    r.add_argument("plan")
    r.add_argument("--cert", help="certificate (vernier-cert/1); required unless --uncertified")
    r.add_argument("--data", help="data set description (vernier-data/1 JSON, docs/DATA_FORMAT.md)")
    r.add_argument("--out", help="output directory (default vernier_run_<plan hash>)")
    r.add_argument("--threads", type=int, default=1, help="OpenMP threads per tile")
    r.add_argument("--processes", type=int, default=1, help="worker processes over tiles")
    r.add_argument("--tiles", help="comma-separated tile ids (default: all)")
    r.add_argument("--arena-bytes", type=int, default=0, help="memory bound per tile (default: the plan's)")
    r.add_argument("--prices", help="price table (vernier-prices/1) for the cost section")
    r.add_argument("--uncertified", action="store_true", help="run without a certificate ('measured only')")
    r.add_argument("--mock", action="store_true", help="synthetic mock primitives (executor tests only)")
    c = sub.add_parser("certify", help="certify a plan (arb): size, detection depth and expected cost (vernier-cert/1)")
    c.add_argument("plan")
    c.add_argument("-o", "--out", help="output certificate (default <plan>.cert.json next to the plan)")
    c.add_argument("--layout", help="data layout JSON (default: the plan's data block)")
    c.add_argument("--prices", default="paper-M2", help="price table name or vernier-prices/1 JSON file")
    c.add_argument("--alpha", type=float, default=0.01, help="false-alarm probability bound (default 0.01)")
    c.add_argument("--p-det", type=float, default=0.9, help="detection probability of the certified depth")
    e = sub.add_parser("lean-emit", help="write the Lean 4 instance of design_guarantee for a certificate or atlas row (docs/lean.md)")
    e.add_argument("cert", nargs="?", help="certificate (vernier-cert/1 JSON), or with --row a design atlas (JSONL; "
                   "default: the packaged atlas)")
    e.add_argument("--row", help="atlas row id: use the certificate stored in that row of the atlas")
    e.add_argument("-o", "--out", help="output .lean file (default: stdout, unless --check)")
    e.add_argument("--check", action="store_true", help="compile it with lake against the Lean project and check axioms")
    e.add_argument("--project", help="Lean project directory (default: $VERNIER_LEAN_PROJECT or lean/ of the source tree)")
    e.add_argument("--name", help="namespace suffix (default I<first 8 hex digits of the plan hash>)")
    for name in DELEGATED:
        sub.add_parser(name, help=f"options: vernier {name} -h")
    a = ap.parse_args(argv)
    if a.cmd == "validate":
        return max(_validate(p) for p in a.files)
    if a.cmd == "hash":
        from . import plan
        print(plan.sha256(plan.load(a.plan)))
        return 0
    if a.cmd == "info":
        from .api import build_info, library_path
        print(json.dumps({"library": str(library_path()), **build_info()}, indent=1))
        return 0
    if a.cmd == "run":
        return _run(a)
    if a.cmd in ("certify", "lean-emit"):
        from .schema import SchemaError
        try:
            return _certify(a) if a.cmd == "certify" else _lean_emit(a)
        except (OSError, ValueError, NotImplementedError, SchemaError) as e:
            print(f"vernier {a.cmd}: {type(e).__name__}: {e}", file=sys.stderr)
            return 1
    raise AssertionError(a.cmd)


if __name__ == "__main__":
    sys.exit(main())
