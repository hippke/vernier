#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""FFTW wisdom generator: per-machine FFTW_PATIENT wisdom for Vernier (see src/core/vn_fftw_wisdom.h).

  fftwisdom.py path                         print the default wisdom file of this machine (fingerprint)
  fftwisdom.py collect LIB OUT.keys PLAN[:gap|synth] ... [--timeout S] [--cpus a,b,...]
                                            run tile 0 of each plan slice (uncertified, 1 thread) with
                                            VERNIER_FFTW_RECORD and VERNIER_FFTW_MODE=estimate (no wisdom), keep the
                                            distinct FFT problems "n sign inplace uflags"
  fftwisdom.py plan KEYS... --out FILE [--cpus 6,7,...] [--level patient|exhaustive|measure] [--merge OLD.wisdom]
                                            plan every problem with FFTW_PATIENT, one pinned worker per cpu (keys
                                            split largest first), merge the partial wisdom into FILE, write
                                            FILE.json with the planning time per problem
  fftwisdom.py check FILE KEYS...           count the problems FILE covers

Typical use on a new machine (one-off, ~1-15 min per problem set; keep the machine otherwise as in production):
  python3 scripts/fftwisdom.py collect build/libvernier.so /tmp/v.keys slices/*.json
  python3 scripts/fftwisdom.py plan /tmp/v.keys --out "$(python3 scripts/fftwisdom.py path)" --cpus 0,2
The FFTW library must be the one libvernier links: set VERNIER_LIB=path/to/libvernier.so (loaded first, so that
libfftw3f.so.3 resolves to its FFTW; `collect` sets it from LIB); otherwise the loader's default libfftw3f.so.3 is used.
LD_PRELOAD of another FFTW build is honoured and changes the fingerprint, so its wisdom goes to its own file.
Wisdom is only valid for the FFTW build that made it (FFTW refuses to import another build's wisdom; Vernier then runs
without wisdom, i.e. today's adaptive policy).
"""
import ctypes
import json
import os
import re
import subprocess
import sys
import tempfile
import time

FFTW_FORWARD, FFTW_BACKWARD = -1, 1
FFTW_MEASURE, FFTW_DESTROY_INPUT, FFTW_UNALIGNED = 0, 1 << 0, 1 << 1
FFTW_PRESERVE_INPUT, FFTW_PATIENT, FFTW_ESTIMATE, FFTW_EXHAUSTIVE = 1 << 4, 1 << 5, 1 << 6, 1 << 3
FFTW_WISDOM_ONLY = 1 << 21
LEVEL = {"measure": FFTW_MEASURE, "patient": FFTW_PATIENT, "exhaustive": FFTW_EXHAUSTIVE}


def fftw():
    vl = os.environ.get("VERNIER_LIB")
    if vl:
        ctypes.CDLL(os.path.abspath(vl), mode=ctypes.RTLD_GLOBAL)
    lib = ctypes.CDLL("libfftw3f.so.3")
    lib.fftwf_malloc.restype = ctypes.c_void_p
    lib.fftwf_malloc.argtypes = [ctypes.c_size_t]
    lib.fftwf_free.argtypes = [ctypes.c_void_p]
    lib.fftwf_plan_dft_1d.restype = ctypes.c_void_p
    lib.fftwf_plan_dft_1d.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_uint]
    lib.fftwf_destroy_plan.argtypes = [ctypes.c_void_p]
    lib.fftwf_import_wisdom_from_filename.argtypes = [ctypes.c_char_p]
    lib.fftwf_export_wisdom_to_filename.argtypes = [ctypes.c_char_p]
    return lib


def fftw_version(lib=None):
    lib = lib or fftw()
    # fftwf_version is a char array (not a pointer): take its address
    return ctypes.cast(ctypes.addressof(ctypes.c_char.in_dll(lib, "fftwf_version")), ctypes.c_char_p).value.decode()


def _fp(s):
    return "-".join(re.findall(r"[A-Za-z0-9.]+", s))


def cpu_model():
    try:
        for ln in open("/proc/cpuinfo"):
            if ln.startswith("model name"):
                return ln.split(":", 1)[1].strip()
    except OSError:
        pass
    return ""


def default_path():
    d = os.environ.get("VERNIER_FFTW_WISDOM_DIR")
    if not d:
        base = os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache")
        d = os.path.join(base, "vernier", "fftw")
    return os.path.join(d, f"{_fp(cpu_model() or 'unknown-cpu')}__{_fp(fftw_version())}.wisdom")


def read_keys(paths):
    keys = set()
    for p in paths:
        for ln in open(p):
            f = ln.split()
            if len(f) >= 4:
                keys.add((int(f[0]), int(f[1]), int(f[2]), int(f[3])))
    return sorted(keys, key=lambda k: (-k[0], k))


def plan_one(lib, key, flags):
    n, sign, inplace, uflags = key
    a = lib.fftwf_malloc(8 * n)
    b = a if inplace else lib.fftwf_malloc(8 * n)
    t0 = time.monotonic()
    p = lib.fftwf_plan_dft_1d(n, a, b, sign, uflags | flags)
    dt = time.monotonic() - t0
    if p:
        lib.fftwf_destroy_plan(p)
    lib.fftwf_free(a)
    if not inplace:
        lib.fftwf_free(b)
    return dt, bool(p)


def cmd_worker(args):
    # worker: keys file, level, out wisdom, json out
    kf, level, out, jout = args
    lib = fftw()
    rec = []
    for ln in open(kf):
        key = tuple(int(x) for x in ln.split())
        dt, ok = plan_one(lib, key, LEVEL[level])
        rec.append({"key": key, "plan_s": dt, "ok": ok, "cpu": os.sched_getaffinity(0).__repr__()})
        print(json.dumps(rec[-1]), flush=True)
    lib.fftwf_export_wisdom_to_filename(out.encode())
    json.dump(rec, open(jout, "w"))


def cmd_plan(argv):
    out, cpus, level, merge, keyf = None, None, "patient", None, []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--out":
            out = argv[i + 1]; i += 2
        elif a == "--cpus":
            cpus = [int(x) for x in argv[i + 1].split(",")]; i += 2
        elif a == "--level":
            level = argv[i + 1]; i += 2
        elif a == "--merge":
            merge = argv[i + 1]; i += 2
        else:
            keyf.append(a); i += 1
    keys = read_keys(keyf)
    cpus = cpus or sorted(os.sched_getaffinity(0))[:1]
    # greedy split by n log n
    import math
    loads = [0.0] * len(cpus)
    parts = [[] for _ in cpus]
    for k in keys:
        j = loads.index(min(loads))
        parts[j].append(k)
        loads[j] += k[0] * math.log2(max(k[0], 2))
    td = tempfile.mkdtemp(prefix="fftwisdom_")
    procs = []
    t0 = time.monotonic()
    for c, part in zip(cpus, parts):
        if not part:
            continue
        kf = os.path.join(td, f"k{c}.txt")
        with open(kf, "w") as fh:
            for k in part:
                fh.write(" ".join(map(str, k)) + "\n")
        cmd = ["taskset", "-c", str(c), sys.executable, "-I", os.path.abspath(__file__), "_worker", kf, level,
               os.path.join(td, f"w{c}.wisdom"), os.path.join(td, f"r{c}.json")]
        procs.append((c, subprocess.Popen(cmd, stdout=subprocess.DEVNULL)))
    for c, p in procs:
        if p.wait() != 0:
            sys.exit(f"worker on cpu {c} failed")
    wall = time.monotonic() - t0
    lib = fftw()
    if merge and os.path.exists(merge):
        lib.fftwf_import_wisdom_from_filename(merge.encode())
    rec = []
    for c, _ in procs:
        if not lib.fftwf_import_wisdom_from_filename(os.path.join(td, f"w{c}.wisdom").encode()):
            sys.exit(f"cannot import partial wisdom of cpu {c}")
        rec += json.load(open(os.path.join(td, f"r{c}.json")))
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    if not lib.fftwf_export_wisdom_to_filename(out.encode()):
        sys.exit("export failed")
    meta = {"out": out, "level": level, "fftw": fftw_version(lib), "cpu_model": cpu_model(), "cpus": cpus,
            "n_problems": len(keys), "wall_s": wall, "cpu_s": sum(r["plan_s"] for r in rec),
            "problems": rec, "date": time.strftime("%Y-%m-%d %H:%M:%S")}
    json.dump(meta, open(out + ".json", "w"), indent=1)
    print(f"{out}: {len(keys)} problems, planning {meta['cpu_s']:.1f} core-s, wall {wall:.1f} s on cpus {cpus}")


def cmd_check(argv):
    wf, keys = argv[0], read_keys(argv[1:])
    lib = fftw()
    if not lib.fftwf_import_wisdom_from_filename(wf.encode()):
        sys.exit("import failed")
    hit = 0
    for k in keys:
        _, ok = plan_one(lib, k, FFTW_PATIENT | FFTW_WISDOM_ONLY)
        hit += ok
        if not ok:
            print("missing", *k)
    print(f"{hit}/{len(keys)} problems covered")


def cmd_collect(argv):
    # options: --timeout S per run (the problems planned before the kill are kept: every plan request is
    # appended to the record at once), --cpus a,b,c (runs in parallel, one pinned process per cpu)
    timeout, cpus, rest, i = None, None, [], 0
    while i < len(argv):
        if argv[i] == "--timeout":
            timeout = float(argv[i + 1]); i += 2
        elif argv[i] == "--cpus":
            cpus = [int(x) for x in argv[i + 1].split(",")]; i += 2
        else:
            rest.append(argv[i]); i += 1
    lib, out, specs = rest[0], rest[1], rest[2:]
    worker = r'''
import json, sys, tempfile
from vernier import Data, lowlevel, plan as planmod, prices, run as vrun
ll = lowlevel.load(sys.argv[1]); plan = json.load(open(sys.argv[2])); kind = sys.argv[3]
cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan)); ti = cp.tile(0)
w0, w1 = plan["data"]["window_gps"]
data = Data.synthetic(
    (float(ti["read_lo_hz"]), float(ti["read_hi_hz"])),
    duration_days=max((w1 - w0) / 86400.0, float(plan["data"]["T_sft"]) / 86400.0),
    detectors=tuple(plan["data"]["detectors"]),
    T_sft=float(plan["data"]["T_sft"]),
    start_gps=float(w0),
    duty=0.7 if kind == "gap" else 1.0,
    seed=42,
    pad_hz=0.02,
)._to_lowlevel_desc((float(plan["box"]["sky"]["ra"]), float(plan["box"]["sky"]["dec"])))
with tempfile.TemporaryDirectory() as td:
    vrun.run(plan, data, uncertified=True, nthreads=1, processes=1, out_dir=td, tiles=[0],
             price_table=prices.load_builtin("paper-M2"), lib=str(ll.path))
'''
    raw = out + ".raw"
    runs = []
    for s in specs:
        p, _, kind = s.partition(":")
        for kd in ([kind] if kind else ["gap", "synth"]):
            runs.append((p, kd))
    cpus = cpus or [None]
    raws, pending, active = [], list(runs), []

    def start(p, kd, cpu):
        rr = f"{raw}.{len(raws)}"
        raws.append(rr)
        env = dict(os.environ, VERNIER_FFTW_RECORD=rr, VERNIER_FFTW_MODE="estimate", VERNIER_FFTW_WISDOM="none",
                   OMP_NUM_THREADS="1",
                   PYTHONPATH=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(lib))), "python"))
        cmd = [sys.executable, "-c", worker, lib, p, kd]
        if cpu is not None:
            cmd = ["taskset", "-c", str(cpu)] + cmd
        return (p, kd, cpu, time.monotonic(), subprocess.Popen(cmd, env=env, stdout=subprocess.DEVNULL,
                                                                stderr=subprocess.PIPE, text=True))

    free = list(cpus)
    while pending or active:
        while pending and free:
            p, kd = pending.pop(0)
            active.append(start(p, kd, free.pop(0)))
        time.sleep(0.2)
        for a in list(active):
            p, kd, cpu, t0, pr = a
            rc = pr.poll()
            if rc is None and timeout and time.monotonic() - t0 > timeout:
                pr.kill(); pr.wait(); rc = "timeout"
            if rc is None:
                continue
            err = pr.stderr.read() if rc not in (0, "timeout") else ""
            print(f"{p} [{kd}]: rc {rc} {time.monotonic() - t0:.0f} s" + (" " + err[-400:] if err else ""), flush=True)
            active.remove(a)
            free.append(cpu)
    with open(raw, "a") as fh:
        for rr in raws:
            if os.path.exists(rr):
                fh.write(open(rr).read())
                os.unlink(rr)
    keys = read_keys([raw])
    with open(out, "w") as fh:
        for k in keys:
            fh.write(" ".join(map(str, k)) + "\n")
    print(f"{out}: {len(keys)} distinct problems")


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    c, a = sys.argv[1], sys.argv[2:]
    if c == "path":
        print(default_path())
    elif c == "collect":
        cmd_collect(a)
    elif c == "plan":
        cmd_plan(a)
    elif c == "check":
        cmd_check(a)
    elif c == "_worker":
        cmd_worker(a)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
