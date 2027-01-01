# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit catalogue, price tables (vernier-prices/1), re-pricing, and host calibration.

Paper tables (frozen, from the rounds' files: paper-V2, paper-M2, paper-N5, paper-hi) and local tables
(`vernier calibrate`) share one format. Cost rules (`check_table`, `cost`, `load_table`) are stable across versions.
"""
import collections
import copy
import datetime
import hashlib
import json
import math
import os
import platform
import re
import shutil
import socket
import subprocess
import tempfile
from pathlib import Path

from .schema import SchemaError, load_units, schema_errors

PASS_BREAKDOWN = ("series_in", "resample_out", "dechirp_sample")
FFT_RADICES = (1, 3, 5, 9)
FFT_MAXLOG2 = 40
BUILTIN_TABLES = ("paper-V2", "paper-M2", "paper-N5", "paper-hi")
FAMILY_TABLES = ("paper-R2", "paper-M2-n4", "paper-R5")
_PRICES_DIR = Path(__file__).resolve().parent / "data" / "prices"

# Reference CPU baseline for wall-clock normalisation
REFERENCE_CPU = "AMD EPYC 7B12"
REFERENCE_BASELINE = {
    "cpu_model": REFERENCE_CPU,
    "fftw_c2c_2p20_ns_per_nlog2n": 1.00,   # ~21.0 ms for 1-thread FFTW3f 2^20 c2c on reference EPYC
    "avx2_sliding_sum_ns_per_term": 0.25,  # ~0.24-0.27 ns/term AVX2 sliding sum on reference EPYC
    "membw_copy_gb_s": 16.0,               # 1-thread 32 MiB DRAM streaming copy on EPYC 7B12
    "b_per_ns_ref": 6.0,                   # nominal b-ops / ns on EPYC 7B12 (for b-vs-time consistency check)
    "default_scale8": 4.0,                 # 8-vCPU / 4-core EPYC 7B12 nominal 8-thread wall speedup
}
B_TIME_DISAGREEMENT_THRESHOLD = 2.0


def units():
    return load_units()["units"]


def unit_names():
    return [u["name"] for u in units()]


def categories():
    return {u["name"]: u["category"] for u in units()}


def fft_class_size(cls):
    return FFT_RADICES[cls // FFT_MAXLOG2] << (cls % FFT_MAXLOG2)


def fft_class_index(n):
    """Return the FFT class index for n = r * 2^m with r in {1, 3, 5, 9}, 0 <= m < 40."""
    n = int(n)
    if n <= 0:
        raise ValueError(f"FFT size must be positive, got {n}")
    m = 0
    r = n
    while (r & 1) == 0:
        r >>= 1
        m += 1
    if r not in FFT_RADICES or m >= FFT_MAXLOG2:
        raise ValueError(f"FFT size {n} (= {r} * 2^{m}) is not in r*2^m for r in {FFT_RADICES}, m < {FFT_MAXLOG2}")
    return FFT_RADICES.index(r) * FFT_MAXLOG2 + m


def nearest_fft_size(target, max_m=36):
    """Return the valid FFT size n = r * 2^m (r in {1, 3, 5, 9}) nearest to target in log space."""
    target = max(1.0, float(target))
    best_n, best_d = 1, float("inf")
    lt = math.log(target)
    for r in FFT_RADICES:
        m_est = max(0, min(max_m, int(round(math.log2(max(1.0, target / r))))))
        for m in range(max(0, m_est - 2), min(max_m, m_est + 2) + 1):
            n = r << m
            d = abs(math.log(n) - lt)
            if d < best_d:
                best_d, best_n = d, n
    return best_n


def _validate_kernels(kernels):
    """Validate optional shape-resolved `kernels` array."""
    err = []
    if not isinstance(kernels, list):
        return ["kernels: expected an array"]
    for idx, entry in enumerate(kernels):
        if not isinstance(entry, dict):
            err.append(f"kernels/{idx}: expected object")
            continue
        for req in ("kernel", "variant", "shape", "unit", "ns"):
            if req not in entry:
                err.append(f"kernels/{idx}: missing required field '{req}'")
        if "shape" in entry and not isinstance(entry["shape"], dict):
            err.append(f"kernels/{idx}/shape: expected object")
        if "ns" in entry:
            try:
                v = float(entry["ns"])
                if not math.isfinite(v) or v < 0.0:
                    err.append(f"kernels/{idx}/ns: must be finite and >= 0")
            except (TypeError, ValueError):
                err.append(f"kernels/{idx}/ns: expected number")
        dev = entry.get("device", "cpu")
        if dev not in ("cpu", "cuda"):
            err.append(f"kernels/{idx}/device: must be 'cpu' or 'cuda', got {dev!r}")
        thr = entry.get("threads", 1)
        if not isinstance(thr, int) or isinstance(thr, bool) or thr < 1:
            err.append(f"kernels/{idx}/threads: expected integer >= 1")
    return err


# Keys attach_price_rows adds to a kernels table (such tables are valid planner inputs; the schema itself
# describes the base table, so they are checked apart from it)
ROWS_TABLE_KEYS = ("price_rows", "allow_shared", "count_mode", "data_layout", "rows_scope", "gpu_device")
ROWS_SCOPES = ("all", "sc_bcc", "n2", "sc_bcc+n2")


def _base_table_view(table):
    """The schema view of a table: without the attached-rows keys, and with the '+rows:...' name suffix of
    attach_price_rows mapped onto the schema's name alphabet."""
    if not isinstance(table, dict) or not any(k in table for k in ROWS_TABLE_KEYS):
        return table
    base = {k: v for k, v in table.items() if k not in ROWS_TABLE_KEYS}
    if isinstance(base.get("name"), str):
        base["name"] = re.sub(r"[^A-Za-z0-9_.+-]", "-", base["name"])
    return base


def check_table(table):
    if isinstance(table, dict) and table.get("price_rows") is not None:
        from . import price_rows as _pr
        doc = table["price_rows"]
        if not isinstance(doc, dict) or doc.get("schema") != _pr.SCHEMA or not isinstance(doc.get("rows"), list):
            raise SchemaError("price table (price_rows)", [f"price_rows: not a {_pr.SCHEMA} document"])
        if table.get("rows_scope", "all") not in ROWS_SCOPES:
            raise SchemaError("price table (price_rows)", [f"rows_scope must be one of {ROWS_SCOPES}"])
    errs = schema_errors(_base_table_view(table), "vernier-prices/1")
    if errs:
        raise SchemaError("price table (schema)", errs)
    cat = categories()
    err = []
    for name in table["units"]:
        if name not in cat:
            err.append(f"units/{name}: not in the unit catalogue")
        elif cat[name] == "count":
            err.append(f"units/{name}: bookkeeping unit, must not be priced")
    if "pass_sample" in table["units"] and any(u in table["units"] for u in PASS_BREAKDOWN):
        err.append("units: price the pass either by pass_sample or by its breakdown, not both")
    if isinstance(table, dict) and table.get("kernels") is not None:
        err.extend(_validate_kernels(table["kernels"]))
    if isinstance(table, dict) and table.get("price_rows") is not None and not table_has_kernels(table):
        err.append("price_rows: production rows need a kernels table")
    if err:
        raise SchemaError("price table (semantics)", err)
    return table


def _fft_price(table, cls, key):
    n = fft_class_size(cls)
    r, m = FFT_RADICES[cls // FFT_MAXLOG2], cls % FFT_MAXLOG2
    for row in table.get("fft", []):
        if row["radix"] == r and row["m_lo"] <= m <= row["m_hi"] and key + "_per_nlog2n" in row:
            return row[key + "_per_nlog2n"] * n * math.log2(n) if n > 1 else 0.0
    return None


def fft_rate(table, n, key="b"):
    """Return the per-(n log2 n) rate for FFT size n = r * 2^m from a vernier-prices/1 table."""
    cls = fft_class_index(n)
    r, m = FFT_RADICES[cls // FFT_MAXLOG2], cls % FFT_MAXLOG2
    for row in table.get("fft", []):
        if row["radix"] == r and row["m_lo"] <= m <= row["m_hi"] and key + "_per_nlog2n" in row:
            return float(row[key + "_per_nlog2n"])
    return None


def cost(counted, table, key="b"):
    """Cost of counted units: counted = {'units': {name: count}, 'fft_calls': {class (int or str): count}}.

    Returns {'incl': ..., 'excl': ..., 'pass': ..., 'missing': [unpriced units with nonzero count]}.
    """
    cat = categories()
    convention = "pass_sample" in table["units"]  # paper convention: p x pass_sample stands for the whole pass
    total = {"pass": 0.0, "search": 0.0}
    missing = []
    for name, n in counted.get("units", {}).items():
        c = cat.get(name)
        if n == 0 or c == "count":
            continue
        if c == "pass" and convention != (name == "pass_sample"):
            continue  # the other description of the same pass
        p = table["units"].get(name, {}).get(key)
        if p is None or c is None:
            missing.append(name)
            continue
        total[c] += p * n
    for cls, n in counted.get("fft_calls", {}).items():
        if n == 0:
            continue
        p = _fft_price(table, int(cls), key)
        if p is None:
            missing.append(f"fft[{fft_class_size(int(cls))}]")
            continue
        total["search"] += p * n
    return {"incl": total["pass"] + total["search"], "excl": total["search"], "pass": total["pass"],
            "missing": missing}


def load_table(path):
    with open(path) as f:
        doc = json.load(f)
    if isinstance(doc, dict) and doc.get("schema") in ("vernier-bench-prices/1", "vernier-bench-baseline/1"):
        return table_from_bench(doc)
    return check_table(doc)


def list_tables():
    """Return the names of all shipped paper price tables."""
    return tuple(sorted(p.stem for p in _PRICES_DIR.glob("*.json")))


def load_builtin(name):
    """Load one of the shipped paper price tables (paper-V2, paper-M2, paper-N5, paper-hi,
    or the family re-certification tables paper-R2, paper-M2-n4, paper-R5)."""
    path = _PRICES_DIR / f"{name}.json"
    if not path.is_file():
        raise FileNotFoundError(f"unknown built-in price table {name!r}; available: {list_tables()}")
    return load_table(path)


def resolve_table(table):
    """Accept a vernier-prices/1 dict, a vernier-bench-{prices,baseline}/1 dict, a built-in name, or a JSON path."""
    if isinstance(table, dict):
        if table.get("schema") in ("vernier-bench-prices/1", "vernier-bench-baseline/1"):
            return table_from_bench(table)
        return check_table(table)
    if isinstance(table, (str, Path)):
        s = str(table)
        p = _PRICES_DIR / f"{s}.json"
        if p.is_file():
            return load_table(p)
        if not Path(s).is_file() and os.sep not in s and not s.endswith(".json"):
            raise ValueError(
                f"unknown price table {s!r}; built-in tables: {', '.join(list_tables())}"
            )
        return load_table(s)
    raise TypeError(f"unsupported price table specification: {type(table)!r}")


# ---------------------------------------------------------------------------
# Re-pricing harness
# ---------------------------------------------------------------------------

def reprice_legacy_counts(counts, table, include_pass=False, samples=None, fft_N=None, key="b"):
    """Price a legacy round count dictionary (rd, fftS, fftL, ffts, ar, ar_col, ar_seg, inc, ...) under a
    vernier-prices/1 table.

    Legacy counts map cleanly to Vernier's units:
      - rd: sample reads (1 b/sample in excl; plus pass_sample * samples when include_pass=True)
      - fftS / fftL: N log2 N work units for small (<=2^18) / large (>2^18) FFTs, or explicit list 'ffts': [(N, ncalls)]
      - inc: StackSlide / FDMT sum terms (`sum_term`)
      - ar / ar_child: R5 arithmetic flops (`segcomb_flop` for V2; or `child`/20 when ar_child != segcomb_flop)
      - ar_col: column demodulation R5 flops (`demod_sample` / 34)
      - ar_seg: segment combination R5 flops (`child_term` / 52)
    """
    tab = resolve_table(table)
    u = tab["units"]
    ar_col_rate = u["demod_sample"][key] / 34.0
    ar_child_rate = u["child"][key] / 20.0
    ar_seg_rate = u["child_term"][key] / 52.0
    inc_rate = u["sum_term"][key]

    rd_val = float(counts.get("rd", 0.0))
    # FFT work
    fft_cost = 0.0
    if "ffts" in counts and counts["ffts"]:
        for N, ncalls in counts["ffts"]:
            N_int = int(round(N))
            rate = fft_rate(tab, N_int, key=key)
            if rate is None:
                raise KeyError(f"FFT size {N_int} missing from price table {tab['name']}")
            fft_cost += float(ncalls) * N_int * math.log2(N_int) * rate
    elif fft_N is not None:
        N_int = int(round(fft_N))
        rate = fft_rate(tab, N_int, key=key)
        if rate is None:
            raise KeyError(f"FFT size {N_int} missing from price table {tab['name']}")
        fft_cost += (float(counts.get("fftS", 0.0)) + float(counts.get("fftL", 0.0))) * rate
    else:
        # Bounding rates for split small/large FFT work (REVIEW_fig1 H-family rule: 2^18 small, 2^19/2^28 large)
        kS = fft_rate(tab, 1 << 18, key=key)
        kL = fft_rate(tab, 1 << 19, key=key)
        fft_cost += float(counts.get("fftS", 0.0)) * kS + float(counts.get("fftL", 0.0)) * kL

    ar_cost = (
        float(counts.get("ar", 0.0)) * ar_child_rate
        + float(counts.get("ar_child", 0.0)) * ar_child_rate
        + float(counts.get("ar_seg", 0.0)) * ar_seg_rate
        + float(counts.get("ar_col", 0.0)) * ar_col_rate
        + float(counts.get("inc", 0.0)) * inc_rate
    )
    excl = rd_val + fft_cost + ar_cost
    pass_c = 0.0
    if include_pass:
        s = float(samples if samples is not None else rd_val)
        if "pass_sample" in u:
            pass_c = u["pass_sample"][key] * s
        else:
            pass_c = sum(u.get(k, {}).get(key, 0.0) for k in PASS_BREAKDOWN) * s
    return {"excl": excl, "pass": pass_c, "incl": excl + pass_c, "fft": fft_cost, "ar": ar_cost, "rd": rd_val}


# ---------------------------------------------------------------------------
# Drift checking (±10 % band)
# ---------------------------------------------------------------------------

def check_drift(measured, reference, key="ns", tol=0.10):
    """Compare measured table against a reference table on all shared units and FFT classes.

    Returns {'ok': bool, 'max_rel_diff': float, 'violations': [...]}.
    """
    m = resolve_table(measured)
    r = resolve_table(reference)
    violations = []
    max_rel = 0.0

    for uname, mu in m["units"].items():
        if uname not in r["units"]:
            continue
        mv = mu.get(key)
        rv = r["units"][uname].get(key)
        if mv is None or rv is None or rv <= 0:
            continue
        rel = abs(mv - rv) / rv
        max_rel = max(max_rel, rel)
        if rel > tol:
            violations.append({"kind": "unit", "name": uname, "measured": mv, "reference": rv, "rel_diff": rel})

    for rad in FFT_RADICES:
        for exp in range(10, 26):
            n = rad << exp
            mv = fft_rate(m, n, key=key)
            rv = fft_rate(r, n, key=key)
            if mv is None or rv is None or rv <= 0:
                continue
            rel = abs(mv - rv) / rv
            max_rel = max(max_rel, rel)
            if rel > tol:
                violations.append({"kind": "fft", "size": n, "measured": mv, "reference": rv, "rel_diff": rel})

    return {"ok": len(violations) == 0, "max_rel_diff": max_rel, "tol": tol, "violations": violations}


# ---------------------------------------------------------------------------
# Callgrind FP instruction counter
# ---------------------------------------------------------------------------

_INS_RE = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
_ARITH_RE = re.compile(r"^v?(add|sub|mul|div|sqrt|min|max|addsub|hadd|hsub)(ss|sd|ps|pd)$")
_FMA_RE = re.compile(r"^v?f(n?m(add|sub)|maddsub|msubadd)(132|213|231)?(ss|sd|ps|pd)$")
_DP_RE = re.compile(r"^v?dp(ps|pd)$")
_CMP_RE = re.compile(r"^v?(cmp\w*(ss|sd|ps|pd)|u?comis(s|d))$")
_CVT_RE = re.compile(r"^v?(cvt\w+|round(ss|sd|ps|pd))$")
_X87A_RE = re.compile(
    r"^f(add|sub|subr|mul|div|divr|sqrt|abs|chs|rndint|scale|prem1?|xtract)p?[sl]?$"
    r"|^fi(add|sub|subr|mul|div|divr)[sl]?$"
)
_X87T_RE = re.compile(r"^f(sin|cos|sincos|ptan|patan|yl2x|yl2xp1|2xm1)$")
_X87C_RE = re.compile(r"^f(u?comi?p?|ucomp+|ucom|com|comp+|tst)$")
_PREFIXES = frozenset(("rep", "repz", "repnz", "lock", "notrack", "bnd", "data16", "addr32", "cs", "ds"))


def _vec_width(ops):
    if "%zmm" in ops:
        return 512
    if "%ymm" in ops:
        return 256
    return 128


def classify_x86_fp(mn, ops):
    """Classify an x86-64 mnemonic+operands as (category, lanes, type) or None (non-FP)."""
    m = _ARITH_RE.match(mn)
    if m:
        t = m.group(2)
        lanes = 1 if t[0] == "s" else _vec_width(ops) // (32 if t == "ps" else 64)
        return "arith", lanes, t
    m = _FMA_RE.match(mn)
    if m:
        t = m.group(4)
        lanes = 1 if t[0] == "s" else _vec_width(ops) // (32 if t == "ps" else 64)
        return "fma", 2 * lanes, t
    m = _DP_RE.match(mn)
    if m:
        t = m.group(1)
        w = _vec_width(ops)
        n = w // (32 if t == "ps" else 64)
        return "arith", 2 * n - (1 if w == 128 else 2), t
    m = _CMP_RE.match(mn)
    if m:
        t = mn[-2:]
        lanes = 1 if (t in ("ss", "sd") or "comis" in mn) else _vec_width(ops) // (32 if t == "ps" else 64)
        return "cmp", lanes, t
    m = _CVT_RE.match(mn)
    if m:
        lanes = 1 if ("ss" in mn[-4:] or "sd" in mn[-4:] or "si" in mn) else max(1, _vec_width(ops) // 64)
        return "cvt", lanes, mn
    if _X87T_RE.match(mn):
        return "x87trans", 1, "x87"
    if _X87A_RE.match(mn):
        return "x87", 1, "x87"
    if _X87C_RE.match(mn):
        return "cmp", 1, "x87"
    return None


def _disasm_addresses(elf_path, addrs):
    out = {}
    if not elf_path or not os.path.exists(elf_path) or not addrs:
        return out
    lo, hi = min(addrs), max(addrs)
    try:
        p = subprocess.run(
            ["objdump", "-d", "--no-show-raw-insn", "-w",
             f"--start-address={lo:#x}", f"--stop-address={hi + 1:#x}", elf_path],
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, check=False,
        )
    except OSError:
        return out
    for line in p.stdout.splitlines():
        m = _INS_RE.match(line)
        if not m:
            continue
        addr = int(m.group(1), 16)
        if addr in addrs:
            mn, ops = m.group(2), m.group(3)
            if mn in _PREFIXES and ops:
                sp = ops.split(None, 1)
                mn = sp[0]
                ops = sp[1] if len(sp) > 1 else ""
            out[addr] = (mn, ops)
    return out


def fpcount_callgrind(cg_path):
    """Parse a callgrind output file (--dump-instr=yes) and compute M1 convention b = flops + Ir - fp_instr."""
    names = {"ob": {}, "fn": {}, "fl": {}}

    def resolve(kind, s):
        m = re.match(r"\((\d+)\)\s*(.*)", s)
        if m:
            idx, nm = m.group(1), m.group(2)
            if nm:
                names[kind][idx] = nm
                return nm
            return names[kind].get(idx, "")
        return s

    addr_ir = collections.defaultdict(int)
    ob = None
    lastpos = 0
    skip_next = False
    with open(cg_path) as f:
        for raw in f:
            line = raw.rstrip("\n")
            if not line:
                continue
            c0 = line[0]
            if c0.isdigit() or c0 in "+-*":
                tok = line.split()
                p = tok[0]
                if p == "*":
                    pos = lastpos
                elif p[0] == "+":
                    pos = lastpos + int(p[1:], 0)
                elif p[0] == "-":
                    pos = lastpos - int(p[1:], 0)
                else:
                    pos = int(p, 0)
                lastpos = pos
                if skip_next:
                    skip_next = False
                    continue
                ir = int(tok[1]) if len(tok) > 1 else 0
                addr_ir[(ob, pos)] += ir
                continue
            if line.startswith("ob="):
                ob = resolve("ob", line[3:])
            elif line.startswith("cob="):
                resolve("ob", line[4:])
            elif line.startswith("fn="):
                resolve("fn", line[3:])
            elif line.startswith(("cfn=", "cfi=", "cfl=")):
                resolve("fn" if line.startswith("cfn") else "fl", line[4:])
            elif line.startswith(("fl=", "fi=", "fe=")):
                resolve("fl", line[3:])
            elif line.startswith("calls="):
                skip_next = True

    by_ob = collections.defaultdict(set)
    for o, a in addr_ir:
        by_ob[o].add(a)
    insinfo = {}
    for o, addrs in by_ob.items():
        d = _disasm_addresses(o, addrs)
        for a in addrs:
            insinfo[(o, a)] = d.get(a)

    tot = collections.Counter()
    unresolved_ir = 0
    for (o, a), ir in addr_ir.items():
        tot["Ir"] += ir
        info = insinfo.get((o, a))
        if info is None:
            unresolved_ir += ir
            continue
        cl = classify_x86_fp(*info)
        if cl is None:
            continue
        kind, lanes, _ = cl
        tot[kind] += ir * lanes
        tot[kind + "_instr"] += ir

    flops = tot["arith"] + tot["fma"]
    flops_ext = flops + tot["cmp"] + tot["cvt"] + tot["x87"] + tot["x87trans"]
    fp_instr = sum(v for k, v in tot.items() if k.endswith("_instr"))
    ir_tot = tot["Ir"]
    b = flops + ir_tot - fp_instr
    b_ext = flops_ext + ir_tot - fp_instr
    return {
        "Ir": ir_tot,
        "unresolved_Ir": unresolved_ir,
        "flops": flops,
        "flops_ext": flops_ext,
        "fp_instr": fp_instr,
        "b": b,
        "b_ext": b_ext,
    }


# ---------------------------------------------------------------------------
# Machine fingerprint, fixed reference micro-benchmark, and wall-clock costing
# ---------------------------------------------------------------------------

_TRACKED_CPU_FLAGS = ("avx2", "avx512f", "avx512dq", "avx512vl", "fma", "sse4_2", "f16c", "bmi2")


def _read_text_quiet(path):
    try:
        return Path(path).read_text()
    except OSError:
        return ""


_MACHINE_FP_CACHE = None


def machine_fingerprint():
    """Collect a structured machine fingerprint for keying price tables and detecting host CPU changes.

    Records: CPU model (lscpu / /proc/cpuinfo), base/max/current MHz (cpufreq / /proc/cpuinfo / lscpu),
    ISA flags (avx2, avx512, fma, ...), core count, memory size, kernel, architecture, and a deterministic
    12-hex `fingerprint_id` over the hardware properties (excluding hostname and instantaneous MHz jitter).
    """
    global _MACHINE_FP_CACHE
    if _MACHINE_FP_CACHE is not None:
        fp = dict(_MACHINE_FP_CACHE)
        fp["flags"] = list(fp["flags"])
        return fp
    cpu_model = ""
    cpu_mhz = None
    base_mhz = None
    max_mhz = None
    raw_flags = set()

    try:
        p = subprocess.run(["lscpu"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, check=False)
        if p.returncode == 0:
            for line in p.stdout.splitlines():
                if ":" not in line:
                    continue
                k, v = [x.strip() for x in line.split(":", 1)]
                if k == "Model name" and not cpu_model:
                    cpu_model = v
                elif k == "CPU max MHz":
                    try:
                        max_mhz = float(v)
                    except ValueError:
                        pass
                elif k == "Flags":
                    raw_flags.update(v.lower().split())
    except OSError:
        pass

    cpuinfo = _read_text_quiet("/proc/cpuinfo")
    mhz_vals = []
    for line in cpuinfo.splitlines():
        if ":" not in line:
            continue
        k, v = [x.strip() for x in line.split(":", 1)]
        kl = k.lower()
        if kl == "model name" and not cpu_model:
            cpu_model = v
        elif kl == "cpu mhz":
            try:
                mhz_vals.append(float(v))
            except ValueError:
                pass
        elif kl == "flags" and not raw_flags:
            raw_flags.update(v.lower().split())
    if mhz_vals:
        mhz_vals.sort()
        cpu_mhz = round(mhz_vals[len(mhz_vals) // 2], 1)

    bf = _read_text_quiet("/sys/devices/system/cpu/cpu0/cpufreq/base_frequency").strip()
    if bf.isdigit():
        base_mhz = round(int(bf) / 1000.0, 1)
    mf = _read_text_quiet("/sys/devices/system/cpu/cpu0/cpufreq/cpuinfo_max_freq").strip()
    if mf.isdigit() and max_mhz is None:
        max_mhz = round(int(mf) / 1000.0, 1)

    if not cpu_model:
        cpu_model = platform.processor() or platform.machine() or "unknown"

    mem_bytes = 0
    for line in _read_text_quiet("/proc/meminfo").splitlines():
        if line.startswith("MemTotal:"):
            parts = line.split()
            if len(parts) >= 2 and parts[1].isdigit():
                mem_bytes = int(parts[1]) * 1024
            break
    mem_gib = round(mem_bytes / (1024.0 ** 3), 2) if mem_bytes > 0 else 0.0

    cores = int(os.cpu_count() or 1)
    arch = platform.machine() or "unknown"
    kernel = platform.release() or "unknown"
    hostname = socket.gethostname() or platform.node() or "host"

    flags = sorted(f for f in _TRACKED_CPU_FLAGS if f in raw_flags)
    avx2 = "avx2" in raw_flags
    avx512 = any(f.startswith("avx512") for f in raw_flags)
    fma = "fma" in raw_flags

    hw_canon = json.dumps({
        "cpu_model": cpu_model,
        "flags": flags,
        "cores": cores,
        "mem_gib_bin": int(round(mem_gib)),
        "arch": arch,
    }, sort_keys=True, separators=(",", ":")).encode("utf-8")
    fp_id = hashlib.sha256(hw_canon).hexdigest()[:12]

    mhz_tag = f"{max_mhz or base_mhz or cpu_mhz or 0.0:.0f}"
    flags_tag = ",".join(f for f in ("avx2", "avx512", "fma") if {"avx2": avx2, "avx512": avx512, "fma": fma}[f]) or "scalar"
    host_key = (
        f"fp={fp_id} | cpu={cpu_model} | mhz={mhz_tag} | flags={flags_tag} "
        f"| cores={cores} | mem_gib={mem_gib:.1f} | kernel={kernel}"
    )

    out = {
        "fingerprint_id": fp_id,
        "cpu_model": cpu_model,
        "cpu_mhz": cpu_mhz,
        "base_mhz": base_mhz,
        "max_mhz": max_mhz,
        "flags": flags,
        "avx2": avx2,
        "avx512": avx512,
        "fma": fma,
        "cores": cores,
        "memory_bytes": mem_bytes,
        "memory_gib": mem_gib,
        "kernel": kernel,
        "arch": arch,
        "hostname": hostname,
        "host_key": host_key,
    }
    _MACHINE_FP_CACHE = dict(out)
    _MACHINE_FP_CACHE["flags"] = list(flags)
    return out


def parse_host_fingerprint(host_str):
    """Parse structured fingerprint fields encoded in a `vernier-prices/1` table's `host` string."""
    out = {}
    if not host_str or not isinstance(host_str, str):
        return out
    for part in host_str.split("|"):
        part = part.strip()
        if "=" in part:
            k, v = part.split("=", 1)
            out[k.strip()] = v.strip()
    if "cores" in out:
        try:
            out["cores"] = int(out["cores"])
        except ValueError:
            pass
    if "mem_gib" in out:
        try:
            out["memory_gib"] = float(out["mem_gib"])
        except ValueError:
            pass
    if "cpu" in out:
        out["cpu_model"] = out["cpu"]
    if "fp" in out:
        out["fingerprint_id"] = out["fp"]
    if "flags" in out and isinstance(out["flags"], str):
        fl = [x for x in out["flags"].split(",") if x and x != "scalar"]
        out["flags_summary"] = fl
        out["avx2"] = "avx2" in fl
        out["avx512"] = "avx512" in fl
        out["fma"] = "fma" in fl
    return out


def compare_fingerprints(prev, curr):
    """Compare two machine fingerprints (dicts or `host` strings) and flag a changed CPU or VM shape."""
    p = parse_host_fingerprint(prev) if isinstance(prev, str) else dict(prev or {})
    c = parse_host_fingerprint(curr) if isinstance(curr, str) else dict(curr or {})
    reasons = []
    if p.get("cpu_model") and c.get("cpu_model") and p["cpu_model"] != c["cpu_model"]:
        reasons.append(f"cpu_model changed: {p['cpu_model']!r} -> {c['cpu_model']!r}")
    for flag in ("avx2", "avx512", "fma"):
        if flag in p and flag in c and bool(p[flag]) != bool(c[flag]):
            reasons.append(f"flag {flag} changed: {p[flag]} -> {c[flag]}")
    if p.get("cores") and c.get("cores") and int(p["cores"]) != int(c["cores"]):
        reasons.append(f"cores changed: {p['cores']} -> {c['cores']}")
    pm, cm = p.get("memory_gib"), c.get("memory_gib")
    if pm and cm and abs(float(pm) - float(cm)) / max(float(pm), 1.0) > 0.05:
        reasons.append(f"memory_gib changed: {pm} -> {cm}")
    pid, cid = p.get("fingerprint_id"), c.get("fingerprint_id")
    if not reasons and pid and cid and pid != cid:
        reasons.append(f"fingerprint_id changed: {pid} -> {cid}")
    return {
        "changed": bool(reasons),
        "reasons": reasons,
        "prev_id": pid,
        "curr_id": cid,
        "prev_cpu": p.get("cpu_model"),
        "curr_cpu": c.get("cpu_model"),
    }


def table_has_kernels(table):
    """Return True if a price table carries shape-resolved kernel prices (P2)."""
    return bool(isinstance(table, dict) and table.get("kernels"))


def table_has_ns(table):
    """Return True if a price table carries measured wall-clock `ns` prices (scalar or shape-resolved P2)."""
    return table_has_kernels(table) or any("ns" in u for u in table.get("units", {}).values())


def table_has_cuda(table):
    """True if a price table prices any kernel on the GPU (a cuda table or a hybrid CPU+CUDA table): the planner may
    then choose cuda impls, and with them (default for GPU planning) the APPROXIMATE
    cuda_*_fp16 impls whose error term twins.stage_fp16_rel_err adds to the certificate."""
    if not isinstance(table, dict):
        return False
    if table_device(table) == "cuda":
        return True
    return any(isinstance(e, dict) and e.get("device") == "cuda" for e in (table.get("kernels") or []))


def table_device(table):
    """Return the compute device ('cpu' or 'cuda') of a price table."""
    if not isinstance(table, dict):
        return "cpu"
    ks = table.get("kernels") or []
    if ks:
        devs = {e.get("device", "cpu") for e in ks if isinstance(e, dict)}
        if devs == {"cuda"}:
            return "cuda"
    host = str(table.get("host", "")).lower()
    name = str(table.get("name", "")).lower()
    if "cuda" in host or "cuda" in name or "rtx" in host:
        return "cuda"
    return "cpu"


_KERNELS_INDEX_CACHE = {}
_KERNELS_BUCKET_CACHE = {}


def _kernel_buckets(kidx):
    """Pre-bucket a kernels_index dict by (kernel, variant, impl, device), (kernel, impl, device), and kernel,
    precomputing log-numeric shape maps so `_lookup_kernel_ns` avoids O(N_kernels) scans and dict allocations."""
    bkey = (id(kidx), len(kidx))
    cached = _KERNELS_BUCKET_CACHE.get(bkey)
    if cached is not None:
        return cached
    by_kvid = {}
    by_kid = {}
    by_k = {}
    for x in kidx.values():
        if "ns" not in x:
            continue
        xs = x["shape"]
        xlog = {
            k: math.log(float(v))
            for k, v in xs.items()
            if isinstance(v, (int, float)) and not isinstance(v, bool) and v > 0
        }
        item = (x, xs, xlog, frozenset(xlog.keys()), bool(xs.get("list")), xs.get("bank"))
        xk = x["kernel"]
        xv = x["variant"]
        xi = x.get("impl", "default")
        xd = x.get("device", "cpu")
        by_kvid.setdefault((xk, xv, xi, xd), []).append(item)
        by_kid.setdefault((xk, xi, xd), []).append(item)
        by_k.setdefault(xk, []).append(item)
    if len(_KERNELS_BUCKET_CACHE) > 64:
        _KERNELS_BUCKET_CACHE.clear()
    res = (by_kvid, by_kid, by_k)
    _KERNELS_BUCKET_CACHE[bkey] = res
    return res


def kernels_index(table, threads=1, device=None):
    """Index `table['kernels']` by shape_id for one thread count (and optional device filter; None = all devices).

    Falls back to `threads=1` if no entries exist for the requested thread count.
    Returns `(prices_t_dict, matched_threads)`.
    """
    if not table_has_kernels(table):
        return {}, 1
    from . import bench_calls as _bc
    ks = table["kernels"]
    k0_ns = float(ks[0].get("ns", 0.0)) if (ks and isinstance(ks[0], dict)) else 0.0
    k1_ns = float(ks[-1].get("ns", 0.0)) if (ks and isinstance(ks[-1], dict)) else 0.0
    ckey = (id(table), table.get("name"), len(ks), round(k0_ns, 6), round(k1_ns, 6), int(threads), device)
    cached = _KERNELS_INDEX_CACHE.get(ckey)
    if cached is not None:
        return cached

    def _build(want_thr):
        out = {}
        for e in ks:
            if not isinstance(e, dict) or "ns" not in e:
                continue
            if int(e.get("threads", 1)) != want_thr:
                continue
            edev = e.get("device", _bc.DEFAULT_DEVICE)
            if device is not None and edev != device:
                continue
            sid = e.get("id") or _bc.shape_id(
                e["kernel"], e["variant"], e["shape"], e.get("impl", _bc.DEFAULT_IMPL), edev,
            )
            out[sid] = e
        return out

    idx = _build(int(threads))
    used_thr = int(threads)
    if not idx and int(threads) != 1:
        idx = _build(1)
        used_thr = 1
    if len(_KERNELS_INDEX_CACHE) > 64:
        _KERNELS_INDEX_CACHE.clear()
        _KERNELS_BUCKET_CACHE.clear()
    _KERNELS_INDEX_CACHE[ckey] = (idx, used_thr)
    return idx, used_thr


def bench_doc_date(bench_doc):
    """Deterministic date tag for a table derived from a bench document.

    The tag is the document's own `created` date (YYYY-MM-DD), not the wall-clock date of the
    conversion: the derived table's name ends up in every plan's `cost.price_set`, so a date taken
    from `datetime.date.today()` changed all plan hashes at midnight. Documents without a usable
    `created` field get a content hash instead (`sha` + 10 hex digits)."""
    created = str(bench_doc.get("created") or "")
    m = re.match(r"(\d{4}-\d{2}-\d{2})", created)
    if m:
        return m.group(1)
    blob = json.dumps(bench_doc, sort_keys=True, separators=(",", ":"), default=str).encode()
    return "sha" + hashlib.sha256(blob).hexdigest()[:10]


def table_from_bench(bench_doc, threads=None, name=None, panel=None):
    """Convert a `vernier-bench-prices/1` or `vernier-bench-baseline/1` document into a P2
    `vernier-prices/1` table carrying both shape-resolved `kernels` and scalar fallback `units`/`fft`.
    Idempotent if `bench_doc` is already a `vernier-prices/1` table."""
    from . import bench_calls as _bc
    schema = bench_doc.get("schema", "")
    if schema == "vernier-prices/1":
        return check_table(bench_doc)
    fp = bench_doc.get("machine") or {}
    ref_score = float((bench_doc.get("reference") or {}).get("score") or 1.0)
    dev_raw = str(bench_doc.get("device") or "cpu")
    idev = "cuda" if dev_raw.startswith("cuda") else "cpu"

    # Extract per-thread kernel maps
    thr_maps = {}
    if schema == "vernier-bench-baseline/1":
        t_val = int(bench_doc.get("threads") or 1)
        thr_maps[t_val] = bench_doc.get("kernel_prices") or {}
    else:
        for tk, mp in (bench_doc.get("threads") or {}).items():
            thr_maps[int(tk)] = mp or {}
    if threads is not None:
        want = {int(threads)} if isinstance(threads, (int, str)) else {int(t) for t in threads}
        thr_maps = {t: m for t, m in thr_maps.items() if t in want} or thr_maps

    kernels = []
    for thr, mp in sorted(thr_maps.items()):
        for e in mp.values():
            if not isinstance(e, dict) or "ns" not in e or not (float(e["ns"]) > 0.0):
                continue
            edev = e.get("device") or idev
            rec = {
                "kernel": e["kernel"],
                "variant": e["variant"],
                "impl": e.get("impl", _bc.DEFAULT_IMPL),
                "device": edev,
                "shape": e["shape"],
                "unit": e["unit"],
                "ns": float(e["ns"]),
                "threads": int(thr),
            }
            if e.get("spread") is not None and float(e["spread"]) >= 0.0:
                rec["spread"] = float(e["spread"])
            kernels.append(rec)

    # Scalar fallback units & fft (paper-M2 b paired with nominal ns from ref_score or measured pass/spectra)
    m2 = load_builtin("paper-M2")
    nom_ns_per_b = 1.0 / (float(REFERENCE_BASELINE["b_per_ns_ref"]) * max(0.05, ref_score))
    pass_ns_vals = [k["ns"] for k in kernels if k["kernel"] == "pass" and k["variant"] == "wls" and k["threads"] == 1]
    pass_ns = sorted(pass_ns_vals)[len(pass_ns_vals) // 2] if pass_ns_vals else (m2["units"]["pass_sample"]["b"] * nom_ns_per_b)

    units_tbl = {}
    for uname, uval in m2["units"].items():
        b_v = float(uval["b"])
        ns_v = pass_ns if uname == "pass_sample" else (b_v * nom_ns_per_b)
        units_tbl[uname] = {"b": b_v, "ns": ns_v}
    fft_tbl = []
    for row in m2["fft"]:
        r = dict(row)
        r["ns_per_nlog2n"] = float(row["b_per_nlog2n"]) * nom_ns_per_b
        fft_tbl.append(r)

    fp_id = fp.get("fingerprint_id") or "unknown"
    dev_tag = "" if idev == "cpu" else f"-{idev}"
    host_key = fp.get("host_key") or f"fp={fp_id} | cpu={fp.get('cpu_model', 'unknown')} | device={dev_raw}"
    today = bench_doc_date(bench_doc)
    safe_name = re.sub(r"[^A-Za-z0-9_.+-]+", "_", name or f"local-bench-{fp_id}{dev_tag}-{today}")
    if not safe_name.startswith(("paper-", "local-")):
        safe_name = "local-" + safe_name
    tab = {
        "schema": "vernier-prices/1",
        "name": safe_name,
        "kind": "local",
        "source": f"vernier.prices.table_from_bench ({dev_raw}, {len(kernels)} shapes) | ref_cpu={REFERENCE_CPU} | ref_score={ref_score:.6f}",
        "host": host_key,
        "date": today,
        "units": units_tbl,
        "fft": fft_tbl,
        "kernels": kernels,
    }
    return check_table(tab)


def _shape_work_scale(kernel, variant, gs, xs):
    """Physical work-ratio adjustment when pricing a novel shape `gs` from a nearest measured shape `xs`.

    Returns 1.0 for exact shape matches; scales per-unit ns smoothly by the kernel's inner-loop work dimension
    (N, G, L, span_T*fs_hz, n_samp*log2(n_samp)) so SA sees a physically accurate wall-clock surface.
    """
    if kernel == "INCOH_DIRECT":
        n_g, n_x = float(gs.get("N", 1)), float(xs.get("N", 1))
        return max(0.05, min(100.0, n_g / max(1.0, n_x)))
    if kernel == "COH_SEGCOMB":
        w_g = float(gs.get("N", 1)) * float(gs.get("G", 1))
        w_x = float(xs.get("N", 1)) * float(xs.get("G", 1))
        return max(0.01, min(1000.0, w_g / max(1.0, w_x)))
    if kernel == "INCOH_TREE":
        l_g, l_x = float(gs.get("L", 1)) + 1.0, float(xs.get("L", 1)) + 1.0
        return max(0.1, min(20.0, l_g / max(1.0, l_x)))
    if kernel == "COH_DIRECT" and gs.get("lazy"):
        # Zoom cost per template scales linearly in span samples = span_T * read_factor * fs_hz (bench_probes.py:523)
        w_g = float(gs.get("span_T", 1.0)) * float(gs.get("read_factor", 1.0)) * float(gs.get("fs_hz", 1.0))
        w_x = float(xs.get("span_T", 1.0)) * float(xs.get("read_factor", 1.0)) * float(xs.get("fs_hz", 1.0))
        return max(1e-4, min(1e4, w_g / max(1e-9, w_x)))
    if kernel == "spectra":
        # Per-seg_col cost scales with n_samp * log2(n_samp) where n_samp = T_seg * P * tile_df_hz * fs_over_band
        def _nsamp(s):
            return max(16.0, float(s.get("T_seg", 1.0)) * float(s.get("P", 1)) * float(s.get("tile_df_hz", 1.0)) * float(s.get("fs_over_band", 1.25)))
        ng, nx = _nsamp(gs), _nsamp(xs)
        return max(1e-4, min(1e4, (ng * math.log2(ng)) / max(1.0, nx * math.log2(nx))))
    if kernel == "MAXPLUS_TRACK":
        w_g = (1.0 + float(gs.get("J", 0))) * max(1.0, float(gs.get("N", 2)) - 1.0)
        w_x = (1.0 + float(xs.get("J", 0))) * max(1.0, float(xs.get("N", 2)) - 1.0)
        return max(0.05, min(100.0, w_g / max(1.0, w_x)))
    return 1.0


def _lookup_kernel_ns(kidx, group, scalar_table=None, strict_impl=False):
    """Shape-resolved price lookup for one kernel_calls group (exact -> scaled nearest-shape -> scalar fallback).

    Preserves `(impl, device)` boundaries so non-default reference impls (e.g. `impl="ref"`) or another device
    (e.g. `device="cuda"`) are never confused with `(impl="default", device="cpu")`.
    When `strict_impl=True`, only matches entries with the exact requested `(kernel, variant, impl, device)`.
    """
    e = kidx.get(group["id"])
    if e and "ns" in e:
        return float(e["ns"]), e["unit"], "exact"

    gs = group["shape"]
    glog = {
        k: math.log(float(v))
        for k, v in gs.items()
        if isinstance(v, (int, float)) and not isinstance(v, bool) and v > 0
    }
    gkeys = frozenset(glog.keys())
    g_list = bool(gs.get("list"))
    g_bank = gs.get("bank")
    gk = group["kernel"]
    gv = group["variant"]
    gi = group.get("impl", "default")
    gd = group.get("device", "cpu")

    by_kvid, by_kid, by_k = _kernel_buckets(kidx)
    if strict_impl:
        tiers = (
            ("nearest-shape", by_kvid.get((gk, gv, gi, gd))),
        )
    else:
        tiers = (
            ("nearest-shape", by_kvid.get((gk, gv, gi, gd))),
            ("nearest-shape", by_kvid.get((gk, gv, "default", gd))),
            ("nearest-shape", by_kvid.get((gk, gv, "default", "cpu"))),
            ("nearest-variant", by_kid.get((gk, "default", gd))),
            ("nearest-variant", by_kid.get((gk, "default", "cpu"))),
            ("nearest-variant", by_k.get(gk)),
        )

    is_incoh = (gk == "INCOH_DIRECT")
    is_coh = (gk == "COH_DIRECT")
    best = None
    for how, bucket in tiers:
        if not bucket:
            continue
        for x, xs, xlog, xkeys, x_list, x_bank in bucket:
            # Keep list vs full-bank and bank kind consistent when matching INCOH_DIRECT / COH_DIRECT
            pen = 0.0
            if is_incoh:
                if g_list != x_list:
                    pen += 1e6
                if g_bank != x_bank:
                    pen += 6.0
            elif is_coh:
                if g_list != x_list:
                    pen += 1e6
            d = pen + 3.0 * len(gkeys ^ xkeys)
            for k, glv in glog.items():
                xlv = xlog.get(k)
                if xlv is not None:
                    d += abs(glv - xlv)
            if best is None or d < best[0]:
                best = (d, x)
        if best is not None:
            if is_coh and (not g_list) and best[0] >= 1e6:
                best = None
                continue
            bx = best[1]
            scale = _shape_work_scale(gk, gv, gs, bx["shape"])
            return float(bx["ns"]) * scale, bx["unit"], how

    if strict_impl:
        return None, None, "missing"

    # Fallback to scalar table units or bench proxy
    from . import bench_calls as _bc
    prim = _bc.PRIMARY.get(gk)
    if scalar_table is not None and prim and prim in scalar_table.get("units", {}):
        ns = scalar_table["units"][prim].get("ns")
        if ns is not None:
            return float(ns), prim, "scalar"
    if gk == "children":
        ch_ns = (scalar_table or {}).get("units", {}).get("child", {}).get("ns")
        return float(ch_ns) if ch_ns is not None else (52.36 / 6.0), "child", "scalar"
    if gk == "COH_DIRECT":
        return 50.0, "template", "proxy"
    return None, None, "missing"


def _fast_kernel_calls(plan_doc, est, tc, device):
    """Fast analytical equivalent of `bench_calls.kernel_calls` reusing precomputed `(est, tc)`.

    Avoids enumerating up to 4,096 tiles in `twins_bank.plan_tiles` (32M ops/atlas) and re-running
    `estimate_plan_units`, matching `bench_calls.kernel_calls(..., band_hz=tc['read_bw'])` identically
    while keeping `n_tiles = n_f * n_fd * n_fdd` exact even when `n_f > 4096`.
    """
    from . import bench_calls as _bc
    from . import planner_shapes as _shapes

    prep, data = plan_doc["prep"], plan_doc["data"]
    n_det = len(data["detectors"])
    fs_ratio = float(prep["fs_over_band"])
    n_tiles = int(tc["n_tiles"])
    df_req = float(prep["tile"]["df_hz"])
    tile_df = min(float(tc["B"]), df_req) if tc["B"] > 0 else df_req
    band = float(tc["read_bw"]) if tc["read_bw"] > 0 else tile_df
    fs = band * fs_ratio
    _r = _bc._r
    sid_fn = _bc.shape_id
    def_impl = _bc.DEFAULT_IMPL
    groups = []

    def add(kernel, variant, shape, units, **kw):
        impl = kw.pop("impl", def_impl)
        dev = kw.pop("device", device)
        g = {"kernel": kernel, "variant": variant, "impl": impl, "device": dev, "shape": shape, "units": units}
        g.update(kw)
        g["id"] = sid_fn(kernel, variant, shape, impl, dev)
        groups.append(g)

    resamp = prep["resampler"]
    add("pass", resamp["kind"],
        {"tile_df_hz": _r(band), "fs_over_band": _r(fs_ratio), "taps": int(resamp.get("taps", 12)),
         "merge": bool(prep.get("merge_detectors", True)), "n_det": n_det},
        {"pass_sample": float(est["units"]["pass_sample"])},
        impl=resamp.get("impl", def_impl))

    specs = {s["id"]: s for s in plan_doc["spectra"]}
    for sp in plan_doc["spectra"]:
        if sp.get("lazy", False):
            continue
        cols = sp.get("cols", {})
        n_col = int(cols.get("fd", 1)) * int(cols.get("fdd", 1))
        n_seg = int(sp["segments"].get("count", len(sp["segments"].get("list", [1]))))
        add("spectra", sp["kind"],
            {"emit": sp["emit"], "T_seg": _r(sp["T_seg"]), "P": int(sp["P"]), "tile_df_hz": _r(band),
             "fs_over_band": _r(fs_ratio), "n_col_fd": int(cols.get("fd", 1)), "n_col_fdd": int(cols.get("fdd", 1)),
             "subbin": sp.get("subbin_shift", "none"), "sc_R": int(sp.get("sc_R", 0)), "n_det": n_det},
            {"seg_col": float(n_tiles) * n_seg * n_col * _bc._keep_share(sp, n_seg, n_det)},
            provider=sp["id"], impl=sp.get("impl", def_impl))

    fd_span = None
    for st, ps in zip(plan_doc["stages"], est["per_stage"]):
        k = int(st["k"])
        comb = st["combine"]
        kind = comb["kind"]
        var = comb.get("variant", "auto")
        cimpl = comb.get("impl", def_impl)
        sp = specs[st["spectra"]]
        P = int(sp["P"])
        n_bins = max(1, int(round(tile_df * float(sp["T_seg"]) * P)))
        psu = ps["units"]
        n_tpl = float(ps["evaluated"])
        base = {"N": int(st["N"]), "list": k > 0, "emit": sp["emit"], "P": P, "T_seg": _r(sp["T_seg"])}
        if kind == "INCOH_DIRECT":
            shape = dict(base, n_bins=n_bins, n_col=int(sp.get("cols", {}).get("fd", 1)),
                         bank=st["bank"].get("lattice", st["bank"]["kind"]))
            add(kind, var, shape, {"template": n_tpl, "sum_term": float(psu.get("sum_term", 0.0))}, stage=k, impl=cimpl)
        elif kind == "INCOH_TREE":
            tr = comb.get("tree", {})
            if fd_span is None:
                fd_span = _shapes.box_fd_span(plan_doc["box"])
            n_fd = max(1.0, fd_span * float(st["T"]) * float(st["L"]))
            g_inc_t = max(1, int(tr.get("G_inc", 1)))
            n_lv_t = max(1, (int(st["N"]) + g_inc_t - 1) // g_inc_t)
            min_lt_t = max(1, (n_lv_t - 1).bit_length()) if n_lv_t > 1 else 0
            shape = dict(base, n_bins=n_bins, L=int(tr.get("L", min_lt_t)),
                         G_inc=g_inc_t, Ms=int(tr.get("Ms", 0)), TF=int(tr.get("TF", 4096)),
                         n_fd=int(round(n_fd)))
            add(kind, var, shape, {"template": n_tpl, "tree_node": float(psu.get("tree_node", 0.0))}, stage=k, impl=cimpl)
        elif kind == "COH_SEGCOMB":
            shape = dict(base, G=int(comb.get("G", 1)), n_col=int(sp.get("cols", {}).get("fd", 1)))
            add(kind, var, shape, {"template": n_tpl, "child_term": float(psu.get("child_term", 0.0))}, stage=k, impl=cimpl)
        elif kind == "COH_DIRECT":
            shape = dict(base, spectra_kind=sp["kind"], span_T=_r(float(st["L"])),
                         read_factor=_r(float(sp.get("read_factor", 1.0))), fs_hz=_r(fs), lazy=bool(sp.get("lazy")))
            add(kind, var, shape, {"template": n_tpl, "zoom_sample": float(psu.get("zoom_sample", 0.0))}, stage=k, impl=cimpl)
        elif kind == "MAXPLUS_TRACK":
            w = st.get("wander", {})
            d = w.get("delta", [1, 1])
            shape = dict(base, n_bins=n_bins, delta=[int(d[0]), int(d[-1])], J=int(w.get("J", 0)))
            add(kind, var, shape, {"template": n_tpl, "maxplus_cell": float(psu.get("maxplus_cell", 0.0))}, stage=k, impl=cimpl)
        if k > 0 and psu.get("child", 0.0) > 0:
            b = st["bank"]
            add("children", b.get("lattice", b["kind"]),
                {"enclosure": b.get("enclosure", "none"), "m_max": int(b.get("m_max", 0))},
                {"child": float(psu["child"])}, stage=k)
    return groups


def with_gpu_device(table, device):
    """A copy of a kernels price table whose wall-clock objective is the predicted whole-search GPU wall time on
    `device` (gpu_price model: 'a100', 'l4', 'rtx5060'), at the plan's cheapest tiling that fits the device's VRAM.
    Every planner path that prices a plan (atlas time prices, seeds, conform / certify costs, SA) then ranks designs and
    tilings by device seconds; certificates are unchanged. The CPU price stays available as `cpu_core_s_raw`."""
    from . import gpu_price as _gp
    dev = _gp.resolve_device(device)
    tab = dict(table if (isinstance(table, dict) and table.get("schema") == "vernier-prices/1") else resolve_table(table))
    if not table_has_kernels(tab):
        raise ValueError("with_gpu_device needs a kernels price table (e.g. 'local-epyc4565p-s3')")
    tab["gpu_device"] = dev["key"]
    tab["name"] = f"{tab.get('name', 'table')}+gpu:{dev['key']}"
    return tab


def _plan_gpu_wall_cost(plan_doc, table, objective, pick_variants, best_exact, allow_approximate):
    from . import gpu_price as _gp
    base = {k: v for k, v in table.items() if k != "gpu_device"}
    wc = plan_wall_cost(plan_doc, base, objective=objective, pick_variants=pick_variants, best_exact=best_exact,
                        allow_approximate=allow_approximate)
    g = _gp.plan_gpu_cost(wc.get("plan") or plan_doc, table["gpu_device"])
    gs = float(g["gpu_s"])
    wc.update({
        "cpu_core_s_raw": wc["core_s_raw"], "cpu_wall_8t_s_raw": wc["wall_8t_s_raw"],
        "core_s_raw": gs, "core_s_norm": gs, "wall_8t_s_raw": gs, "wall_8t_s_norm": gs, "core_excl_s_raw": gs,
        "core_pass_s_raw": 0.0, "scale8": 1.0, "device": "cuda",
        "gpu": {k: g.get(k) for k in ("device", "gpu_s", "mode", "n_tiles", "tile_s", "host_share", "tilings")},
        "pricing_mode": f"gpu:{g['device']}",
    })
    return wc


def plan_wall_cost(plan_doc, table, objective="core_s", pick_variants=False, best_exact=False,
                   allow_approximate=False):
    """Price a `vernier-plan/1` document in wall-clock time under `table`.

    A table made by `with_gpu_device` prices the predicted whole-search GPU wall time instead (both wall objectives
    then give the same device seconds; the CPU values move to `cpu_core_s_raw` / `cpu_wall_8t_s_raw`).

    When `table` carries P2 shape-resolved `kernels`, evaluates `bench_calls.kernel_calls(plan_doc)` against
    `kernels` and falls back to scalar unit prices for unprobed kernels. Without `kernels`, delegates to scalar
    `wall_cost`.

    - `best_exact=True`: prices each pass/spectra/combiner group at its cheapest measured/scaled registered EXACT
      `(variant, impl, device)` in `table` without mutating or deepcopying `plan_doc` (fast path for SA/atlas).
    - `pick_variants=True`: additionally applies winning EXACT `(variant, impl, device)` choices onto a deep copy
      of `plan_doc` (promoting registered P1 `impl` fields) and returns `variant_choice`.
    """
    from . import planner_shapes as _shapes
    if isinstance(table, dict) and table.get("gpu_device"):
        return _plan_gpu_wall_cost(plan_doc, table, objective, pick_variants, best_exact, allow_approximate)
    tab = table if (isinstance(table, dict) and table.get("schema") == "vernier-prices/1") else resolve_table(table)
    meta = table_metadata(tab)
    est = _shapes.estimate_plan_units(plan_doc)
    counted = {"units": est["units"], "fft_calls": est["fft_calls"]}

    if not table_has_kernels(tab):
        wc = wall_cost(counted, tab)
        wc["est"] = est
        wc["plan"] = plan_doc
        wc["variant_choice"] = {}
        wc["pricing_mode"] = "scalar"
        return wc

    from . import bench_calls as _bc
    from . import bench_variants as _bv
    from . import impls as _impls

    dev = table_device(tab)
    ks_devs = {e.get("device", "cpu") for e in tab["kernels"] if isinstance(e, dict)}
    avail_devs = tuple(d for d in _bc.DEVICES if d in ks_devs) or (dev,)
    want_thr = 8 if objective == "wall_8t" else 1
    kidx, used_thr = kernels_index(tab, threads=want_thr, device=None)
    p_use = plan_doc
    choice = {}

    # Analytical tile band_hz matching C tiles.c (avoids C-decoder & twins_bank.plan_tiles overhead inside SA)
    prep = p_use["prep"]
    tc = _shapes._tile_band_components(p_use)
    groups = _fast_kernel_calls(p_use, est, tc, dev)

    # Propagate explicit P1 `impl` / `meta.device` already set on `plan_doc` onto `groups`
    # (ensures accurate post-selection pricing even before PLAN-2 lands in bench_calls.py).
    merge_det = bool(prep.get("merge_detectors", True))

    def _zoom_cpu_only(grp):
        if merge_det:
            return False
        gk0 = grp["kernel"]
        if gk0 == "COH_DIRECT" and (grp["variant"] == "zoom" or grp["shape"].get("spectra_kind") == "zoom"):
            return True
        if gk0 == "spectra" and grp["variant"] == "zoom":
            return True
        return False

    meta_impl = (p_use.get("meta") or {}).get("impl") or {}
    meta_dev = (p_use.get("meta") or {}).get("device") or {}
    specs_by_id = {sp["id"]: sp for sp in p_use.get("spectra", [])}
    stages_list = p_use.get("stages", [])
    for g in groups:
        gk = g["kernel"]
        explicit_impl = None
        explicit_dev = None
        if gk == "pass":
            explicit_impl = prep.get("resampler", {}).get("impl") or meta_impl.get("pass")
            explicit_dev = meta_dev.get("pass")
        elif gk == "spectra":
            pid = g.get("provider")
            explicit_impl = (specs_by_id.get(pid) or {}).get("impl") or meta_impl.get(f"spectra:{pid}")
            explicit_dev = meta_dev.get(f"spectra:{pid}")
        elif gk != "children" and g.get("stage") is not None:
            st_k = int(g["stage"])
            if 0 <= st_k < len(stages_list):
                explicit_impl = stages_list[st_k].get("combine", {}).get("impl") or meta_impl.get(str(st_k))
                explicit_dev = meta_dev.get(str(st_k))
        if explicit_impl and explicit_impl != g["impl"]:
            g["impl"] = explicit_impl
            if explicit_dev is None:
                imp_dev = _impls.impl_device(gk, g["variant"], explicit_impl)
                if imp_dev is not None:
                    explicit_dev = imp_dev
                elif explicit_impl.startswith("cuda_"):
                    explicit_dev = "cuda"
        if explicit_dev and explicit_dev != g["device"]:
            g["device"] = explicit_dev
        # src/gpu/gpu_zoom.cu:862-866 returns VN_ENOTIMPL for 1-channel power zoom (merge_detectors=False),
        # falling back to 1-core CPU zoom_lazy_fast; price & emit CPU rather than cuda_zoom.
        if _zoom_cpu_only(g) and g["device"] == "cuda":
            g["device"] = _bc.DEFAULT_DEVICE
            if g["impl"] != _bc.DEFAULT_IMPL and (
                _impls.impl_device(gk, g["variant"], g["impl"]) == "cuda" or str(g["impl"]).startswith("cuda_")
            ):
                g["impl"] = _bc.DEFAULT_IMPL
        g["id"] = _bc.shape_id(gk, g["variant"], g["shape"], g["impl"], g["device"])

    def _emit_device_impl(kernel_name, variant_name, impl_name, dev_name):
        if impl_name == _bc.DEFAULT_IMPL and dev_name != _bc.DEFAULT_DEVICE:
            # EXACT impls only: an APPROXIMATE *_fp16 impl is never promoted silently, so the
            # planner uses fp16 only in plans that name it explicitly, where twins.stage_fp16_rel_err adds its term
            dev_impls = [nm for nm, dv in _impls.impls_of(kernel_name, variant_name).items()
                         if dv == dev_name and _bv.impl_is_exact(kernel_name, variant_name, nm)]
            if dev_impls:
                return dev_impls[0]
        return impl_name

    # Choose cheapest measured/scaled registered EXACT (variant, impl, device) per group (P1/P2/G1);
    # APPROXIMATE *_fp16 impls are considered ONLY when explicitly opted in via `allow_approximate=True`
    # or `plan["meta"]["allow_approximate"] = True` (explicit opt-in, default off).
    eff_allow_approx = bool(allow_approximate) or bool((p_use.get("meta") or {}).get("allow_approximate", False))
    if (pick_variants or best_exact) and kidx:
        for g in groups:
            gk = g["kernel"]
            if gk == "children" or gk not in _bc.PRIMARY:
                continue
            g_devs = tuple(d for d in avail_devs if d != "cuda") if _zoom_cpu_only(g) else avail_devs
            g_approx = False
            if eff_allow_approx:
                if gk == "spectra":
                    sp_doc = specs_by_id.get(g.get("provider")) or {}
                    g_approx = (sp_doc.get("emit", "power") == "power")
                elif gk in ("INCOH_DIRECT", "INCOH_TREE", "MAXPLUS_TRACK") and g.get("stage") is not None:
                    st_k0 = int(g["stage"])
                    if 0 <= st_k0 < len(stages_list):
                        sp_doc = specs_by_id.get(stages_list[st_k0].get("spectra")) or {}
                        g_approx = (sp_doc.get("emit", "power") == "power")
            cands = list(_bv.candidates(g, g_devs, allow_approximate=g_approx)) if g_devs else []
            for v in _bv.exact_class(gk, g["variant"]):
                for d in g_devs:
                    tup = (v, _bc.DEFAULT_IMPL, d)
                    if tup not in cands:
                        cands.append(tup)
            cur_ns, _, _ = _lookup_kernel_ns(kidx, g, scalar_table=tab)
            best = None
            for v, i, d in cands:
                if (v, i, d) == (g["variant"], g["impl"], g["device"]):
                    continue
                cg = {
                    "kernel": gk, "variant": v, "impl": i, "device": d,
                    "shape": g["shape"], "units": g["units"],
                    "id": _bc.shape_id(gk, v, g["shape"], i, d),
                }
                c_ns, _, _ = _lookup_kernel_ns(kidx, cg, scalar_table=None, strict_impl=True)
                if c_ns is not None and (best is None or c_ns < best[0]):
                    best = (float(c_ns), v, i, d)
            use_best = bool(best and (cur_ns is None or best[0] < cur_ns * (1.0 - 1e-9)))
            promote_dev_only = (
                pick_variants
                and (not use_best)
                and g["device"] != _bc.DEFAULT_DEVICE
                and g["impl"] == _bc.DEFAULT_IMPL
                and cur_ns is not None
            )
            strip_cuda_zoom = (
                pick_variants
                and (not use_best)
                and _zoom_cpu_only(g)
                and (
                    (gk == "COH_DIRECT" and g.get("stage") is not None and (
                        str(stages_list[int(g["stage"])].get("combine", {}).get("impl", "")).startswith("cuda_")
                        or meta_dev.get(str(int(g["stage"]))) == "cuda"
                    ))
                    or (gk == "spectra" and g.get("provider") is not None and (
                        str((specs_by_id.get(g["provider"]) or {}).get("impl", "")).startswith("cuda_")
                        or meta_dev.get(f"spectra:{g['provider']}") == "cuda"
                    ))
                )
            )
            if use_best or promote_dev_only or strip_cuda_zoom:
                if use_best:
                    bv_ns, bv_v, bv_i, bv_d = best
                else:
                    bv_ns, bv_v, bv_i, bv_d = float(cur_ns), g["variant"], g["impl"], g["device"]
                old_v = g["variant"]
                g["variant"], g["impl"], g["device"] = bv_v, bv_i, bv_d
                g["id"] = _bc.shape_id(gk, bv_v, g["shape"], bv_i, bv_d)
                if pick_variants:
                    if p_use is plan_doc:
                        p_use = copy.deepcopy(plan_doc)
                    emit_i = _emit_device_impl(gk, bv_v, bv_i, bv_d)
                    if gk == "pass":
                        p_use["prep"]["resampler"]["kind"] = bv_v
                        if emit_i != _bc.DEFAULT_IMPL:
                            if _impls.impl_id("pass", bv_v, emit_i) is not None:
                                p_use["prep"]["resampler"]["impl"] = emit_i
                            else:
                                p_use.setdefault("meta", {}).setdefault("impl", {})["pass"] = emit_i
                        else:
                            p_use["prep"]["resampler"].pop("impl", None)
                        if bv_d != _bc.DEFAULT_DEVICE:
                            p_use.setdefault("meta", {}).setdefault("device", {})["pass"] = bv_d
                        elif isinstance((p_use.get("meta") or {}).get("device"), dict):
                            p_use["meta"]["device"].pop("pass", None)
                        choice["pass"] = {"variant": bv_v, "impl": emit_i, "device": bv_d, "ns": bv_ns, "was": old_v}
                    elif gk == "spectra":
                        prov_id = g.get("provider")
                        for sp in p_use.get("spectra", []):
                            if sp.get("id") == prov_id:
                                sp["kind"] = bv_v
                                if emit_i != _bc.DEFAULT_IMPL:
                                    if _impls.impl_id("spectra", bv_v, emit_i) is not None:
                                        sp["impl"] = emit_i
                                    else:
                                        p_use.setdefault("meta", {}).setdefault("impl", {})[f"spectra:{prov_id}"] = emit_i
                                    if str(emit_i).endswith("_fp16") and sp.get("emit", "power") == "power":
                                        sp["storage"] = "f16c"
                                else:
                                    sp.pop("impl", None)
                                break
                        if bv_d != _bc.DEFAULT_DEVICE:
                            p_use.setdefault("meta", {}).setdefault("device", {})[f"spectra:{prov_id}"] = bv_d
                        elif isinstance((p_use.get("meta") or {}).get("device"), dict):
                            p_use["meta"]["device"].pop(f"spectra:{prov_id}", None)
                        choice[f"spectra:{prov_id}"] = {
                            "variant": bv_v, "impl": emit_i, "device": bv_d, "ns": bv_ns, "was": old_v,
                        }
                    elif g.get("stage") is not None:
                        st_k = int(g["stage"])
                        st = p_use["stages"][st_k]
                        st["combine"]["variant"] = bv_v
                        if emit_i != _bc.DEFAULT_IMPL:
                            if _impls.impl_id(st["combine"]["kind"], bv_v, emit_i) is not None:
                                st["combine"]["impl"] = emit_i
                            else:
                                p_use.setdefault("meta", {}).setdefault("impl", {})[str(st_k)] = emit_i
                        else:
                            st["combine"].pop("impl", None)
                        if bv_d != _bc.DEFAULT_DEVICE:
                            p_use.setdefault("meta", {}).setdefault("device", {})[str(st_k)] = bv_d
                        elif isinstance((p_use.get("meta") or {}).get("device"), dict):
                            p_use["meta"]["device"].pop(str(st_k), None)
                        choice[st_k] = {"variant": bv_v, "impl": emit_i, "device": bv_d, "ns": bv_ns, "was": old_v}
    tot_s = 0.0
    pass_s = 0.0
    fam = {f: 0.0 for f in _bc.FAMILIES}
    missing = []
    for g in groups:
        ns, unit, how = _lookup_kernel_ns(kidx, g, scalar_table=tab)
        if ns is None:
            missing.append(g["id"])
            continue
        n = float(g["units"].get(unit, 0.0))
        s = n * ns * 1e-9
        tot_s += s
        if g["kernel"] == "pass":
            pass_s += s
        fk = _bc.family(g["kernel"])
        fam[fk] = fam.get(fk, 0.0) + s

    scale8 = max(1.0, float(meta["scale8"]))
    ref_score = max(1e-9, float(meta["ref_score"]))
    if want_thr == 8 and used_thr == 8:
        wall_8t_raw = tot_s
        # Also get 1-thread core_s if available
        kidx1, _ = kernels_index(tab, threads=1, device=None)
        if kidx1 and kidx1 is not kidx:
            c1 = 0.0
            for g in groups:
                ns1, u1, _ = _lookup_kernel_ns(kidx1, g, scalar_table=tab)
                if ns1 is not None:
                    c1 += float(g["units"].get(u1, 0.0)) * ns1 * 1e-9
            core_s_raw = c1 if c1 > 0 else tot_s * scale8
        else:
            core_s_raw = tot_s * scale8
    else:
        core_s_raw = tot_s
        wall_8t_raw = core_s_raw / scale8

    # PRICE-WM production rows (price_rows.py): list / children / select / de-dup / shared-stage terms measured on
    # production slices replace the probe prices of those groups (opt-in: the table carries "price_rows")
    rows_info = None
    use_rows = bool(tab.get("price_rows")) and not (want_thr == 8 and used_thr == 8)
    if use_rows and tab.get("rows_scope", "all") != "all":
        from . import price_rows as _pr
        use_rows = _pr.rows_apply(p_use, tab["rows_scope"])
    if use_rows:
        from . import price_rows as _pr
        rw = _pr.plan_cost(p_use, tab, tab["price_rows"], allow_shared=bool(tab.get("allow_shared", False)),
                           count_mode=tab.get("count_mode", "countfix"), layout=tab.get("data_layout"))
        rows_info = {"core_s_probe": core_s_raw, "fingerprint": rw.get("rows_fingerprint"), "shared": rw["shared"],
                     "per_stage": [{"k": x["k"], "key": x["key"], "s": x["s"], "templates": x["templates"]}
                                   for x in rw["per_stage"]]}
        core_s_raw = rw["core_s_raw"]
        pass_s = rw["pass_s"]
        wall_8t_raw = core_s_raw / scale8

    has_b = any("b" in u for u in tab.get("units", {}).values())
    c_b = cost(counted, tab, key="b") if has_b else None
    b_incl_val = float(c_b["incl"]) if c_b is not None else core_s_raw * table_b_per_ns(tab) * 1e9
    b_excl_val = float(c_b["excl"]) if c_b is not None else max(0.0, core_s_raw - pass_s) * table_b_per_ns(tab) * 1e9
    cons = check_b_time_consistency(b_incl_val, core_s_raw, tab)
    return {
        "core_s_raw": core_s_raw,
        "core_s_norm": core_s_raw * ref_score,
        "core_excl_s_raw": max(0.0, core_s_raw - pass_s),
        "core_pass_s_raw": pass_s,
        "wall_8t_s_raw": wall_8t_raw,
        "wall_8t_s_norm": wall_8t_raw * ref_score,
        "b_incl": b_incl_val,
        "b_excl": b_excl_val,
        "scale8": scale8,
        "ref_cpu": REFERENCE_CPU,
        "ref_score": ref_score,
        "ns_source": "kernels",
        "device": dev,
        "families": fam,
        "missing": missing,
        "b_time_consistency": cons,
        "est": est,
        "plan": p_use,
        "variant_choice": choice,
        "pricing_mode": "kernels+rows" if rows_info else "kernels",
        "price_rows": rows_info,
    }


def attach_price_rows(table, rows, allow_shared=False, data_layout=None, count_mode="countfix", rows_scope="all"):
    """A copy of a kernels price table that carries PRICE-WM production rows (path or vernier-price-rows/1 doc);
    plan_wall_cost then prices list / children / select / de-dup (and, with allow_shared, the shared-children option)
    from the rows. The rows' fingerprint goes into the table name so caches keyed by name stay apart.
    count_mode "countfix" (default) prices the calibrated cost-model counts of price_counts; "pricewm" the legacy
    counts. data_layout (gap_law layout: per-detector SFT start times) makes the counts data-aware on gapped data
    (power stages without adapt_dof: null law chi2(d_act)); None = gap-free counts.
    rows_scope "all" (default) prices every plan with the rows; "sc_bcc" only the SC-BCC family
    (price_rows.rows_apply: stage-0 INCOH_DIRECT bcc on A3*, fstat_seg providers), where the rows are validated against
    measured whole-design costs; other plans keep the probe price."""
    from . import price_rows as _pr
    if rows_scope not in ROWS_SCOPES:
        raise ValueError(f"rows_scope must be one of {ROWS_SCOPES}, got {rows_scope!r}")
    tab = dict(table if (isinstance(table, dict) and table.get("schema") == "vernier-prices/1") else resolve_table(table))
    doc = _pr.load(rows) if not isinstance(rows, dict) else rows
    tab["price_rows"] = doc
    tab["allow_shared"] = bool(allow_shared)
    tab["count_mode"] = str(count_mode)
    if rows_scope != "all":
        tab["rows_scope"] = rows_scope
    lay_tag = ""
    if data_layout:
        from . import gap_law as _gl
        tab["data_layout"] = data_layout
        try:
            lay_tag = ":lay:" + _gl.layout_sha256(data_layout)[:12]
        except Exception:  # noqa: BLE001
            lay_tag = ":lay"
    tab["name"] = (f"{tab.get('name', 'table')}+rows:{doc.get('fingerprint', '?')}" + (":shared" if allow_shared else "")
                   + (f":{count_mode}" if count_mode != "countfix" else "") + lay_tag
                   + (f":{rows_scope}" if rows_scope != "all" else ""))
    return tab


def table_metadata(table):
    """Extract architecture fingerprint, reference CPU score, and 8-thread scaling from a price table."""
    tab = table if (isinstance(table, dict) and table.get("schema") == "vernier-prices/1") else resolve_table(table)
    host_info = parse_host_fingerprint(tab.get("host", ""))
    src = str(tab.get("source", ""))
    meta = {
        "name": tab["name"],
        "kind": tab["kind"],
        "host": tab.get("host", ""),
        "fingerprint_id": host_info.get("fingerprint_id"),
        "cpu_model": host_info.get("cpu_model") or (REFERENCE_CPU if tab["kind"] == "paper" else "unknown"),
        "cores": host_info.get("cores"),
        "memory_gib": host_info.get("memory_gib"),
        "ref_cpu": REFERENCE_CPU,
        "ref_score": 1.0,
        "scale8": float(REFERENCE_BASELINE["default_scale8"]),
        "ns_source": "measured" if table_has_ns(tab) else "b_proxy",
    }
    m_rs = re.search(r"ref_score=([0-9.eE+-]+)", src)
    if m_rs:
        try:
            meta["ref_score"] = float(m_rs.group(1))
        except ValueError:
            pass
    m_s8 = re.search(r"scale8=([0-9.eE+-]+)", src)
    if m_s8:
        try:
            meta["scale8"] = max(1.0, float(m_s8.group(1)))
        except ValueError:
            pass
    return meta


def table_b_per_ns(table):
    """Return the nominal b-ops per nanosecond rate for `table` (median of paired b/ns units, or baseline)."""
    ratios = []
    for u in table.get("units", {}).values():
        if u.get("b", 0.0) > 0 and u.get("ns", 0.0) > 0:
            ratios.append(float(u["b"]) / float(u["ns"]))
    for row in table.get("fft", []):
        if row.get("b_per_nlog2n", 0.0) > 0 and row.get("ns_per_nlog2n", 0.0) > 0:
            ratios.append(float(row["b_per_nlog2n"]) / float(row["ns_per_nlog2n"]))
    if ratios:
        ratios.sort()
        return ratios[len(ratios) // 2]
    meta = table_metadata(table) if table else {}
    return float(REFERENCE_BASELINE["b_per_ns_ref"]) * float(meta.get("ref_score", 1.0))


def normalise_time_s(raw_s, ref_score):
    """Normalise a raw wall-clock duration (seconds) to the reference CPU (AMD EPYC 7B12).

    `ref_score` is relative speed vs EPYC 7B12 (>1 faster, <1 slower), so equivalent EPYC 7B12 time is
    `raw_s * ref_score`. Returns both raw and normalised seconds.
    """
    r = float(raw_s)
    s = max(1e-9, float(ref_score))
    return {
        "raw_s": r,
        "norm_s": r * s,
        "ref_cpu": REFERENCE_CPU,
        "ref_score": s,
    }


def check_b_time_consistency(cost_b, core_s, table=None, ratio_limit=B_TIME_DISAGREEMENT_THRESHOLD):
    """Consistency check between RAM-model `b` operation count and measured single-thread wall time `core_s`.

    Flags any design where the implied `b/ns` deviates from the table's expected `b/ns` by more than
    `ratio_limit` (default 2.0x).
    """
    b_val = float(cost_b)
    t_s = float(core_s)
    expected = table_b_per_ns(table) if table is not None else float(REFERENCE_BASELINE["b_per_ns_ref"])
    if b_val <= 0.0 or t_s <= 0.0 or expected <= 0.0:
        return {
            "consistent": True,
            "flagged": False,
            "ratio": 1.0,
            "implied_b_per_ns": None,
            "expected_b_per_ns": round(expected, 6),
            "threshold": float(ratio_limit),
            "note": "insufficient positive cost or time to check",
        }
    implied = b_val / (t_s * 1e9)
    ratio = max(implied / expected, expected / implied)
    flagged = ratio > float(ratio_limit)
    note = (
        f"FLAGGED: b and wall-clock time disagree by {ratio:.2f}x (> {ratio_limit:.1f}x); "
        f"implied {implied:.3f} b/ns vs expected {expected:.3f} b/ns"
        if flagged
        else f"ok: {ratio:.2f}x (implied {implied:.3f} b/ns vs expected {expected:.3f} b/ns)"
    )
    return {
        "consistent": not flagged,
        "flagged": flagged,
        "ratio": round(ratio, 4),
        "implied_b_per_ns": round(implied, 6),
        "expected_b_per_ns": round(expected, 6),
        "threshold": float(ratio_limit),
        "note": note,
    }


def wall_cost(counted, table):
    """Compute single-thread core-seconds, 8-thread wall seconds (raw & EPYC-7B12-normalised),
    RAM-model `b` cost alongside, and the >2x `b`-vs-time consistency check."""
    tab = resolve_table(table)
    meta = table_metadata(tab)
    has_ns = table_has_ns(tab)
    has_b = any("b" in u for u in tab.get("units", {}).values())

    c_b = cost(counted, tab, key="b") if has_b else None
    if has_ns:
        c_ns = cost(counted, tab, key="ns")
        core_s_raw = float(c_ns["incl"]) * 1e-9
        core_excl_raw = float(c_ns["excl"]) * 1e-9
        core_pass_raw = float(c_ns["pass"]) * 1e-9
        missing_ns = list(c_ns["missing"])
    else:
        b_per_ns = float(REFERENCE_BASELINE["b_per_ns_ref"]) * float(meta["ref_score"])
        b_incl = float(c_b["incl"]) if c_b else 0.0
        b_excl = float(c_b["excl"]) if c_b else 0.0
        b_pass = float(c_b["pass"]) if c_b else 0.0
        core_s_raw = b_incl / (b_per_ns * 1e9)
        core_excl_raw = b_excl / (b_per_ns * 1e9)
        core_pass_raw = b_pass / (b_per_ns * 1e9)
        missing_ns = list(c_b["missing"]) if c_b else []

    scale8 = max(1.0, float(meta["scale8"]))
    ref_score = max(1e-9, float(meta["ref_score"]))
    wall_8t_raw = core_s_raw / scale8
    b_incl_val = float(c_b["incl"]) if c_b is not None else core_s_raw * table_b_per_ns(tab) * 1e9
    b_excl_val = float(c_b["excl"]) if c_b is not None else core_excl_raw * table_b_per_ns(tab) * 1e9

    cons = check_b_time_consistency(b_incl_val, core_s_raw, tab)
    return {
        "core_s_raw": core_s_raw,
        "core_s_norm": core_s_raw * ref_score,
        "core_excl_s_raw": core_excl_raw,
        "core_pass_s_raw": core_pass_raw,
        "wall_8t_s_raw": wall_8t_raw,
        "wall_8t_s_norm": wall_8t_raw * ref_score,
        "b_incl": b_incl_val,
        "b_excl": b_excl_val,
        "scale8": scale8,
        "ref_cpu": REFERENCE_CPU,
        "ref_score": ref_score,
        "ns_source": "measured" if has_ns else "b_proxy",
        "missing": missing_ns,
        "b_time_consistency": cons,
    }


_REF_BENCH_C_SRC = r"""
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef __AVX2__
#include <immintrin.h>
#endif
#ifdef VN_HAVE_FFTW
#include <fftw3.h>
#endif

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median(double *v, int n) {
    qsort(v, (size_t)n, sizeof(double), cmp_double);
    return (n & 1) ? v[n / 2] : 0.5 * (v[n / 2 - 1] + v[n / 2]);
}

static volatile float g_sink = 0.0f;

static void *xaligned_alloc64(size_t n) {
    size_t sz = (n + 63u) & ~(size_t)63u;
    if (sz == 0) sz = 64u;
    void *p = NULL;
    if (posix_memalign(&p, 64, sz) != 0 || !p) {
        fprintf(stderr, "xaligned_alloc64 failed (%zu bytes)\n", sz);
        exit(1);
    }
    return p;
}

static double bench_avx2_sliding_sum(int reps, const char **isa_out) {
    const int M = 64, B = 65536;
    float *spec = (float *)xaligned_alloc64((size_t)M * (size_t)B * sizeof(float));
    float *acc = (float *)xaligned_alloc64((size_t)B * sizeof(float));
    int off[64];
    for (int i = 0; i < M * B; i++) spec[i] = 1.0f + 0.001f * (float)(i & 255);
    for (int m = 0; m < M; m++) off[m] = (m * 7) & 63;
    int n = (B - 64) & ~7;
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 4;
#ifdef __AVX2__
    *isa_out = "avx2";
#else
    *isa_out = "scalar";
#endif
    memset(acc, 0, (size_t)B * sizeof(float));
    for (int m = 0; m < M; m++) {
        const float *row = spec + (size_t)m * B + off[m];
        for (int k = 0; k < n; k++) acc[k] += row[k];
    }
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            memset(acc, 0, (size_t)B * sizeof(float));
            for (int m = 0; m < M; m++) {
                const float *row = spec + (size_t)m * B + off[m];
#ifdef __AVX2__
                for (int k = 0; k < n; k += 8) {
                    __m256 a = _mm256_load_ps(acc + k);
                    __m256 b = _mm256_loadu_ps(row + k);
                    _mm256_store_ps(acc + k, _mm256_add_ps(a, b));
                }
#else
                for (int k = 0; k < n; k++) acc[k] += row[k];
#endif
            }
            g_sink += acc[r & 63];
        }
        times[t] = (now_ns() - t0) / ((double)inner * (double)M * (double)n);
    }
    free(spec); free(acc);
    return median(times, ntrials);
}

static double bench_membw_copy(int reps) {
    const size_t bytes = (size_t)32 * 1024 * 1024;
    uint8_t *src = (uint8_t *)xaligned_alloc64(bytes);
    uint8_t *dst = (uint8_t *)xaligned_alloc64(bytes);
    for (size_t i = 0; i < bytes; i += 4096) { src[i] = (uint8_t)(i & 0xff); dst[i] = 0; }
    memcpy(dst, src, bytes);
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        memcpy(dst, src, bytes);
        double dt_s = (now_ns() - t0) * 1e-9;
        g_sink += (float)dst[(t * 4096) & (bytes - 1)];
        times[t] = (2.0 * (double)bytes) / (dt_s * 1e9);
    }
    free(src); free(dst);
    return median(times, ntrials);
}

static double bench_fftw_2p20(int reps, int measure) {
#ifdef VN_HAVE_FFTW
    const int N = 1 << 20;
    fftwf_complex *buf = (fftwf_complex *)fftwf_malloc((size_t)N * sizeof(fftwf_complex));
    if (!buf) return -1.0;
    for (int i = 0; i < N; i++) { buf[i][0] = 0.01f * (float)(i & 31); buf[i][1] = -0.01f * (float)((i + 7) & 31); }
    unsigned flags = measure ? FFTW_MEASURE : FFTW_ESTIMATE;
    fftwf_plan plan = fftwf_plan_dft_1d(N, buf, buf, FFTW_FORWARD, flags);
    if (!plan) { fftwf_free(buf); return -1.0; }
    fftwf_execute(plan);
    double times[11];
    int ntrials = reps < 11 ? reps : 11;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        fftwf_execute(plan);
        double dt_ns = now_ns() - t0;
        times[t] = dt_ns / ((double)N * 20.0);
    }
    g_sink += buf[0][0];
    fftwf_destroy_plan(plan);
    fftwf_free(buf);
    return median(times, ntrials);
#else
    (void)reps; (void)measure;
    return -1.0;
#endif
}

int main(int argc, char **argv) {
    int quick = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--full") == 0) quick = 0;
    }
    int reps = quick ? 5 : 9;
    const char *isa = "scalar";
    double sum_ns = bench_avx2_sliding_sum(reps, &isa);
    double bw_gbs = bench_membw_copy(reps);
    double fft_ns = bench_fftw_2p20(quick ? 3 : 7, quick ? 0 : 1);
    printf("{\"fftw_c2c_2p20_ns_per_nlog2n\": %.6f, \"avx2_sliding_sum_ns_per_term\": %.6f, "
           "\"avx2_sliding_sum_isa\": \"%s\", \"membw_copy_gb_s\": %.6f}\n",
           fft_ns, sum_ns, isa, bw_gbs);
    return 0;
}
"""


def reference_microbenchmark(quick=False):
    """Run the fixed 3-kernel reference micro-benchmark (FFTW fp32 2^20 c2c, AVX2 sliding-sum,
    memory-bandwidth copy) and return raw metrics + composite reference_score vs AMD EPYC 7B12."""
    cc = shutil.which(os.environ.get("CC", "gcc")) or shutil.which("cc")
    if not cc:
        raise RuntimeError("reference_microbenchmark requires a C compiler (gcc/cc) on PATH")
    fftw_cflags, fftw_libs = _detect_fftw_flags()
    with tempfile.TemporaryDirectory(prefix="vernier_refb_") as td:
        src = Path(td) / "refbench.c"
        exe = Path(td) / "refbench"
        src.write_text(_REF_BENCH_C_SRC)
        cflags = ["-O3", "-std=c17"]
        cpuinfo = _read_text_quiet("/proc/cpuinfo")
        if "avx2" in cpuinfo and "fma" in cpuinfo:
            cflags += ["-mavx2", "-mfma"]
        cmd_cc = [cc, *cflags, *fftw_cflags, str(src), "-o", str(exe), *fftw_libs, "-lm"]
        res_cc = subprocess.run(cmd_cc, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False)
        if res_cc.returncode != 0:
            cmd_cc = [cc, "-O3", "-std=c17", str(src), "-o", str(exe), "-lm"]
            subprocess.run(cmd_cc, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        run_cmd = [str(exe)] + ([] if quick else ["--full"])
        res = subprocess.run(run_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True)
        raw = json.loads(res.stdout)

    ref = REFERENCE_BASELINE
    fft_ns = float(raw["fftw_c2c_2p20_ns_per_nlog2n"])
    sum_ns = float(raw["avx2_sliding_sum_ns_per_term"])
    bw_gbs = float(raw["membw_copy_gb_s"])

    ratios = {}
    if fft_ns > 0:
        ratios["fftw_c2c_2p20"] = ref["fftw_c2c_2p20_ns_per_nlog2n"] / fft_ns
    if sum_ns > 0:
        ratios["avx2_sliding_sum"] = ref["avx2_sliding_sum_ns_per_term"] / sum_ns
    if bw_gbs > 0:
        ratios["membw_copy"] = bw_gbs / ref["membw_copy_gb_s"]

    vals = list(ratios.values())
    ref_score = math.exp(sum(math.log(max(1e-9, v)) for v in vals) / len(vals)) if vals else 1.0
    fft_time_s = (fft_ns * (1 << 20) * 20.0 * 1e-9) if fft_ns > 0 else None

    return {
        "reference_cpu": REFERENCE_CPU,
        "reference_score": round(ref_score, 6),
        "fftw_c2c_2p20": {
            "ns_per_nlog2n": round(fft_ns, 6) if fft_ns > 0 else None,
            "time_s_raw": round(fft_time_s, 6) if fft_time_s is not None else None,
            "time_s_norm": round(fft_time_s * ref_score, 6) if fft_time_s is not None else None,
            "speed_ratio": round(ratios["fftw_c2c_2p20"], 6) if "fftw_c2c_2p20" in ratios else None,
        },
        "avx2_sliding_sum": {
            "ns_per_term": round(sum_ns, 6),
            "isa": raw.get("avx2_sliding_sum_isa", "scalar"),
            "speed_ratio": round(ratios.get("avx2_sliding_sum", 1.0), 6),
        },
        "membw_copy": {
            "gb_per_s": round(bw_gbs, 4),
            "speed_ratio": round(ratios.get("membw_copy", 1.0), 6),
        },
        "quick": bool(quick),
    }


def session_start_check(state_path=None, quick=False):
    """Record machine fingerprint + fixed reference micro-benchmark at session start.

    If `state_path` already exists (e.g. after a VM restart), compares the new fingerprint against
    the previously recorded one and sets `cpu_changed=True` with concrete `change_reasons`.
    """
    fp = machine_fingerprint()
    bench = reference_microbenchmark(quick=quick)
    prev_fp = None
    if state_path is not None and Path(state_path).is_file():
        try:
            prev_doc = json.loads(Path(state_path).read_text())
            prev_fp = prev_doc.get("fingerprint", prev_doc)
        except Exception:
            prev_fp = None
    cmp_res = compare_fingerprints(prev_fp, fp) if prev_fp is not None else {
        "changed": False, "reasons": [], "prev_id": None, "curr_id": fp["fingerprint_id"],
        "prev_cpu": None, "curr_cpu": fp["cpu_model"],
    }
    record = {
        "timestamp": datetime.datetime.now(datetime.timezone.utc).isoformat().replace("+00:00", "Z"),
        "fingerprint": fp,
        "benchmark": bench,
        "reference_cpu": REFERENCE_CPU,
        "reference_score": bench["reference_score"],
        "cpu_changed": bool(cmp_res["changed"]),
        "change_reasons": list(cmp_res["reasons"]),
        "previous_fingerprint_id": cmp_res["prev_id"],
    }
    if state_path is not None:
        sp = Path(state_path)
        sp.parent.mkdir(parents=True, exist_ok=True)
        sp.write_text(json.dumps(record, indent=1) + "\n")
    return record


# ---------------------------------------------------------------------------
# Host calibration microbenchmark (vernier calibrate)
# ---------------------------------------------------------------------------

_CALIB_C_SRC = r"""
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#ifdef VN_HAVE_FFTW
#include <fftw3.h>
#endif

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median(double *v, int n) {
    qsort(v, (size_t)n, sizeof(double), cmp_double);
    return (n & 1) ? v[n / 2] : 0.5 * (v[n / 2 - 1] + v[n / 2]);
}

static volatile float g_sink = 0.0f;

static void *xaligned_alloc64(size_t n) {
    size_t sz = (n + 63u) & ~(size_t)63u;
    if (sz == 0) sz = 64u;
    void *p = NULL;
    if (posix_memalign(&p, 64, sz) != 0 || !p) {
        fprintf(stderr, "xaligned_alloc64 failed (%zu bytes)\n", sz);
        exit(1);
    }
    return p;
}

static double bench_sum_term(int reps) {
    const int M = 64, B = 4096;
    float *spec = (float *)xaligned_alloc64((size_t)M * B * sizeof(float));
    float *acc = (float *)xaligned_alloc64((size_t)B * sizeof(float));
    int *off = (int *)malloc((size_t)M * sizeof(int));
    for (int i = 0; i < M * B; i++) spec[i] = 1.0f + 0.001f * (i & 255);
    for (int m = 0; m < M; m++) off[m] = (m * 3) & 63;
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 16;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            memset(acc, 0, (size_t)B * sizeof(float));
            for (int m = 0; m < M; m++) {
                const float *row = spec + (size_t)m * B + off[m];
                int n = B - 64;
                for (int k = 0; k < n; k++) acc[k] += row[k];
            }
            g_sink += acc[r & 63];
        }
        times[t] = (now_ns() - t0) / ((double)inner * M * (B - 64));
    }
    free(spec); free(acc); free(off);
    return median(times, ntrials);
}

static double bench_tree_node(int reps) {
    const int B = 16384, L = 6;
    float *a = (float *)xaligned_alloc64((size_t)B * sizeof(float));
    float *b = (float *)xaligned_alloc64((size_t)B * sizeof(float));
    float *out = (float *)xaligned_alloc64((size_t)B * sizeof(float));
    for (int i = 0; i < B; i++) { a[i] = 0.5f + 1e-4f * i; b[i] = 0.25f + 1e-4f * i; }
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 64;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            for (int lv = 0; lv < L; lv++) {
                int sh = lv + 1;
                for (int i = 0; i < B - 8; i++) out[i] = a[i] + b[i + sh];
                float *tmp = a; a = out; out = tmp;
            }
            g_sink += a[r & 63];
        }
        times[t] = (now_ns() - t0) / ((double)inner * L * (B - 8));
    }
    free(a); free(b); free(out);
    return median(times, ntrials);
}

static double bench_sc_tap(int reps) {
    const int N = 32768, R = 2, NTAP = 2 * R + 1;
    float *xr = (float *)xaligned_alloc64((size_t)(N + 8) * sizeof(float));
    float *xi = (float *)xaligned_alloc64((size_t)(N + 8) * sizeof(float));
    float *yr = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *yi = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float wr[5] = {0.1f, 0.2f, 0.4f, 0.2f, 0.1f};
    float wi[5] = {-0.05f, 0.08f, 0.0f, 0.08f, -0.05f};
    for (int i = 0; i < N + 8; i++) { xr[i] = sinf(0.01f * i); xi[i] = cosf(0.01f * i); }
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 32;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            for (int k = 0; k < N; k++) {
                float sr = 0.0f, si = 0.0f;
                for (int j = 0; j < NTAP; j++) {
                    float a = xr[k + j], b = xi[k + j];
                    sr += wr[j] * a - wi[j] * b;
                    si += wr[j] * b + wi[j] * a;
                }
                yr[k] = sr; yi[k] = si;
            }
            g_sink += yr[r & 63] + yi[r & 63];
        }
        times[t] = (now_ns() - t0) / ((double)inner * N * NTAP);
    }
    free(xr); free(xi); free(yr); free(yi);
    return median(times, ntrials);
}

static double bench_demod_sample(int reps) {
    const int N = 32768;
    float *xr = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *xi = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *yr = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *yi = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    for (int i = 0; i < N; i++) { xr[i] = 0.5f; xi[i] = -0.3f; }
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 16;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            float c = 1.0f, s = 0.0f, dc = 0.99999f, ds = 0.004472f;
            float ddc = 0.999999f, dds = 0.001414f;
            for (int k = 0; k < N; k++) {
                yr[k] = xr[k] * c - xi[k] * s;
                yi[k] = xr[k] * s + xi[k] * c;
                float nc = c * dc - s * ds;
                float ns = c * ds + s * dc;
                c = nc; s = ns;
                float ndc = dc * ddc - ds * dds;
                float nds = dc * dds + ds * ddc;
                dc = ndc; ds = nds;
            }
            g_sink += yr[N - 1] + yi[N - 1];
        }
        times[t] = (now_ns() - t0) / ((double)inner * N);
    }
    free(xr); free(xi); free(yr); free(yi);
    return median(times, ntrials);
}

static double bench_fstat_bin(int reps) {
    const int N = 32768;
    float *ar = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *ai = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *br = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *bi = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *out = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    for (int i = 0; i < N; i++) { ar[i] = 0.3f; ai[i] = 0.4f; br[i] = -0.2f; bi[i] = 0.5f; }
    const float A = 0.45f, B = 0.55f, C = 0.05f, invD = 4.0f / (A * B - C * C);
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 64;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            for (int k = 0; k < N; k++) {
                float p1 = ar[k] * ar[k] + ai[k] * ai[k];
                float p2 = br[k] * br[k] + bi[k] * bi[k];
                float cr = ar[k] * br[k] + ai[k] * bi[k];
                out[k] = invD * (B * p1 + A * p2 - 2.0f * C * cr);
            }
            g_sink += out[r & 63];
        }
        times[t] = (now_ns() - t0) / ((double)inner * N);
    }
    free(ar); free(ai); free(br); free(bi); free(out);
    return median(times, ntrials);
}

static double bench_child_term(int reps) {
    const int NSEG = 128, NCH = 256;
    float *fr = (float *)xaligned_alloc64((size_t)NSEG * 4 * sizeof(float));
    for (int i = 0; i < NSEG * 4; i++) fr[i] = 0.1f * (i & 15);
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 16;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            float acc = 0.0f;
            for (int c = 0; c < NCH; c++) {
                float sr1 = 0, si1 = 0, sr2 = 0, si2 = 0;
                float pr = 1.0f, pi = 0.0f, dpr = 0.998f, dpi = 0.063f;
                for (int g = 0; g < NSEG; g++) {
                    const float *v = fr + 4 * g;
                    sr1 += v[0] * pr - v[1] * pi;
                    si1 += v[0] * pi + v[1] * pr;
                    sr2 += v[2] * pr - v[3] * pi;
                    si2 += v[2] * pi + v[3] * pr;
                    float npr = pr * dpr - pi * dpi;
                    float npi = pr * dpi + pi * dpr;
                    pr = npr; pi = npi;
                }
                acc += sr1 * sr1 + si1 * si1 + sr2 * sr2 + si2 * si2;
            }
            g_sink += acc;
        }
        times[t] = (now_ns() - t0) / ((double)inner * NCH * NSEG);
    }
    free(fr);
    return median(times, ntrials);
}

static double bench_maxplus_cell(int reps) {
    const int N = 16384, NSEG = 16;
    float *v = (float *)xaligned_alloc64((size_t)(N + 4) * sizeof(float));
    float *p = (float *)xaligned_alloc64((size_t)(N + 4) * sizeof(float));
    float *w = (float *)xaligned_alloc64((size_t)(N + 4) * sizeof(float));
    for (int i = 0; i < N + 4; i++) { v[i] = 1.0f; p[i] = 0.5f + 0.01f * (i & 31); }
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 16;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            for (int g = 0; g < NSEG; g++) {
                for (int i = 1; i <= N; i++) {
                    float m = v[i - 1] > v[i] ? v[i - 1] : v[i];
                    if (v[i + 1] > m) m = v[i + 1];
                    w[i] = m + p[i];
                }
                float *tmp = v; v = w; w = tmp;
            }
            g_sink += v[10];
        }
        times[t] = (now_ns() - t0) / ((double)inner * NSEG * N);
    }
    free(v); free(p); free(w);
    return median(times, ntrials);
}

static double bench_child_enum(int reps) {
    const int N = 32768;
    int32_t *out = (int32_t *)malloc((size_t)N * 3 * sizeof(int32_t));
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 32;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            int cnt = 0;
            for (int i = 0; i < N; i++) {
                float x = (float)(i & 31) * 0.05f - 0.8f;
                float y = (float)((i >> 5) & 31) * 0.05f - 0.8f;
                float z = (float)((i >> 10) & 31) * 0.05f - 0.8f;
                if (x * x + y * y + z * z <= 2.5f) {
                    out[3 * cnt] = i & 31;
                    out[3 * cnt + 1] = (i >> 5) & 31;
                    out[3 * cnt + 2] = (i >> 10) & 31;
                    cnt++;
                }
            }
            g_sink += (float)cnt;
        }
        times[t] = (now_ns() - t0) / ((double)inner * N);
    }
    free(out);
    return median(times, ntrials);
}

static double bench_resample_out(int reps) {
    const int N = 16384, TAPS = 12;
    float *xr = (float *)xaligned_alloc64((size_t)(N + 32) * sizeof(float));
    float *xi = (float *)xaligned_alloc64((size_t)(N + 32) * sizeof(float));
    float *yr = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float *yi = (float *)xaligned_alloc64((size_t)N * sizeof(float));
    float w[12] = {-0.01f, 0.03f, -0.06f, 0.12f, -0.25f, 0.85f, 0.25f, -0.10f, 0.05f, -0.02f, 0.01f, -0.005f};
    for (int i = 0; i < N + 32; i++) { xr[i] = 0.2f * sinf(0.01f * i); xi[i] = 0.2f * cosf(0.01f * i); }
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 16;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            float pr = 1.0f, pi = 0.0f, dr = 0.9999f, di = 0.01414f;
            for (int k = 0; k < N; k++) {
                float sr = 0.0f, si = 0.0f;
                for (int j = 0; j < TAPS; j++) {
                    sr += w[j] * xr[k + j];
                    si += w[j] * xi[k + j];
                }
                yr[k] = sr * pr - si * pi;
                yi[k] = sr * pi + si * pr;
                float npr = pr * dr - pi * di;
                float npi = pr * di + pi * dr;
                pr = npr; pi = npi;
            }
            g_sink += yr[r & 63] + yi[r & 63];
        }
        times[t] = (now_ns() - t0) / ((double)inner * N);
    }
    free(xr); free(xi); free(yr); free(yi);
    return median(times, ntrials);
}

static double bench_sft_read(int reps) {
    const int N = 65536;
    float *src = (float *)xaligned_alloc64((size_t)N * 2 * sizeof(float));
    float *dst = (float *)xaligned_alloc64((size_t)N * 2 * sizeof(float));
    for (int i = 0; i < N * 2; i++) src[i] = 1e-22f * (float)(i & 15);
    const float scale = 1e22f;
    double times[16];
    int ntrials = reps < 16 ? reps : 16;
    const int inner = 32;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) {
            for (int i = 0; i < N * 2; i++) dst[i] = src[i] * scale;
            g_sink += dst[r & 63];
        }
        times[t] = (now_ns() - t0) / ((double)inner * N);
    }
    free(src); free(dst);
    return median(times, ntrials);
}

#ifdef VN_HAVE_FFTW
static double bench_fft_size(int N, int reps, int measure) {
    fftwf_complex *buf = (fftwf_complex *)fftwf_malloc((size_t)N * sizeof(fftwf_complex));
    if (!buf) return -1.0;
    for (int i = 0; i < N; i++) { buf[i][0] = 0.01f * (i & 31); buf[i][1] = -0.01f * ((i + 7) & 31); }
    unsigned flags = measure ? FFTW_MEASURE : FFTW_ESTIMATE;
    fftwf_plan plan = fftwf_plan_dft_1d(N, buf, buf, FFTW_FORWARD, flags);
    if (!plan) { fftwf_free(buf); return -1.0; }
    fftwf_execute(plan);
    int inner = N <= 16384 ? 32 : (N <= 262144 ? 4 : 1);
    double times[11];
    int ntrials = reps < 11 ? reps : 11;
    for (int t = 0; t < ntrials; t++) {
        double t0 = now_ns();
        for (int r = 0; r < inner; r++) fftwf_execute(plan);
        double dt = (now_ns() - t0) / (double)inner;
        times[t] = dt / ((double)N * log2((double)N));
    }
    g_sink += buf[0][0];
    fftwf_destroy_plan(plan);
    fftwf_free(buf);
    return median(times, ntrials);
}
#endif

static double bench_scale_mt(int reps, int *threads_used) {
    *threads_used = 1;
#ifdef _OPENMP
    int nt = omp_get_max_threads();
    if (nt > 8) nt = 8;
    if (nt < 2) return 1.0;
    *threads_used = nt;
    const int NTASK = 32, B = 65536;
    float *src = (float *)xaligned_alloc64((size_t)NTASK * B * sizeof(float));
    float *dst = (float *)xaligned_alloc64((size_t)NTASK * B * sizeof(float));
    for (size_t i = 0; i < (size_t)NTASK * B; i++) { src[i] = 1.0f + 0.001f * (float)(i & 63); dst[i] = 0.0f; }
    double t1[8], tm[8];
    int ntrials = reps < 5 ? reps : 5;
    for (int t = 0; t < ntrials; t++) {
        double s0 = now_ns();
        for (int k = 0; k < NTASK; k++) {
            float *d = dst + (size_t)k * B;
            const float *s = src + (size_t)k * B;
            for (int r = 0; r < 8; r++)
                for (int i = 0; i < B; i++) d[i] += s[i];
        }
        t1[t] = now_ns() - s0;
        double sm = now_ns();
        #pragma omp parallel for num_threads(nt) schedule(static)
        for (int k = 0; k < NTASK; k++) {
            float *d = dst + (size_t)k * B;
            const float *s = src + (size_t)k * B;
            for (int r = 0; r < 8; r++)
                for (int i = 0; i < B; i++) d[i] += s[i];
        }
        tm[t] = now_ns() - sm;
        g_sink += dst[t & 63];
    }
    free(src); free(dst);
    double r1 = median(t1, ntrials), rm = median(tm, ntrials);
    return (rm > 0.0) ? (r1 / rm) : 1.0;
#else
    (void)reps;
    return 1.0;
#endif
}

int main(int argc, char **argv) {
    int quick = 1;
    const char *wisdom_out = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--full") == 0) quick = 0;
        else if (strcmp(argv[i], "--wisdom") == 0 && i + 1 < argc) wisdom_out = argv[++i];
    }
    int reps = quick ? 5 : 9;
    double ns_sum = bench_sum_term(reps);
    double ns_tree = bench_tree_node(reps);
    double ns_tap = bench_sc_tap(reps);
    double ns_demod = bench_demod_sample(reps);
    double ns_fstat = bench_fstat_bin(reps);
    double ns_chterm = bench_child_term(reps);
    double ns_mp = bench_maxplus_cell(reps);
    double ns_child = bench_child_enum(reps);
    double ns_resamp = bench_resample_out(reps);
    double ns_sft = bench_sft_read(reps);
    double ns_dechirp = ns_demod;
    double ns_series = ns_sft;
    int mt_threads = 1;
    double mt_speedup = bench_scale_mt(reps, &mt_threads);

    printf("{\n");
    printf("  \"mt_threads\": %d,\n", mt_threads);
    printf("  \"mt_speedup\": %.6f,\n", mt_speedup);
    printf("  \"units_ns\": {\n");
    printf("    \"sft_bin_read\": %.6f,\n", ns_sft);
    printf("    \"series_in\": %.6f,\n", ns_series);
    printf("    \"resample_out\": %.6f,\n", ns_resamp);
    printf("    \"dechirp_sample\": %.6f,\n", ns_dechirp);
    printf("    \"sc_tap\": %.6f,\n", ns_tap);
    printf("    \"demod_sample\": %.6f,\n", ns_demod);
    printf("    \"fstat_bin\": %.6f,\n", ns_fstat);
    printf("    \"zoom_sample\": %.6f,\n", ns_demod + ns_sft);
    printf("    \"sum_term\": %.6f,\n", ns_sum);
    printf("    \"tree_node\": %.6f,\n", ns_tree);
    printf("    \"segcomb_flop\": %.6f,\n", ns_chterm / 52.0);
    printf("    \"child_term\": %.6f,\n", ns_chterm);
    printf("    \"maxplus_cell\": %.6f,\n", ns_mp);
    printf("    \"child\": %.6f\n", ns_child);
    printf("  },\n");
    printf("  \"fft_ns\": [\n");
#ifdef VN_HAVE_FFTW
    int radices[4] = {1, 3, 5, 9};
    int first = 1;
    for (int ri = 0; ri < 4; ri++) {
        int r = radices[ri];
        int m_hi = quick ? (r == 1 ? 16 : 13) : (r == 1 ? 21 : 17);
        for (int m = 10; m <= m_hi; m++) {
            int N = r << m;
            int meas = (!quick && N <= (1 << 18)) ? 1 : 0;
            double v = bench_fft_size(N, reps, meas);
            if (v > 0.0) {
                if (!first) printf(",\n");
                first = 0;
                printf("    {\"radix\": %d, \"m\": %d, \"ns_per_nlog2n\": %.6f}", r, m, v);
            }
        }
    }
    if (wisdom_out) fftwf_export_wisdom_to_filename(wisdom_out);
#endif
    printf("\n  ]\n}\n");
    return 0;
}
"""


def _detect_fftw_flags():
    """Find FFTW3f include and lib directories (same search order as the Vernier Makefile)."""
    candidates = []
    if os.environ.get("FFTW_PREFIX"):
        candidates.append(Path(os.environ["FFTW_PREFIX"]))
    try:
        p = subprocess.run(["pkg-config", "--variable=prefix", "fftw3f"],
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, check=False)
        if p.returncode == 0 and p.stdout.strip():
            candidates.append(Path(p.stdout.strip()))
    except OSError:
        pass
    candidates.append(Path("/usr"))
    repo_root = Path(__file__).resolve().parents[2]
    candidates.append(repo_root / "third_party/fftw/install")
    if os.environ.get("CONDA_PREFIX"):
        candidates.append(Path(os.environ["CONDA_PREFIX"]))
    home = Path.home()
    candidates.append(home / "miniconda3")
    envs_dir = home / "miniconda3/envs"
    if envs_dir.is_dir():
        candidates.extend(sorted(envs_dir.iterdir()))

    for prefix in candidates:
        inc = prefix / "include"
        if not (inc / "fftw3.h").is_file():
            continue
        for sub in ("lib", "lib/x86_64-linux-gnu"):
            libdir = prefix / sub
            if (libdir / "libfftw3f.so").is_file():
                return ["-DVN_HAVE_FFTW", f"-isystem{inc}"], [f"-L{libdir}", f"-Wl,-rpath,{libdir}", "-lfftw3f"]
    return [], []


def _expand_fft_measurements(measured_rows):
    """Turn sparse per-(radix, m) measurements into a complete m=0..39 vernier-prices/1 fft table."""
    by_r = collections.defaultdict(list)
    for row in measured_rows:
        by_r[int(row["radix"])].append((int(row["m"]), float(row["ns_per_nlog2n"])))
    fft_rows = []
    # Fallback default if FFTW was not linked on this host
    if not by_r:
        for r in FFT_RADICES:
            fft_rows.append({"radix": r, "m_lo": 0, "m_hi": 18, "ns_per_nlog2n": 0.45})
            fft_rows.append({"radix": r, "m_lo": 19, "m_hi": 39, "ns_per_nlog2n": 1.25})
        return fft_rows

    for r in FFT_RADICES:
        pts = sorted(by_r.get(r, by_r[1]))
        # Piecewise-constant over m=0..39 using nearest measured m (edge-clamped)
        vals = []
        for m in range(FFT_MAXLOG2):
            if m <= pts[0][0]:
                v = pts[0][1]
            elif m >= pts[-1][0]:
                v = pts[-1][1]
            else:
                v = min(pts, key=lambda kv: abs(kv[0] - m))[1]
            vals.append(round(v, 6))
        m0 = 0
        for m in range(1, FFT_MAXLOG2):
            if vals[m] != vals[m0]:
                fft_rows.append({"radix": r, "m_lo": m0, "m_hi": m - 1, "ns_per_nlog2n": vals[m0]})
                m0 = m
        fft_rows.append({"radix": r, "m_lo": m0, "m_hi": FFT_MAXLOG2 - 1, "ns_per_nlog2n": vals[m0]})
    return fft_rows


def calibrate(
    host_tag=None,
    quick=False,
    with_cg=False,
    out_path=None,
    wisdom_path=None,
    reference=None,
    drift_tol=0.10,
    session_state_path=None,
    return_session=False,
):
    """Measure a local price table keyed by machine fingerprint (microbenchmarks over size grids,
    fixed 3-kernel reference micro-benchmark vs AMD EPYC 7B12, 8-thread scaling, FFTW wisdom;
    optional b via callgrind).

    Returns a validated `vernier-prices/1` dict (kind='local', pass priced via breakdown units,
    with both measured `ns` and paired reference `b` for b-vs-time consistency checks).
    If `return_session=True`, returns `(table, session_record)`.
    If `reference` is given, verifies drift within `drift_tol` (default +-10 %) and raises ValueError on drift.
    """
    session = session_start_check(state_path=session_state_path, quick=quick)
    fp = session["fingerprint"]
    bench = session["benchmark"]

    raw_host = host_tag or fp["hostname"] or "host"
    safe_host = re.sub(r"[^A-Za-z0-9_.+-]+", "-", raw_host).strip("-") or "host"
    today = datetime.date.today().isoformat()
    name = f"local-{safe_host}-{fp['fingerprint_id']}-{today}"

    cc = shutil.which(os.environ.get("CC", "gcc")) or shutil.which("cc")
    if not cc:
        raise RuntimeError("calibrate requires a C compiler (gcc/cc) on PATH")

    try:
        aff_cpus = len(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        aff_cpus = fp["cores"]
    mt_env = os.environ.copy()
    mt_env["OMP_NUM_THREADS"] = str(min(8, max(1, aff_cpus)))

    fftw_cflags, fftw_libs = _detect_fftw_flags()
    with tempfile.TemporaryDirectory(prefix="vernier_cal_") as td:
        src = Path(td) / "calib.c"
        exe = Path(td) / "calib"
        src.write_text(_CALIB_C_SRC)

        cflags = ["-O3", "-std=c17", "-fopenmp"]
        if fp["avx2"] and fp["fma"]:
            cflags += ["-mavx2", "-mfma"]
        cmd_cc = [cc, *cflags, *fftw_cflags, str(src), "-o", str(exe), *fftw_libs, "-lm"]
        res_cc = subprocess.run(cmd_cc, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False)
        if res_cc.returncode != 0:
            cmd_cc = [cc, "-O3", "-std=c17", *fftw_cflags, str(src), "-o", str(exe), *fftw_libs, "-lm"]
            res_cc = subprocess.run(cmd_cc, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False)
        if res_cc.returncode != 0:
            cmd_cc = [cc, "-O3", "-std=c17", str(src), "-o", str(exe), "-lm"]
            subprocess.run(cmd_cc, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

        run_cmd = [str(exe)]
        if not quick:
            run_cmd.append("--full")
        if wisdom_path:
            run_cmd += ["--wisdom", str(wisdom_path)]
        res = subprocess.run(run_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True, env=mt_env)
        raw = json.loads(res.stdout)

        cg_note = ""
        if with_cg and shutil.which("valgrind"):
            cg_file = Path(td) / "calib.cg"
            subprocess.run(
                ["valgrind", "--tool=callgrind", "--dump-instr=yes", "--dump-line=no",
                 f"--callgrind-out-file={cg_file}", str(exe)],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False,
            )
            if cg_file.is_file():
                cg_stats = fpcount_callgrind(cg_file)
                cg_note = f"; callgrind Ir={cg_stats['Ir']} b={cg_stats['b']}"

    mt_threads = int(raw.get("mt_threads", 1))
    mt_speedup = float(raw.get("mt_speedup", 1.0))
    target_threads = min(8, max(1, fp["cores"]))
    if mt_threads >= 2 and mt_speedup > 1.0:
        eff = max(0.5, min(1.0, mt_speedup / float(mt_threads)))
        scale8 = round(float(target_threads) * eff, 4)
        scale8_mode = f"measured_{mt_threads}t"
    else:
        scale8 = round(max(1.0, float(target_threads) * 0.85), 4)
        scale8_mode = "estimated_from_1t"

    m2_ref = load_builtin("paper-M2")
    m2_u = m2_ref["units"]
    pass_b_split = {"series_in": 60.0, "resample_out": 80.0, "dechirp_sample": 62.0}

    units_out = {}
    for uname, ns_val in raw["units_ns"].items():
        entry = {"ns": round(float(ns_val), 6)}
        if uname in m2_u and "b" in m2_u[uname]:
            entry["b"] = float(m2_u[uname]["b"])
        elif uname in pass_b_split:
            entry["b"] = float(pass_b_split[uname])
        elif uname == "sft_bin_read":
            entry["b"] = 1.0
        units_out[uname] = entry

    fft_rows = _expand_fft_measurements(raw.get("fft_ns", []))
    for row in fft_rows:
        n_rep = row["radix"] << row["m_lo"]
        b_rate = fft_rate(m2_ref, max(2, n_rep), key="b")
        if b_rate is not None:
            row["b_per_nlog2n"] = round(float(b_rate), 6)

    if raw.get("fft_ns"):
        r1 = [x["ns_per_nlog2n"] for x in raw["fft_ns"] if x["radix"] == 1 and x["m"] <= 16]
        if r1:
            units_out["series_in"]["ns"] = round(units_out["series_in"]["ns"] + 14.0 * sorted(r1)[len(r1) // 2], 6)

    fft20_ns = bench["fftw_c2c_2p20"]["ns_per_nlog2n"]
    sum_ns = bench["avx2_sliding_sum"]["ns_per_term"]
    bw_gbs = bench["membw_copy"]["gb_per_s"]
    source_str = (
        f"vernier.prices.calibrate(quick={quick}, fftw={bool(fftw_libs)}{cg_note}) | "
        f"ref_cpu={REFERENCE_CPU} | ref_score={bench['reference_score']:.6f} | "
        f"scale8={scale8:.4f} ({scale8_mode}) | "
        f"fftw_2p20_ns={fft20_ns} | avx2_sum_ns={sum_ns} | membw_gb_s={bw_gbs}"
    )

    table = {
        "schema": "vernier-prices/1",
        "name": name,
        "kind": "local",
        "source": source_str,
        "host": fp["host_key"],
        "date": today,
        "units": units_out,
        "fft": fft_rows,
    }
    check_table(table)

    if out_path is not None:
        p = Path(out_path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(table, indent=1) + "\n")

    if reference is not None:
        ref_tab = resolve_table(reference)
        fp_cmp = compare_fingerprints(ref_tab.get("host", ""), table["host"])
        drift = check_drift(table, ref_tab, key="ns", tol=drift_tol)
        if not drift["ok"]:
            cpu_note = f"; CPU CHANGED: {fp_cmp['reasons']}" if fp_cmp["changed"] else ""
            raise ValueError(
                f"price calibration drift exceeded +- {drift_tol*100:.1f}% "
                f"(max {drift['max_rel_diff']*100:.1f}%, {len(drift['violations'])} violations{cpu_note})"
            )

    session["scale8"] = scale8
    session["scale8_mode"] = scale8_mode
    session["table_name"] = name
    return (table, session) if return_session else table


def cli_calibrate(argv=None):
    """CLI handler for `vernier calibrate`."""
    import argparse

    ap = argparse.ArgumentParser(prog="vernier calibrate", description="Measure a local host price table & machine fingerprint")
    ap.add_argument("--host", default=None, help="Host tag for table name")
    ap.add_argument("--quick", action="store_true", help="Fast reduced size-grid calibration")
    ap.add_argument("--cg", action="store_true", help="Also run callgrind/fpcount pass if valgrind is installed")
    ap.add_argument("--out", default=None, help="Output JSON path")
    ap.add_argument("--wisdom", default=None, help="Export FFTW3f wisdom file to path")
    ap.add_argument("--check", default=None, help="Reference price table path/name for +-10%% drift check")
    ap.add_argument("--tol", type=float, default=0.10, help="Relative drift tolerance (default: 0.10)")
    ap.add_argument("--session-state", default=None, help="Path to persist session fingerprint & flag CPU changes across restarts")
    ap.add_argument("--benchmark-only", action="store_true", help="Only run machine fingerprint + fixed 3-kernel reference micro-benchmark")
    a = ap.parse_args(argv)

    if a.benchmark_only:
        rec = session_start_check(state_path=a.session_state, quick=a.quick)
        print(json.dumps(rec, indent=1))
        return 0

    tab, session = calibrate(
        host_tag=a.host, quick=a.quick, with_cg=a.cg,
        out_path=a.out, wisdom_path=a.wisdom, reference=a.check, drift_tol=a.tol,
        session_state_path=a.session_state, return_session=True,
    )
    print(json.dumps({
        "name": tab["name"],
        "out": a.out,
        "host": tab["host"],
        "fingerprint_id": session["fingerprint"]["fingerprint_id"],
        "reference_cpu": session["reference_cpu"],
        "reference_score": session["reference_score"],
        "scale8": session["scale8"],
        "cpu_changed": session["cpu_changed"],
        "change_reasons": session["change_reasons"],
        "benchmark": session["benchmark"],
        "units": len(tab["units"]),
        "fft_rows": len(tab["fft"]),
    }, indent=1))
    return 0
