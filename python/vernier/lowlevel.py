# SPDX-License-Identifier: GPL-3.0-or-later
"""Low-level binding of libvernier (cffi): one function per entry point of include/vernier.h, plus thin wrappers.

The cdef is generated from include/vernier.h itself (comments and preprocessor lines removed, integer constants and
enum values evaluated, static inline functions dropped), so the binding cannot drift from the frozen header.
Modes (env VERNIER_CFFI = auto | api | abi):
  api  cffi API mode: a small extension module is compiled once per (header, library) into <libdir>/cffi/ and links
       against the library; the C compiler checks every struct layout of the cdef against the real header;
  abi  cffi ABI mode (ffi.dlopen): no compiler needed, layouts computed by cffi from the cdef;
  auto api if a compiled module exists or can be built, else abi.
The library is found via the argument, $VERNIER_LIB, build/libvernier.so next to the source tree, then the copy bundled
in a binary wheel (vernier/_lib/libvernier.so, loaded in ABI mode under auto).
Internal test hooks of the executor (vn_x_*; not in the frozen ABI) are declared as well.
"""
import ast
import ctypes
import hashlib
import importlib.util
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
_EXTRA_CDEF = """
int vn_x_exec_mock(int on, int64_t crash_tile);
int vn_x_tile_result_resumed(const vn_tile_result *r);
int vn_x_tile_result_pass_reused(const vn_tile_result *r);
const char *vn_x_last_error(void);
typedef struct {
    double f, fd, fdd;
    double h0, cosi, psi, phi0;
    double fddd;
    const double *dphi;
    int64_t n_dphi;
    double dphi_t0, dphi_dt;
} vn_x_injection;
typedef struct {
    const char *prep_cache_dir;
    const char *base_content_sha;
    const vn_x_injection *inject;
    int32_t n_inject;
    int32_t pass_reused;
} vn_x_exec_w2;
vn_status vn_x_execute_tile_w2(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                               vn_x_exec_w2 *w2, vn_tile_result **out);
vn_status vn_x_execute_tiles(const vn_plan *p, const vn_data *d, const int64_t *tiles, int64_t n_tiles,
                             const vn_exec_opts *opts, const vn_x_exec_w2 *w2, int32_t tile_workers,
                             int32_t inner_threads, vn_tile_result **outs);
vn_status vn_x_track_harmonics(const vn_plan *const *plans, const vn_data *const *datas, const int32_t *harm, int32_t n_h, int64_t tile, int32_t nthreads, float *best_stat, double *best_f, double *path_f, int64_t *n_surv, double *ns_phase);
void vn_x_prep_cache_clear(void);
int vn_gpu_available(void);
void vn_gpu_set_active_backend(vn_backend b);
void vn_gpu_set_active_impl(const char *kernel, int32_t impl_id);
void vn_gpu_set_resident_mode(int on);
void vn_gpu_tile_begin(void);
void vn_gpu_tile_end(void);
vn_status vn_gpu_sync(void);
size_t vn_gpu_vram_used(void);
size_t vn_gpu_vram_peak(void);
size_t vn_gpu_vram_budget(void);
vn_status vn_gpu_compact_threshold(const float *stat, const uint32_t *flags, int64_t n, float x,
                                   int32_t *idx_out, int64_t *n_pass_out, int64_t *n_keep_out);
vn_status vn_gpu_topk_hist(const float *stat, int64_t n, int64_t K, int32_t *idx_out);
vn_status vn_gpu_child_gather_power_ex(const vn_combine_spec *spec, const vn_segspectra *sp,
                                       const vn_templates *tpl, float *stat, int do_sort,
                                       vn_counters *cnt);
typedef struct vn_gpu_vram_est {
    size_t sft_bytes;
    size_t bs_bytes;
    size_t peak_spectra_bytes;
    size_t scratch_bytes;
    size_t total_peak_bytes;
    size_t budget_bytes;
    int32_t fits_budget;
    int32_t can_double_buffer;
    int32_t recommended_batch;
    int32_t _pad;
    double recommended_df_hz;
    double recommended_dfd;
} vn_gpu_vram_est;
typedef struct vn_gpu_exec_stats {
    int64_t n_tiles;
    int32_t mode;
    int32_t batch_size;
    int32_t double_buffered;
    int32_t n_stage_evictions;
    double wall_ms;
    double prep_ms;
    double spectra_ms;
    double combine_ms;
    double select_ms;
    double children_ms;
    double h2d_ms;
    double d2h_ms;
    double exposed_xfer_ms;
    double compute_ms;
    uint64_t h2d_bytes;
    uint64_t d2h_bytes;
    size_t vram_peak_bytes;
    size_t vram_budget_bytes;
} vn_gpu_exec_stats;
void vn_gpu_exec_set_mode(int mode);
int vn_gpu_exec_get_mode(void);
int vn_gpu_plan_eligible(const vn_plan *p);
vn_status vn_gpu_plan_tile_vram_est(const vn_plan *p, const vn_data *d, int64_t tile, vn_gpu_vram_est *out);
void vn_gpu_exec_last_stats(vn_gpu_exec_stats *out);
vn_status vn_gpu_execute_tiles(const vn_plan *p, const vn_data *d, const int64_t *tiles, int64_t n_tiles,
                               const vn_exec_opts *opts, vn_tile_result **outs, vn_gpu_exec_stats *stats_out);
void vn_gpu_exec_cleanup(void);
"""
_PREC_TYPES = """
typedef double vn_gps_t;
typedef double vn_phase64_t;
typedef float vn_tseg_t;
typedef float vn_acc_t;
typedef struct { float re, im; } vn_cf32;
"""
_CACHE = {}


class VernierError(RuntimeError):
    """A libvernier entry point returned a status other than VN_OK."""

    def __init__(self, status, name, message):
        self.status, self.name = status, name
        super().__init__(message)


PKG = Path(__file__).resolve().parent
BUNDLED_LIB = PKG / "_lib" / "libvernier.so"      # shipped in binary wheels (pip install vernier-gw)
BUNDLED_INCLUDE = PKG / "_include"


def include_dir():
    p = os.environ.get("VERNIER_INCLUDE")
    if p:
        return Path(p)
    if (ROOT / "include" / "vernier.h").is_file() or not (BUNDLED_INCLUDE / "vernier.h").is_file():
        return ROOT / "include"
    return BUNDLED_INCLUDE


def library_path(path=None):
    if path:
        return Path(path)
    p = os.environ.get("VERNIER_LIB")
    if p:
        return Path(p)
    src = ROOT / "build" / "libvernier.so"
    if src.is_file() or not BUNDLED_LIB.is_file():
        return src
    return BUNDLED_LIB


# ---- cdef generation -------------------------------------------------------------------------------------------
def _eval_int(expr, consts):
    expr = re.sub(r"\b(0[xX][0-9a-fA-F]+|\d+)[uUlL]+\b", r"\1", expr.strip())
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError:
        return None

    def ev(n):
        if isinstance(n, ast.Expression):
            return ev(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, int):
            return n.value
        if isinstance(n, ast.Name) and n.id in consts:
            return consts[n.id]
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.Invert)):
            v = ev(n.operand)
            return -v if isinstance(n.op, ast.USub) else ~v
        if isinstance(n, ast.BinOp):
            a, b = ev(n.left), ev(n.right)
            ops = {ast.Add: a + b, ast.Sub: a - b, ast.Mult: a * b, ast.LShift: a << b if b >= 0 else None,
                   ast.RShift: a >> b if b >= 0 else None, ast.BitOr: a | b, ast.BitAnd: a & b,
                   ast.FloorDiv: a // b if b else None}
            if type(n.op) is ast.Div and b:
                return a // b
            return ops.get(type(n.op))
        raise ValueError(expr)

    try:
        v = ev(tree)
    except (ValueError, TypeError):
        return None
    return v if isinstance(v, int) else None


def _strip_inline(body):
    out, i = [], 0
    while True:
        j = body.find("static inline", i)
        if j < 0:
            out.append(body[i:])
            return "".join(out)
        out.append(body[i:j])
        k = body.index("{", j)
        depth = 0
        while True:
            if body[k] == "{":
                depth += 1
            elif body[k] == "}":
                depth -= 1
                if depth == 0:
                    break
            k += 1
        i = k + 1


def make_cdef(inc=None):
    """The cffi cdef of vernier.h (+ internal hooks) and the dict of integer constants."""
    inc = Path(inc or include_dir())
    consts = {}
    lines = []
    for fname in ("vernier/prec.h", "vernier.h"):
        text = (inc / fname).read_text()
        text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
        text = re.sub(r"//[^\n]*", "", text)
        skip = 0
        for line in text.splitlines():
            s = line.strip()
            if s.startswith("#"):
                if s.startswith("#ifdef __cplusplus"):
                    skip = 1
                elif skip and s.startswith("#endif"):
                    skip = 0
                elif not skip:
                    m = re.match(r"#define\s+(VN_\w+)\s+(.+)$", s)
                    if m:
                        v = _eval_int(m.group(2), consts)
                        if v is not None:
                            consts[m.group(1)] = v
                continue
            if not skip and fname == "vernier.h":
                lines.append(line)
    body = _strip_inline("\n".join(lines))

    def enum_repl(m):
        items, nxt = [], 0
        for it in m.group(2).split(","):
            it = it.strip()
            if not it:
                continue
            if "=" in it:
                name, expr = (x.strip() for x in it.split("=", 1))
                v = _eval_int(expr, consts)
                if v is None:
                    raise ValueError(f"cannot evaluate enum value {it!r}")
            else:
                name, v = it, nxt
            consts[name] = v
            items.append(f"{name} = {v}")
            nxt = v + 1
        return f"enum {m.group(1)} {{ {', '.join(items)} }}"

    body = re.sub(r"enum\s*(\w*)\s*\{(.*?)\}", enum_repl, body, flags=re.S)

    def arr_repl(m):
        v = _eval_int(m.group(1), consts)
        return f"[{v}]" if v is not None else m.group(0)

    body = re.sub(r"\[([^\]]+)\]", arr_repl, body)
    defines = "\n".join(f"#define {k} {v}" for k, v in consts.items() if k.startswith("VN_") and k.isupper()
                        and v >= 0 and not re.search(rf"\b{k}\s*=", body))
    return _PREC_TYPES + defines + "\n" + body + _EXTRA_CDEF, consts


# ---- loading ---------------------------------------------------------------------------------------------------
class LowLevel:
    """ffi + lib of one library file, and helpers that raise VernierError on a bad status."""

    def __init__(self, ffi, lib, path, mode, consts):
        self.ffi, self.lib, self.path, self.mode, self.consts = ffi, lib, Path(path), mode, consts
        self.unit_names = [self.ffi.string(self.lib.vn_unit_name(i)).decode() for i in range(consts["VN_NUNITS"])]
        self.prim_names = [self.ffi.string(self.lib.vn_prim_name(i)).decode() for i in range(consts["VN_NPRIM"])]

    def strerror(self, s):
        return self.ffi.string(self.lib.vn_strerror(s)).decode()

    def last_error(self):
        return self.ffi.string(self.lib.vn_x_last_error()).decode()

    def check(self, st, what):
        if st != 0:
            msg = self.last_error()
            raise VernierError(st, self.strerror(st).split(":")[0],
                               f"{what}: {self.strerror(st)}" + (f"\n{msg}" if msg else ""))

    def build_info(self):
        b = self.lib.vn_build()
        s = lambda p: self.ffi.string(p).decode() if p != self.ffi.NULL else ""  # noqa: E731
        return {"abi": b.abi, "version": s(b.version), "avx2": bool(b.avx2), "openmp": bool(b.openmp),
                "fftw": bool(b.fftw), "callgrind": bool(b.callgrind), "fftw_version": s(b.fftw_version),
                "cflags": s(b.cflags)}

    def mock(self, on=True, crash_tile=-1):
        """Select the executor's synthetic mock primitives (tests); returns the previous setting."""
        return bool(self.lib.vn_x_exec_mock(1 if on else 0, int(crash_tile)))

    def exec_global_surv_dedup(self):
        """True iff this executor library globally de-duplicates stage survivors across parent batches."""
        return exec_global_surv_dedup(self.path)


_SEGS_CACHE = {}


def plan_segments(ll, plan, data, tile, spectra):
    """GPS edges ``[(t_lo, t_hi), ...]`` of the segments that provider ``spectra`` resolves on the base band series of
    ``tile`` (exec.c ``vn_x_plan_segments``), for a :class:`Plan` and :class:`Data` of the LowLevel ``ll``.
    Probed through ctypes like :func:`exec_global_surv_dedup`, so the cdef (and older libraries) stay unchanged.
    None if the library lacks the hook or refuses the geometry."""
    p = Path(ll.path).resolve()
    st = p.stat()
    key = (str(p), st.st_mtime_ns, st.st_size)
    fn = _SEGS_CACHE.get(key, False)
    if fn is False:
        try:
            fn = getattr(ctypes.CDLL(str(p)), "vn_x_plan_segments", None)
            if fn is not None:
                fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int64, ctypes.c_int32,
                               ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.c_int32]
                fn.restype = ctypes.c_int32
        except OSError:
            fn = None
        _SEGS_CACHE[key] = fn
    if fn is None:
        return None
    pp = int(ll.ffi.cast("uintptr_t", plan.ptr))
    dp = int(ll.ffi.cast("uintptr_t", data.ptr))
    n = int(fn(pp, dp, int(tile), int(spectra), None, None, 0))
    if n < 1:
        return None
    lo = (ctypes.c_double * n)()
    hi = (ctypes.c_double * n)()
    if int(fn(pp, dp, int(tile), int(spectra), lo, hi, n)) != n:
        return None
    return [(float(lo[i]), float(hi[i])) for i in range(n)]


_DEDUP_CAP_CACHE = {}


def exec_global_surv_dedup(path=None):
    """Probe `vn_x_exec_global_surv_dedup` in `path` (or the default resolved library) without modifying ABI 4.
    Fails closed (False) if no library is found, if the library is older and lacks the symbol, or if disabled via
    VERNIER_SURV_DEDUP=0."""
    try:
        p = Path(path.path) if isinstance(path, LowLevel) else library_path(path)
        p = p.resolve()
        st = p.stat()
    except Exception:
        return False
    key = (str(p), st.st_mtime_ns, st.st_size)
    fn = _DEDUP_CAP_CACHE.get(key, False)
    if fn is False:
        try:
            cdll = ctypes.CDLL(str(p))
            fn = getattr(cdll, "vn_x_exec_global_surv_dedup", None)
            if fn is not None:
                fn.argtypes = []
                fn.restype = ctypes.c_int
        except OSError:
            fn = None
        _DEDUP_CAP_CACHE[key] = fn
    if fn is None:
        return False
    return bool(fn())


def _api_source():
    return ('#include "vernier.h"\n'
            '#include "../src/gpu/gpu_exec.h"\n'
            "int vn_x_exec_mock(int on, int64_t crash_tile);\n"
            "int vn_x_tile_result_resumed(const vn_tile_result *r);\n"
            "int vn_x_tile_result_pass_reused(const vn_tile_result *r);\n"
            "const char *vn_x_last_error(void);\n"
            "typedef struct { double f, fd, fdd; double h0, cosi, psi, phi0; double fddd; const double *dphi; "
            "int64_t n_dphi; double dphi_t0, dphi_dt; } vn_x_injection;\n"
            "typedef struct { const char *prep_cache_dir; const char *base_content_sha; "
            "const vn_x_injection *inject; int32_t n_inject; int32_t pass_reused; } vn_x_exec_w2;\n"
            "vn_status vn_x_execute_tile_w2(const vn_plan *p, const vn_data *d, int64_t tile, "
            "const vn_exec_opts *opts, vn_x_exec_w2 *w2, vn_tile_result **out);\n"
            "vn_status vn_x_execute_tiles(const vn_plan *p, const vn_data *d, const int64_t *tiles, "
            "int64_t n_tiles, const vn_exec_opts *opts, const vn_x_exec_w2 *w2, int32_t tile_workers, "
            "int32_t inner_threads, vn_tile_result **outs);\n"
            "vn_status vn_x_track_harmonics(const vn_plan *const *plans, const vn_data *const *datas, "
            "const int32_t *harm, int32_t n_h, int64_t tile, int32_t nthreads, float *best_stat, double *best_f, "
            "double *path_f, int64_t *n_surv, double *ns_phase);\n"
            "void vn_x_prep_cache_clear(void);\n"
            "int vn_gpu_available(void);\n"
            "void vn_gpu_set_active_backend(vn_backend b);\n"
            "void vn_gpu_set_active_impl(const char *kernel, int32_t impl_id);\n"
            "void vn_gpu_set_resident_mode(int on);\n"
            "void vn_gpu_tile_begin(void);\n"
            "void vn_gpu_tile_end(void);\n"
            "vn_status vn_gpu_sync(void);\n"
            "size_t vn_gpu_vram_used(void);\n"
            "size_t vn_gpu_vram_peak(void);\n"
            "size_t vn_gpu_vram_budget(void);\n"
            "vn_status vn_gpu_compact_threshold(const float *stat, const uint32_t *flags, int64_t n, float x,\n"
            "                                   int32_t *idx_out, int64_t *n_pass_out, int64_t *n_keep_out);\n"
            "vn_status vn_gpu_topk_hist(const float *stat, int64_t n, int64_t K, int32_t *idx_out);\n"
            "vn_status vn_gpu_child_gather_power_ex(const vn_combine_spec *spec, const vn_segspectra *sp,\n"
            "                                       const vn_templates *tpl, float *stat, int do_sort,\n"
            "                                       vn_counters *cnt);\n")


def _load_api(cdef, consts, path):
    from cffi import FFI
    libname = path.name
    if not (libname.startswith("lib") and libname.endswith(".so")):
        raise OSError(f"API mode needs a lib*.so library, got {libname}")
    key = hashlib.sha256((cdef + str(path.resolve())).encode()).hexdigest()[:16]
    modname = f"_vernier_cffi_{key}"
    outdir = path.resolve().parent / "cffi"
    found = sorted(outdir.glob(modname + ".*.so")) + sorted(outdir.glob(modname + ".so"))
    if not found:
        outdir.mkdir(parents=True, exist_ok=True)
        tmp = Path(tempfile.mkdtemp(prefix="build_", dir=outdir))
        try:
            ffi = FFI()
            ffi.cdef(cdef)
            libdir = str(path.resolve().parent)
            ffi.set_source(modname, _api_source(), include_dirs=[str(include_dir())], library_dirs=[libdir],
                           libraries=[libname[3:-3]], extra_link_args=[f"-Wl,-rpath,{libdir}"],
                           extra_compile_args=["-std=c17", "-D_POSIX_C_SOURCE=200809L", "-Wno-unused"])
            so = Path(ffi.compile(tmpdir=str(tmp), verbose=False))
            dst = outdir / so.name
            os.replace(so, dst)
            found = [dst]
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    spec = importlib.util.spec_from_file_location(modname, found[0])
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    sys.modules.setdefault(modname, mod)
    return LowLevel(mod.ffi, mod.lib, path, "api", consts)


def load(path=None, mode=None):
    """The LowLevel handle of a library (cached per path and mode)."""
    path = library_path(path)
    mode = mode or os.environ.get("VERNIER_CFFI", "auto")
    key = (str(path.resolve()), mode)
    if key in _CACHE:
        return _CACHE[key]
    cdef, consts = make_cdef()
    ll = None
    if mode == "auto" and path.resolve() == BUNDLED_LIB.resolve():
        mode = "abi"   # wheel install: no compiler or source headers needed, site-packages may be read-only
    if mode in ("auto", "api"):
        try:
            ll = _load_api(cdef, consts, path)
        except Exception:
            if mode == "api":
                raise
    if ll is None:
        from cffi import FFI
        ffi = FFI()
        ffi.cdef(cdef)
        ll = LowLevel(ffi, ffi.dlopen(str(path)), path, "abi", consts)
    _CACHE[key] = ll
    return ll


# ---- wrappers ---------------------------------------------------------------------------------------------------
class Plan:
    """A decoded plan (vn_plan). `data` are the exact bytes hashed (Python passes plan.canonical_bytes)."""

    def __init__(self, ll, data):
        if isinstance(data, str):
            data = data.encode()
        self.ll, self.bytes = ll, bytes(data)
        ffi, lib = ll.ffi, ll.lib
        out = ffi.new("vn_plan **")
        buf = ffi.from_buffer(self.bytes) if self.bytes else ffi.new("char[]", 1)
        ll.check(lib.vn_plan_load_json(buf, len(self.bytes), out), "vn_plan_load_json")
        self.ptr = ffi.gc(out[0], lib.vn_plan_free)

    @property
    def sha256(self):
        h = self.ll.ffi.new("char[]", 65)
        self.ll.check(self.ll.lib.vn_plan_sha256(self.ptr, h), "vn_plan_sha256")
        return self.ll.ffi.string(h).decode()

    @property
    def n_stages(self):
        return self.ll.lib.vn_plan_n_stages(self.ptr)

    @property
    def n_spectra(self):
        return self.ll.lib.vn_plan_n_spectra(self.ptr)

    @property
    def seed(self):
        s = self.ll.ffi.new("uint64_t *")
        self.ll.check(self.ll.lib.vn_plan_seed(self.ptr, s), "vn_plan_seed")
        return int(s[0])

    def _get(self, ctype, fn, *args):
        out = self.ll.ffi.new(ctype + " *")
        self.ll.check(fn(self.ptr, *args, out), fn.__name__ if hasattr(fn, "__name__") else "vn_plan_*")
        return out[0]

    def box(self):
        return self._get("vn_box", self.ll.lib.vn_plan_box)

    def prep(self):
        return self._get("vn_prep_spec", self.ll.lib.vn_plan_prep)

    def spectra(self, i):
        return self._get("vn_spectra_spec", self.ll.lib.vn_plan_spectra, i)

    def stage(self, k):
        return self._get("vn_stage_spec", self.ll.lib.vn_plan_stage, k)

    def n_tiles(self, data=None):
        n = self.ll.ffi.new("int64_t *")
        self.ll.check(self.ll.lib.vn_plan_n_tiles(self.ptr, data.ptr if data else self.ll.ffi.NULL, n),
                      "vn_plan_n_tiles")
        return int(n[0])

    def tile(self, i, data=None):
        g = self.ll.ffi.new("vn_tile_geom *")
        self.ll.check(self.ll.lib.vn_plan_tile(self.ptr, data.ptr if data else self.ll.ffi.NULL, i, g),
                      "vn_plan_tile")
        g = g[0]
        t = {"id": g.id, "f": list(g.f), "fd": list(g.fd), "fdd": list(g.fdd), "f_c": g.f_c, "fd_c": g.fd_c,
             "fdd_c": g.fdd_c, "band_hz": g.band_hz, "read_lo_hz": g.read_lo_hz, "read_hi_hz": g.read_hi_hz,
             "sky_patch": g.sky_patch}
        if g.porb_c > 0:  # ABI 5 (binary sources): orbital cell of a binary_circ tile
            t.update({"orb_a": list(g.orb_a), "orb_tasc": list(g.orb_tasc), "orb_porb": list(g.orb_porb),
                      "a_c": g.a_c, "tasc_c": g.tasc_c, "porb_c": g.porb_c})
        return t


class Data:
    """A data set (vn_data) from a description dict:
    {"source": "sft_files", "sft_paths": [...], "detectors": ["H1", "L1"] (binds index X to a name; n_det defaults
     to its length), "n_det": 2, "noise": "known"|"running_median",
     "sqrt_sn_known": [...], "timing": [{"t0_gps", "dt", "delay", "ddelay", "a", "b"}, ...] (numpy fp64 arrays),
     "masks": [{"det", "f_lo", "f_hi", "t_lo", "t_hi"}, ...]}
    or "source": "arrays" with "arrays": [{"detector", "T_sft", "k0", "t_start", "bins" (complex64 [n_sft, n_bins]),
    "sqrt_sn" (optional)}, ...]. The arrays are kept alive by this object (the C side copies descriptors only)."""

    def __init__(self, ll, desc):
        ffi, lib = ll.ffi, ll.lib
        self.ll, self._keep = ll, []
        d = ffi.new("vn_data_desc *")
        self._keep.append(d)
        noise = desc.get("noise", "known")
        d.noise = {"known": 0, "running_median": 1}[noise]
        for i, v in enumerate(desc.get("sqrt_sn_known", [])):
            d.sqrt_sn_known[i] = v

        def arr(a, dtype):
            a = np.ascontiguousarray(a, dtype=dtype)
            self._keep.append(a)
            return ffi.cast({np.float64: "double *", np.complex64: "vn_cf32 *"}[np.dtype(dtype).type],
                            ffi.from_buffer(a))

        for i, t in enumerate(desc.get("timing", [])):
            tt = d.timing[i]
            tt.t0_gps, tt.dt, tt.n = t["t0_gps"], t["dt"], len(t["delay"])
            tt.delay, tt.ddelay = arr(t["delay"], np.float64), arr(t["ddelay"], np.float64)
            tt.a, tt.b = arr(t["a"], np.float64), arr(t["b"], np.float64)
        if desc.get("source", "sft_files") == "sft_files":
            d.source = 0
            paths = [ffi.new("char[]", str(p).encode()) for p in desc["sft_paths"]]
            self._keep.extend(paths)
            pp = ffi.new("const char *[]", paths)
            self._keep.append(pp)
            d.sft_paths, d.n_paths = pp, len(paths)
            dets = desc.get("detectors") or []
            d.n_det = desc.get("n_det", len(dets) or 1)
            # Bind detector X (timing[X], sqrt_sn_known[X], masks) to the description's name
            for i, name in enumerate(dets[:d.n_det]):
                nm = str(name).encode()[:3]
                ffi.memmove(d.arrays[i].detector, nm + b"\0", len(nm) + 1)
        else:
            d.source = 1
            blocks = desc["arrays"]
            d.n_det = len(blocks)
            for i, b in enumerate(blocks):
                blk = d.arrays[i]
                det = ffi.new("char[]", b["detector"].encode()[:3])
                ffi.memmove(blk.detector, det, min(4, len(b["detector"]) + 1))
                bins = np.ascontiguousarray(b["bins"], dtype=np.complex64)
                self._keep.append(bins)
                blk.n_sft, blk.n_bins = bins.shape
                blk.T_sft = b["T_sft"]
                blk.df = 1.0 / b["T_sft"]
                blk.k0 = b["k0"]
                blk.t_start = arr(b["t_start"], np.float64)
                blk.bins = ffi.cast("vn_cf32 *", ffi.from_buffer(bins))
                blk.sqrt_sn = arr(b["sqrt_sn"], np.float64) if b.get("sqrt_sn") is not None else ffi.NULL
        masks = desc.get("masks", [])
        if masks:
            m = ffi.new("vn_line_mask[]", len(masks))
            for i, x in enumerate(masks):
                m[i].det, m[i].f_lo, m[i].f_hi = x["det"], x["f_lo"], x["f_hi"]
                m[i].t_lo, m[i].t_hi = x.get("t_lo", 0.0), x.get("t_hi", 0.0)
            self._keep.append(m)
            d.masks, d.n_masks = m, len(masks)
        out = ffi.new("vn_data **")
        ll.check(lib.vn_data_open(d, out), "vn_data_open")
        self.ptr = ffi.gc(out[0], lib.vn_data_free)

    def layout_sha256(self):
        h = self.ll.ffi.new("char[]", 65)
        self.ll.check(self.ll.lib.vn_data_layout_sha256(self.ptr, h), "vn_data_layout_sha256")
        return self.ll.ffi.string(h).decode()


def counters_dict(ll, c):
    """vn_counters -> {'units': {name: n}, 'fft_calls': {class: n}, 'ns': {prim: ns}} (nonzero entries only)."""
    units = {name: int(c.u[i]) for i, name in enumerate(ll.unit_names) if c.u[i]}
    fft = {int(i): int(c.fft_calls[i]) for i in range(ll.consts["VN_FFT_NCLASS"]) if c.fft_calls[i]}
    ns = {name: float(c.ns[i]) for i, name in enumerate(ll.prim_names) if c.ns[i]}
    return {"units": units, "fft_calls": fft, "ns": ns}


def _np(ll, ptr, n, dtype):
    if n == 0 or ptr == ll.ffi.NULL:
        return np.zeros(0, dtype=dtype)
    return np.frombuffer(ll.ffi.buffer(ptr, n * np.dtype(dtype).itemsize), dtype=dtype).copy()


def _build_exec_opts(ll, nthreads=0, arena_bytes=0, flags=0, cert_plan_sha256=None, cert_data_sha256=None,
                     cert_K=None, checkpoint_dir=None, data_content_sha256=None, prep_cache_dir=None,
                     base_content_sha256=None, inject=None, backend=0):
    ffi = ll.ffi
    o = ffi.new("vn_exec_opts *")
    if isinstance(backend, str):
        backend = {"auto": 0, "scalar": 1, "avx2": 2, "gpu": 3, "cuda": 3}[backend.lower()]
    o.nthreads, o.arena_bytes, o.backend, o.flags = int(nthreads or 0), int(arena_bytes or 0), int(backend or 0), int(flags)
    keep = []
    if cert_plan_sha256:
        keep.append(ffi.new("char[]", cert_plan_sha256.encode()))
        o.cert_plan_sha256 = keep[-1]
    if cert_data_sha256:
        keep.append(ffi.new("char[]", cert_data_sha256.encode()))
        o.cert_data_sha256 = keep[-1]
    if cert_K is not None:
        keep.append(ffi.new("int64_t[]", [int(k) for k in cert_K]))
        o.cert_K = keep[-1]
    if checkpoint_dir:
        keep.append(ffi.new("char[]", str(checkpoint_dir).encode()))
        o.checkpoint_dir = keep[-1]
    if data_content_sha256:  # ABI 3 (I8)
        keep.append(ffi.new("char[]", data_content_sha256.encode()))
        o.data_content_sha256 = keep[-1]
    w2 = ffi.NULL
    if prep_cache_dir or inject:
        w2 = ffi.new("vn_x_exec_w2 *")
        if prep_cache_dir:
            keep.append(ffi.new("char[]", str(prep_cache_dir).encode()))
            w2.prep_cache_dir = keep[-1]
        if base_content_sha256:
            keep.append(ffi.new("char[]", str(base_content_sha256).encode()))
            w2.base_content_sha = keep[-1]
        if inject:
            injs = ffi.new("vn_x_injection[]", len(inject))
            for i, x in enumerate(inject):
                injs[i].f = float(x.get("f", x.get("f0", x.get("Freq", 0.0))))
                injs[i].fd = float(x.get("fd", x.get("f1dot", 0.0)))
                injs[i].fdd = float(x.get("fdd", x.get("f2dot", 0.0)))
                injs[i].h0 = float(x["h0"])
                injs[i].cosi = float(x["cosi"])
                injs[i].psi = float(x["psi"])
                injs[i].phi0 = float(x["phi0"])
                # test/injection-only extensions (opt-in; absent = cubic injector, bit-identical)
                injs[i].fddd = float(x.get("fddd", x.get("f3dot", 0.0)))
                if x.get("dphi") is not None and len(x["dphi"]) > 0:
                    tab = np.ascontiguousarray(x["dphi"], dtype=np.float64)
                    buf = ffi.new("double[]", len(tab))
                    ffi.memmove(buf, ffi.from_buffer(tab), tab.nbytes)
                    keep.append(buf)
                    injs[i].dphi = buf
                    injs[i].n_dphi = len(tab)
                    injs[i].dphi_t0 = float(x["dphi_t0"])
                    injs[i].dphi_dt = float(x["dphi_dt"])
            keep.append(injs)
            w2.inject = injs
            w2.n_inject = len(inject)
    return o, w2, keep


def _export_tile_result(ll, tile, r):
    ffi, lib = ll.ffi, ll.lib
    try:
        cand = ffi.new("vn_candidates *")
        cnt = ffi.new("vn_tile_counters *")
        conf = ffi.new("vn_conformance *")
        ll.check(lib.vn_tile_result_export(r, cand, cnt, conf), "vn_tile_result_export")
        c, n, K = cand[0], int(cand[0].n), int(cand[0].n_stages)
        cands = {"tile": np.full(n, int(c.tile), dtype=np.int64),
                 "f": _np(ll, c.f, n, np.float64), "fd": _np(ll, c.fd, n, np.float64),
                 "fdd": _np(ll, c.fdd, n, np.float64), "stat": _np(ll, c.stat, n, np.float32),
                 "chain": _np(ll, c.chain, n * K, np.float32).reshape(n, K),
                 "cluster": _np(ll, c.cluster, n, np.uint32), "flags": _np(ll, c.flags, n, np.uint32),
                 "cluster_size": _np(ll, c.cluster_size, n, np.int64),
                 "shift_id": _np(ll, c.shift_id, n, np.uint32)}
        k = cnt[0]
        counters = {"prep": counters_dict(ll, k.prep),
                    "stages": [counters_dict(ll, k.stage[i]) for i in range(k.n_stages)],
                    "wall_ns": float(k.wall_ns), "cpu_ns": float(k.cpu_ns), "peak_bytes": int(k.peak_bytes)}
        f = conf[0]
        Kst = int(f.n_stages)
        conformance = {name: [int(getattr(f, name)[i]) for i in range(Kst)]
                       for name in ("evaluated", "K_bound", "max_children", "m_bound", "survivors", "cap_overflows",
                                    "clusters_declared")}
        conformance["x_used"] = [float(f.x_used[i]) for i in range(Kst)]
        conformance["dof_used"] = [int(f.dof_used[i]) for i in range(Kst)] if hasattr(f, "dof_used") else [0] * Kst
        conformance.update({name: bool(getattr(f, name)) for name in
                            ("plan_hash_ok", "data_hash_ok", "counts_ok", "thresholds_ok", "certified")})
        conformance["seed"] = int(f.seed)
        resumed = bool(lib.vn_x_tile_result_resumed(r))
        pass_reused = bool(lib.vn_x_tile_result_pass_reused(r)) if hasattr(lib, "vn_x_tile_result_pass_reused") else False
    finally:
        lib.vn_tile_result_free(r)
    return {"tile": int(tile), "resumed": resumed, "pass_reused": pass_reused, "candidates": cands,
            "counters": counters, "conformance": conformance}


def execute_tile(ll, plan, data, tile, nthreads=0, arena_bytes=0, flags=0, cert_plan_sha256=None,
                 cert_data_sha256=None, cert_K=None, checkpoint_dir=None, data_content_sha256=None,
                 prep_cache_dir=None, base_content_sha256=None, inject=None, backend=0):
    """Run one tile; returns {'tile', 'resumed', 'pass_reused', 'candidates': {name: ndarray}, 'counters': {...},
    'conformance': {...}} with every array copied out of the C result."""
    ffi, lib = ll.ffi, ll.lib
    o, w2, keep = _build_exec_opts(ll, nthreads, arena_bytes, flags, cert_plan_sha256, cert_data_sha256, cert_K,
                                   checkpoint_dir, data_content_sha256, prep_cache_dir, base_content_sha256, inject, backend)
    out = ffi.new("vn_tile_result **")
    if w2 != ffi.NULL:
        ll.check(lib.vn_x_execute_tile_w2(plan.ptr, data.ptr if data is not None else ffi.NULL, tile, o, w2, out),
                 f"vn_x_execute_tile_w2(tile {tile})")
    else:
        ll.check(lib.vn_execute_tile(plan.ptr, data.ptr if data is not None else ffi.NULL, tile, o, out),
                 f"vn_execute_tile(tile {tile})")
    del keep
    return _export_tile_result(ll, tile, out[0])


def execute_tiles(ll, plan, data, tiles, nthreads=0, arena_bytes=0, flags=0, cert_plan_sha256=None,
                  cert_data_sha256=None, cert_K=None, checkpoint_dir=None, data_content_sha256=None,
                  prep_cache_dir=None, base_content_sha256=None, inject=None, tile_workers=0, inner_threads=0, backend=0):
    """Run a batch of tiles in-process using C/OpenMP tile parallelism, returning results in the input tile order."""
    tiles = [int(t) for t in tiles]
    if not tiles:
        return []
    ffi, lib = ll.ffi, ll.lib
    o, w2, keep = _build_exec_opts(ll, nthreads, arena_bytes, flags, cert_plan_sha256, cert_data_sha256, cert_K,
                                   checkpoint_dir, data_content_sha256, prep_cache_dir, base_content_sha256, inject, backend)
    tarr = ffi.new("int64_t[]", tiles)
    outs = ffi.new("vn_tile_result *[]", len(tiles))
    ll.check(lib.vn_x_execute_tiles(plan.ptr, data.ptr if data is not None else ffi.NULL, tarr, len(tiles), o, w2,
                                    int(tile_workers or 0), int(inner_threads or 0), outs),
             f"vn_x_execute_tiles({len(tiles)} tiles)")
    del keep
    results = []
    try:
        for i, t in enumerate(tiles):
            r = outs[i]
            outs[i] = ffi.NULL
            results.append(_export_tile_result(ll, t, r))
    finally:
        for i in range(len(tiles)):
            if outs[i] != ffi.NULL:
                lib.vn_tile_result_free(outs[i])
                outs[i] = ffi.NULL
    return results


def _stats_to_dict(s):
    return {
        "n_tiles": int(s.n_tiles),
        "mode": int(s.mode),
        "batch_size": int(s.batch_size),
        "double_buffered": bool(s.double_buffered),
        "n_stage_evictions": int(s.n_stage_evictions),
        "wall_ms": float(s.wall_ms),
        "prep_ms": float(s.prep_ms),
        "spectra_ms": float(s.spectra_ms),
        "combine_ms": float(s.combine_ms),
        "select_ms": float(s.select_ms),
        "children_ms": float(s.children_ms),
        "h2d_ms": float(s.h2d_ms),
        "d2h_ms": float(s.d2h_ms),
        "exposed_xfer_ms": float(s.exposed_xfer_ms),
        "compute_ms": float(s.compute_ms),
        "h2d_bytes": int(s.h2d_bytes),
        "d2h_bytes": int(s.d2h_bytes),
        "vram_peak_bytes": int(s.vram_peak_bytes),
        "vram_budget_bytes": int(s.vram_budget_bytes),
    }


def gpu_exec_last_stats(ll):
    s = ll.ffi.new("vn_gpu_exec_stats *")
    ll.lib.vn_gpu_exec_last_stats(s)
    return _stats_to_dict(s[0])


def gpu_tile_vram_est(ll, plan, data=None, tile=0):
    e = ll.ffi.new("vn_gpu_vram_est *")
    ll.check(ll.lib.vn_gpu_plan_tile_vram_est(plan.ptr, data.ptr if data is not None else ll.ffi.NULL, int(tile), e),
             "vn_gpu_plan_tile_vram_est")
    v = e[0]
    return {
        "sft_bytes": int(v.sft_bytes),
        "bs_bytes": int(v.bs_bytes),
        "peak_spectra_bytes": int(v.peak_spectra_bytes),
        "scratch_bytes": int(v.scratch_bytes),
        "total_peak_bytes": int(v.total_peak_bytes),
        "budget_bytes": int(v.budget_bytes),
        "fits_budget": bool(v.fits_budget),
        "can_double_buffer": bool(v.can_double_buffer),
        "recommended_batch": int(v.recommended_batch),
        "recommended_df_hz": float(v.recommended_df_hz),
        "recommended_dfd": float(v.recommended_dfd),
    }


def execute_tiles_gpu(ll, plan, data, tiles, nthreads=1, arena_bytes=0, flags=0, cert_plan_sha256=None,
                      cert_data_sha256=None, cert_K=None, checkpoint_dir=None, data_content_sha256=None):
    """Execute multiple tiles via the 2-stream pipelined + batched GPU executor; returns (results, stats)."""
    ffi, lib = ll.ffi, ll.lib
    tlist = [int(t) for t in tiles]
    n_t = len(tlist)
    if n_t == 0:
        return [], {}
    o, _w2, keep = _build_exec_opts(ll, nthreads=nthreads, arena_bytes=arena_bytes, flags=flags,
                                    cert_plan_sha256=cert_plan_sha256, cert_data_sha256=cert_data_sha256,
                                    cert_K=cert_K, checkpoint_dir=checkpoint_dir,
                                    data_content_sha256=data_content_sha256, backend="gpu")
    c_tiles = ffi.new("int64_t[]", tlist)
    c_outs = ffi.new("vn_tile_result *[]", n_t)
    c_stats = ffi.new("vn_gpu_exec_stats *")
    ll.check(lib.vn_gpu_execute_tiles(plan.ptr, data.ptr if data is not None else ffi.NULL,
                                      c_tiles, n_t, o, c_outs, c_stats),
             f"vn_gpu_execute_tiles({n_t} tiles)")
    del keep
    results = []
    try:
        for i, t in enumerate(tlist):
            r = c_outs[i]
            c_outs[i] = ffi.NULL
            results.append(_export_tile_result(ll, t, r))
    finally:
        for i in range(n_t):
            if c_outs[i] != ffi.NULL:
                lib.vn_tile_result_free(c_outs[i])
                c_outs[i] = ffi.NULL
    return results, _stats_to_dict(c_stats[0])
