# SPDX-License-Identifier: GPL-3.0-or-later
"""Python API. High level: plan, certify, run, calibrate. Low level: the C library.

The low-level layer is vernier.lowlevel (cffi, API mode with an ABI-mode fallback; one function per entry point of
include/vernier.h). load_library() keeps a ctypes handle for callers that need direct ABI access.
The library is found via $VERNIER_LIB, then build/libvernier.so next to the source tree.
"""
import ctypes
import os
from pathlib import Path

_LIB = None


class _BuildInfo(ctypes.Structure):
    _fields_ = [("abi", ctypes.c_int), ("version", ctypes.c_char_p), ("avx2", ctypes.c_int),
                ("openmp", ctypes.c_int), ("fftw", ctypes.c_int), ("callgrind", ctypes.c_int),
                ("fftw_version", ctypes.c_char_p), ("cflags", ctypes.c_char_p)]


def library_path():
    p = os.environ.get("VERNIER_LIB")
    if p:
        return Path(p)
    return Path(__file__).resolve().parents[2] / "build" / "libvernier.so"


def load_library(path=None):
    """Compatibility helper: a ctypes handle (vn_build, vn_strerror, vn_unit_name typed). Prefer lowlevel()."""
    global _LIB
    if _LIB is None or path is not None:
        lib = ctypes.CDLL(str(path or library_path()))
        lib.vn_build.restype = _BuildInfo
        lib.vn_strerror.restype = ctypes.c_char_p
        lib.vn_strerror.argtypes = [ctypes.c_int]
        lib.vn_unit_name.restype = ctypes.c_char_p
        lib.vn_unit_name.argtypes = [ctypes.c_int]
        _LIB = lib
    return _LIB


def lowlevel(path=None):
    """The cffi handle (vernier.lowlevel.LowLevel) of the library."""
    from . import lowlevel as _ll
    return _ll.load(path)


def build_info():
    return lowlevel().build_info()


def unit_names_c():
    return list(lowlevel().unit_names)


def plan(box, data_layout, budget, **kw):
    """Plan and certify a design for a compute budget."""
    from . import planner
    return planner.plan(box, data_layout, budget, **kw)


def certify(plan, data_layout=None, **kw):
    """Certify a plan that carries a model block (vernier.cert.certify); returns a vernier-cert/1 document."""
    from . import cert
    return cert.certify(plan, data_layout, **kw)


def run(plan, data=None, certificate=None, nthreads=None, processes=None, out_dir=None, uncertified=False, **kw):
    """Execute a plan: hash checks, tiles over a process pool, merge, conformance, run report (vernier.run.run)."""
    from .run import run as _run
    return _run(plan, data, certificate, nthreads=nthreads, processes=processes, out_dir=out_dir,
                uncertified=uncertified, **kw)


def calibrate(host_tag=None, quick=False):
    from . import prices
    return prices.calibrate(host_tag, quick)

