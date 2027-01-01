# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression (CUDA error 700): the first execution of a newly made cuFFT plan must be ordered after plan-creation work.

cuFFT (re)builds library-global device state (a __device__ pointer to its shared twiddle tables) while a plan is made,
with work on the LEGACY default stream. Vernier's stream_compute is cudaStreamNonBlocking, so it is not ordered with
that stream; before the fix the first FFT of a new plan could read a stale table pointer (intermittent
cudaErrorIllegalAddress in vector_fft on fr_pt_hp10, most often when plans were rebuilt under VRAM pressure).
vn_gpu_cufft_plan_get_strided now makes stream_compute wait on an event recorded on the legacy stream after each new
plan (device-side wait, no host block; cache hits are untouched).

The test is deterministic: VN_GPU_FUZZ bit 128 enqueues a long spin kernel on the legacy stream right after a plan is
made. With the ordering edge, stream_compute is still busy (cudaErrorNotReady) when plan_get returns; without it, the
stream is idle. A second lookup of the same plan (cache hit) must not add a wait.
"""
import json
import os
import subprocess
import sys

import pytest

from vernier import lowlevel

pytestmark = pytest.mark.gpu

_CHILD = r"""
import ctypes, json, sys
lib = ctypes.CDLL(sys.argv[1])
rt = ctypes.CDLL("libcudart.so.13")          # already loaded as a dependency of libvernier
lib.vn_gpu_stream_compute.restype = ctypes.c_void_p
rt.cudaStreamQuery.argtypes = [ctypes.c_void_p]
assert lib.vn_gpu_ensure_init() == 0
s = lib.vn_gpu_stream_compute()
plan = ctypes.c_int(0)
CUFFT_FORWARD = -1
st1 = lib.vn_gpu_cufft_plan_get(ctypes.c_int64(1280), ctypes.c_int32(486), ctypes.c_int(CUFFT_FORWARD),
                                ctypes.byref(plan))
q_new = rt.cudaStreamQuery(ctypes.c_void_p(s))   # 600 = cudaErrorNotReady (waits on the legacy-stream spin)
sync1 = lib.vn_gpu_sync()
st2 = lib.vn_gpu_cufft_plan_get(ctypes.c_int64(1280), ctypes.c_int32(486), ctypes.c_int(CUFFT_FORWARD),
                                ctypes.byref(plan))
q_hit = rt.cudaStreamQuery(ctypes.c_void_p(s))   # cache hit: no new wait, stream idle (0)
sync2 = lib.vn_gpu_sync()
print(json.dumps({"st1": st1, "q_new": q_new, "sync1": sync1, "st2": st2, "q_hit": q_hit, "sync2": sync2}))
"""


def _gpu_ll():
    ll = lowlevel.load()
    if not hasattr(ll.lib, "vn_gpu_available") or ll.lib.vn_gpu_available() != 1:
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def test_gpu_new_cufft_plan_ordered_after_legacy_stream_setup():
    ll = _gpu_ll()
    env = dict(os.environ, VN_GPU_FUZZ="400000,128")   # 0.4 s spin on the legacy stream after each new plan
    out = subprocess.run([sys.executable, "-c", _CHILD, str(ll.path)], env=env, capture_output=True, text=True,
                         timeout=120)
    assert out.returncode == 0, out.stderr
    r = json.loads(out.stdout.strip().splitlines()[-1])
    assert r["st1"] == 0 and r["st2"] == 0 and r["sync1"] == 0 and r["sync2"] == 0, r
    assert r["q_new"] == 600, f"stream_compute not ordered after cuFFT plan-creation work on the legacy stream: {r}"
    assert r["q_hit"] == 0, f"a cached plan must not add a wait: {r}"
