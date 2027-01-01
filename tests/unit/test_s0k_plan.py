# SPDX-License-Identifier: GPL-3.0-or-later
"""Stage-0 kernels (INCOH_DIRECT impl "s0k", opt-in): plan-level checks.
- A real-executor sub-box tile of an sc_bcc plan gives the same per-stage counts, candidates and stage-0 survivor
  digests (indices + fp32 statistic bits, VERNIER_S0K_DIGEST) with impl "s0k" as with the default kernel: q0 = 1
  (kb_scbcc_tile, N = 54), 1 and 3 threads (q0 = 2, 3 are covered by tests/unit/test_s0k.c).
- Planner knob s0k: conform_s0k names the impl on the integer-stride stage 0 only, the RAM estimate counts the code
  copy, plan_cost applies the measured combine factor; all no-ops by default."""
import copy
import json
import sys
from pathlib import Path

import pytest

from vernier import impls
from vernier import plan as planmod
from vernier import planner_shapes as S
from vernier import price_rows as PR

ROOT = Path(__file__).resolve().parents[2]
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

PLANS = {"q1": ROOT / "tests/unit/data/planbox/kb_scbcc_tile.plan.json"}


_TILE_SCRIPT = r"""
import copy, json, os, sys
sys.path.insert(0, os.environ["S0K_TEST_DIR"])
import numpy as np
from vernier import lowlevel, plan as planmod
import _subbox as subbox
from test_omp_nested_list import _synthetic
ll = lowlevel.load(os.environ.get("VERNIER_LIB") or None)
full = json.load(open(sys.argv[1]))
t = lowlevel.Plan(ll, planmod.canonical_bytes(full)).tile(0)
base = subbox.derive_tile_slice(full, t, t["f"][0] + 0.25 * (t["f"][1] - t["f"][0]), float(sys.argv[2]))
s0k = copy.deepcopy(base)
s0k["stages"][0]["combine"]["impl"] = "s0k"
ref = copy.deepcopy(base)
ref["stages"][0]["combine"]["impl"] = "ref"
planmod.validate(s0k); planmod.validate(ref)
out = []
for name, p, env in (("off", base, "0"), ("default", base, None), ("impl_s0k", s0k, None), ("impl_ref", ref, None),
                     ("env_on_ref", ref, "1")):
    if env is None:
        os.environ.pop("VERNIER_S0K", None)
    else:
        os.environ["VERNIER_S0K"] = env
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    data = lowlevel.Data(ll, _synthetic(p, cp.tile(0), seed=11))
    for nt in (1, 3):
        sys.stderr.write("RUN %s %d\n" % (name, nt)); sys.stderr.flush()
        r = lowlevel.execute_tile(ll, cp, data, 0, nthreads=nt, flags=1)
        c = r["conformance"]
        cand = {k: np.asarray(v).tobytes().hex() for k, v in sorted((r.get("candidates") or {}).items())}
        out.append({"name": name, "nt": nt, "ev": [int(x) for x in c["evaluated"]],
                    "sv": [int(x) for x in c["survivors"]], "cand": cand})
print(json.dumps(out))
"""


@pytest.mark.parametrize("which,width", [("q1", 0.004)])   # q0 = 2, 3: tests/unit/test_s0k.c (b1e22 tiles are too slow)
def test_s0k_tile_identical_to_default(which, width):
    """Fresh process with VERNIER_FFTW_MODE=estimate (FFTW planning is process-global and adaptive by default: plans of
    another rounding class can appear between runs of one process) and VERNIER_S0K_DIGEST=1: the previous kernels
    (VERNIER_S0K=0, impl "ref") and the s0k kernels (default, impl "s0k", VERNIER_S0K=1 over impl "ref"), 1 and 3 threads, give
    identical counts, candidates and stage-0 survivor digests (indices + fp32 statistic bits); the kernel used is
    checked on each run."""
    import os
    import subprocess
    env = dict(os.environ, VERNIER_FFTW_MODE="estimate", VERNIER_S0K_DIGEST="1", OMP_NUM_THREADS="3",
               S0K_TEST_DIR=str(Path(__file__).resolve().parent),
               PYTHONPATH=os.pathsep.join([str(ROOT / "python"), os.environ.get("PYTHONPATH", "")]))
    env.pop("VERNIER_S0K", None)
    r = subprocess.run([sys.executable, "-c", _TILE_SCRIPT, str(PLANS[which]), str(width)], env=env,
                       capture_output=True, text=True, timeout=600)
    assert r.returncode == 0, r.stderr[-3000:]
    runs = json.loads(r.stdout.strip().splitlines()[-1])
    dig, cur = {}, None
    for l in r.stderr.splitlines():
        if l.startswith("RUN "):
            cur = tuple(l.split()[1:3])
        elif l.startswith("S0KDIGEST") and cur is not None:
            dig.setdefault(cur, []).append(tuple(l.split()[1:]))
    ref = runs[0]
    assert ref["ev"][0] > 0 and ref["sv"][0] > 0
    d0 = dig[("off", "1")]
    assert d0 and all(x[0] == "0" for x in d0)
    for x in runs:
        key = (x["name"], str(x["nt"]))
        assert x["ev"] == ref["ev"] and x["sv"] == ref["sv"] and x["cand"] == ref["cand"], key
        d = dig[key]
        assert [y[1:] for y in d] == [y[1:] for y in d0], key
        assert all(y[0] == ("0" if x["name"] in ("off", "impl_ref") else "1") for y in d), key


def test_s0k_knob_ram_and_price():
    p = json.loads(PLANS["q1"].read_text())
    assert impls.s0k_stage_q0(p["stages"][0]) == 1 and not any(impls.s0k_stage_q0(st) for st in p["stages"][1:])
    q = copy.deepcopy(p)
    S.conform_s0k(q)
    assert q == p                                         # default (s0k on): no-op
    with S.s0k_set(False):
        S.conform_s0k(q)
    assert q["stages"][0]["combine"]["impl"] == "ref"     # knob off: the previous kernels
    assert all("impl" not in st["combine"] for st in q["stages"][1:])
    assert impls.s0k_stage_q0(q["stages"][0]) == 0
    planmod.validate(q)
    r_on, r_off = S.estimate_ram_bytes(p), S.estimate_ram_bytes(q)
    assert r_on >= r_off                                  # the peak provider may be a later (fine) one
    assert S.s0k_code_bytes(54, 3, 10000, 1) == 54 * 3 * ((10000 + 2 * S.S0K_PAD + 31) // 32 * 32) * 2
    assert PR.s0k_combine_factor(p, 0) == 1.0              # price factor: opt-in (knob s0k_price)
    with PR.s0k_price_set(True):
        assert 0.0 < PR.s0k_combine_factor(p, 0) < 1.0
        assert PR.s0k_combine_factor(q, 0) == 1.0
        assert PR.s0k_combine_factor(p, 1) == 1.0
    q3 = json.loads((ROOT / "tests/data/plans/b1e22.plan.json").read_text())["stages"][0]   # bcc, q0 = 3, N = 34
    assert impls.s0k_stage_q0(q3) == 0                    # default: q0 = 1 only
    q3["combine"]["impl"] = "s0k"
    assert impls.s0k_stage_q0(q3) == 3                    # opt-in on q0 = 2, 3
    one = copy.deepcopy(p)                                # explicit impl "s0k" = the default
    one["stages"][0]["combine"]["impl"] = "s0k"
    assert impls.s0k_stage_q0(one["stages"][0]) == 1
