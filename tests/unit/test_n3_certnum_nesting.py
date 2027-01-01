# SPDX-License-Identifier: GPL-3.0-or-later
"""Nested-cell check, N3 part: the tree law's pair value on a finer NESTED (a, b) cell grid is >= the family-grid value.

The N3 joint law (tools/cert_n3_joint.py, tools/cert_n3_psi.py: `pair_value` / `pair_value_psi`, nested in `certify`)
takes, per residue pair, the minimum over split columns j and both orientations of
    mean_c clip((sum_{k<j} col_X + straddle_j + sum_{k>j} col_Y) / NC - m(c), 0).
With VERNIER_N3_CERTNUM_NC = 32 / 64 every fine cell lies in one family (16 x 16) cell and its per-cell power dominates
the parent's (smaller amplitude interval, Lemma S7 / S8). The claim: the minimum over the finer split set is >= the coarse
minimum. A fine split column inside coarse column J sees fine X / Y / min(X, Y) cells that dominate the coarse ones, and
the X cells left of it / Y cells right of it inside J dominate the coarse straddle min(X_J, Y_J).

The test runs the certifiers' OWN pair functions (extracted from the source with ast, no copy) on synthetic cell-power
arrays: a coarse grid, and fine grids that replicate each coarse cell (k x k) and add non-negative increments."""
import ast
import os

import numpy as np
import pytest

TOOLS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools")
pytestmark = pytest.mark.skipif(not os.path.isfile(os.path.join(TOOLS, "cert_n3_joint.py")),
                                reason="offline N3 certifiers (tools/) are not part of the package tree")


def _nested_fn(fname, name, glb):
    """Compile the function `name` nested in certify() of tools/<fname> as a standalone function (closure names in glb)."""
    src = open(os.path.join(TOOLS, fname)).read()
    tree = ast.parse(src)
    cert = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "certify")
    fn = next(n for n in ast.walk(cert) if isinstance(n, ast.FunctionDef) and n.name == name)
    mod = ast.Module(body=[fn], type_ignores=[])
    ns = dict(glb)
    exec(compile(mod, f"{fname}:{name}", "exec"), ns)
    return ns[name]


def _refine(P, k, rng, scale):
    """Fine grid nested in P (NC, NC, L): each coarse cell -> k x k fine cells = parent + non-negative increment, <= 1."""
    F = np.repeat(np.repeat(P, k, axis=0), k, axis=1)
    if scale > 0:
        F = np.minimum(1.0, F + scale * rng.random(F.shape))
    return F


@pytest.mark.parametrize("fname", ["cert_n3_joint.py", "cert_n3_psi.py"])
@pytest.mark.parametrize("k", [2, 4])
@pytest.mark.parametrize("scale", [0.0, 0.05])
def test_finer_nested_split_min_ge_coarse(fname, k, scale):
    rng = np.random.default_rng(20261226 + k)
    NC = 16
    pv16 = _nested_fn(fname, "pair_value", {"np": np, "NC": NC})
    pvf = _nested_fn(fname, "pair_value", {"np": np, "NC": NC * k})
    worst = np.inf
    for _ in range(40):
        # monotone-in-c power tables (as the certifier's: power nondecreasing along the 400 c-grid columns), random levels
        A = np.sort(rng.random((NC, NC, 400)), axis=2)
        B = np.sort(rng.random((NC, NC, 400)), axis=2)
        m = 0.5 * rng.random(400)
        v16 = pv16(A, B, m)
        vf = pvf(_refine(A, k, rng, scale), _refine(B, k, rng, scale), m)
        worst = min(worst, vf - v16)
        assert vf >= v16 - 1e-12, (fname, k, scale, vf, v16)
    if scale == 0.0:
        # pure replication: equal cells, the extra split columns can only add straddle-free mass
        assert worst >= -1e-12


@pytest.mark.parametrize("k", [2, 4])
def test_finer_nested_split_min_ge_coarse_psi_grid(k):
    """pair_value_psi (psi-cell version on the u grid, gathered at gidx) under the same nesting."""
    rng = np.random.default_rng(7 + k)
    NC, Mg, N = 16, 24, 3
    gidx = rng.integers(0, Mg + 1, size=(400, N))
    pv16 = _nested_fn("cert_n3_psi.py", "pair_value_psi", {"np": np, "NC": NC, "gidx": gidx})
    pvf = _nested_fn("cert_n3_psi.py", "pair_value_psi", {"np": np, "NC": NC * k, "gidx": gidx})
    for _ in range(40):
        A = np.sort(rng.random((NC, NC, Mg + 1)), axis=2)
        B = np.sort(rng.random((NC, NC, Mg + 1)), axis=2)
        m = 0.5 * rng.random((400, N))
        assert pvf(_refine(A, k, rng, 0.05), _refine(B, k, rng, 0.05), m) >= pv16(A, B, m) - 1e-12


def test_violated_without_dominance():
    """Control: if a fine cell were allowed BELOW its parent, the finer minimum can drop (the test detects it)."""
    rng = np.random.default_rng(3)
    NC, k = 16, 2
    pv16 = _nested_fn("cert_n3_joint.py", "pair_value", {"np": np, "NC": NC})
    pvf = _nested_fn("cert_n3_joint.py", "pair_value", {"np": np, "NC": NC * k})
    drops = 0
    for _ in range(40):
        A = np.sort(rng.random((NC, NC, 400)), axis=2)
        B = np.sort(rng.random((NC, NC, 400)), axis=2)
        m = 0.3 * rng.random(400)
        Af = np.maximum(0.0, _refine(A, k, rng, 0.0) - 0.2 * rng.random((NC * k, NC * k, 400)))
        Bf = np.maximum(0.0, _refine(B, k, rng, 0.0) - 0.2 * rng.random((NC * k, NC * k, 400)))
        drops += pvf(Af, Bf, m) < pv16(A, B, m) - 1e-9
    assert drops > 0
