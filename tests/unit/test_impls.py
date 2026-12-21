# SPDX-License-Identifier: GPL-3.0-or-later
"""ABI 3 (PANEL P1): kernel implementation registry: Python mirror = C table; plan `impl` fields decode in both
decoders ("default" everywhere, unknown names rejected); the decoded ids."""
import pytest

from vernier import impls, lowlevel, plan as planmod

from test_exec_run import mock_plan


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def test_python_mirror_equals_c_registry(ll):
    ffi, lib = ll.ffi, ll.lib
    k, v, i = ffi.new("const char **"), ffi.new("const char **"), ffi.new("const char **")
    d, n_ = ffi.new("int32_t *"), ffi.new("int32_t *")
    n = lib.vn_impl_registry(-1, k, v, i, d, n_)
    rows = []
    for j in range(n):
        lib.vn_impl_registry(j, k, v, i, d, n_)
        rows.append((ffi.string(k[0]).decode(), ffi.string(v[0]).decode(), ffi.string(i[0]).decode(),
                     impls.DEVICES[d[0]], n_[0]))
    assert tuple(rows) == tuple(impls.REGISTRY)
    for kernel, variant, name, dev, idx in impls.REGISTRY:
        assert lib.vn_impl_id(kernel.encode(), variant.encode(), name.encode()) == idx
        assert impls.DEVICES[lib.vn_impl_device(kernel.encode(), variant.encode(), idx)] == dev
    assert lib.vn_impl_id(b"INCOH_DIRECT", b"row", b"default") == 0
    assert ffi.string(lib.vn_impl_name(b"spectra", b"fstat_seg", 0)) == b"default"
    assert lib.vn_impl_count(b"pass", b"wls") == 1 + sum(1 for r in impls.REGISTRY if r[:2] == ("pass", "wls"))
    assert lib.vn_impl_id(b"INCOH_DIRECT", b"row", b"no_such_impl") == -1


def _both(ll, p):
    try:
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    except lowlevel.VernierError:
        cp = None
    try:
        planmod.validate(p)
        py = True
    except Exception:
        py = False
    return cp, py


def test_plan_impl_fields(ll):
    p = mock_plan()
    p["prep"]["resampler"]["impl"] = "default"
    p["spectra"][0]["impl"] = "default"
    p["stages"][0]["combine"]["impl"] = "default"
    cp, py = _both(ll, p)
    assert cp is not None and py
    assert cp.stage(0).combine.impl == 0 and cp.spectra(0).impl == 0 and cp.prep().resampler_impl == 0
    for where in ("prep", "spectra", "combine"):
        q = mock_plan()
        tgt = {"prep": q["prep"]["resampler"], "spectra": q["spectra"][0], "combine": q["stages"][0]["combine"]}[where]
        tgt["impl"] = "no_such_impl"
        cp, py = _both(ll, q)
        assert cp is None and py is False, where
    q = mock_plan()
    q["stages"][0]["combine"]["impl"] = "Bad-Name"
    assert _both(ll, q) == (None, False)


def test_price_table_kernels_p2():
    """A derived price table carries the shape-resolved `kernels` entries and validates (prices-1)."""
    import json
    from pathlib import Path
    from vernier import bench, prices
    ref_p = Path(__file__).resolve().parents[2] / "tests/data/prices/bench_prices_ref.json"
    if not ref_p.is_file():
        pytest.skip("no reference prices file")
    doc = json.loads(ref_p.read_text())
    tab = bench.derived_price_table(doc, "1")
    assert tab["kernels"] and all(k["ns"] > 0 for k in tab["kernels"])
    prices.check_table(tab)
    bad = dict(tab, kernels=[dict(tab["kernels"][0], impl="Bad-Name")])
    with pytest.raises(Exception):
        prices.check_table(bad)
