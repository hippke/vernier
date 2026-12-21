# SPDX-License-Identifier: GPL-3.0-or-later
"""The C library loads from Python, and the C unit names equal the catalogue (units.json)."""
from vernier import ABI_VERSION, api, prices
import pytest

pytestmark = pytest.mark.smoke


def test_build_info():
    b = api.build_info()
    assert b["abi"] == ABI_VERSION
    assert b["avx2"] is True


def test_unit_names_match_catalogue():
    assert api.unit_names_c() == prices.unit_names()


def test_strerror():
    assert api.load_library().vn_strerror(1).decode().startswith("VN_ENOTIMPL")
