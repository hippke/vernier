# SPDX-License-Identifier: GPL-3.0-or-later
"""Packaging, lazy-import speed, package-data atlas, and env override tests (M5)."""
import json
import os
import subprocess
import sys
import tomllib
from pathlib import Path

from vernier import api, lowlevel, planner_atlas

ROOT = Path(__file__).resolve().parents[2]


def test_import_vernier_is_lazy_and_fast():
    """`import vernier` must stay lazy (no numpy/scipy import) and complete well under 20 ms."""
    code = (
        "import sys, time; "
        "t0 = time.perf_counter(); import vernier; dt_ms = (time.perf_counter() - t0) * 1e3; "
        "loaded = [m for m in ('numpy', 'scipy', 'mpmath', 'flint') if m in sys.modules]; "
        "print(f'{dt_ms:.2f}|{','.join(loaded)}|{len(vernier.__all__)}')"
    )
    env = dict(os.environ, PYTHONPATH=str(ROOT / "python"))
    # Warm filesystem cache once, then measure median of 3 runs
    times = []
    for _ in range(4):
        r = subprocess.run([sys.executable, "-S", "-c", code], capture_output=True, text=True, env=env, check=True)
        dt_s, loaded, n_all = r.stdout.strip().split("|")
        assert loaded == "", f"eager heavy imports on `import vernier`: {loaded}"
        assert int(n_all) >= 15
        times.append(float(dt_s))
    med = sorted(times[1:])[1]
    assert med < 20.0, f"`import vernier` took {med:.2f} ms (target < 20 ms)"


def test_atlas_package_data_and_env_override(tmp_path, monkeypatch):
    default_p = planner_atlas.default_atlas_path()
    assert default_p.is_file()
    assert default_p.name == "frontier.jsonl"
    assert default_p.parent.name == "data"

    # VERNIER_ATLAS override works dynamically
    custom = tmp_path / "custom.jsonl"
    row = {"id": "custom-1", "shape": "azf_zoom", "certified": False, "D": 1.0, "C_incl": 1e9, "C_excl": 1e9}
    custom.write_text(json.dumps(row) + "\n")
    monkeypatch.setenv("VERNIER_ATLAS", str(custom))
    assert planner_atlas.default_atlas_path() == custom
    rows = planner_atlas.load_atlas()
    assert len(rows) == 1 and rows[0]["id"] == "custom-1"


def test_vernier_lib_override(monkeypatch, tmp_path):
    fake = tmp_path / "libvernier_custom.so"
    monkeypatch.setenv("VERNIER_LIB", str(fake))
    assert lowlevel.library_path() == fake
    assert api.library_path() == fake


def test_pyproject_extras_and_package_data():
    doc = tomllib.loads((ROOT / "pyproject.toml").read_text())
    opt = doc["project"]["optional-dependencies"]
    assert "pandas" in opt and any("pandas" in x for x in opt["pandas"])
    assert "lal" in opt and any("lalsuite" in x for x in opt["lal"])
    pkg_data = doc["tool"]["setuptools"]["package-data"]["vernier"]
    assert "data/frontier.jsonl" in pkg_data
