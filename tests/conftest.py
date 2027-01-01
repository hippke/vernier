# SPDX-License-Identifier: GPL-3.0-or-later
import json
import os
import signal
import sys
import threading
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "python") not in sys.path:
    sys.path.insert(0, str(ROOT / "python"))

# The suite never picks up a machine's installed FFTW wisdom (~/.cache/vernier/fftw); plans stay consistent
# (adaptive ESTIMATE -> MEASURE). test_fftplan_wisdom.py sets its own environment per subprocess.
os.environ.setdefault("VERNIER_FFTW_WISDOM", "none")

DEFAULT_TIMEOUT_S = int(os.environ.get("VERNIER_TEST_TIMEOUT_S", "60"))
SLOW_TIMEOUT_S = int(os.environ.get("VERNIER_SLOW_TIMEOUT_S", "600"))
GPU_TIMEOUT_S = int(os.environ.get("VERNIER_GPU_TIMEOUT_S", "120"))


class VernierTestTimeout(BaseException):
    """Per-test timeout of the SIGALRM fallback. A BaseException, so code under test that catches Exception (the
    planner's candidate loops) cannot swallow it and silently change its results; pytest reports it."""


def _item_timeout(item) -> int:
    m = item.get_closest_marker("timeout")
    if m is not None and m.args:
        return int(m.args[0])
    if item.get_closest_marker("slow") is not None:
        return SLOW_TIMEOUT_S
    if item.get_closest_marker("gpu") is not None:
        return GPU_TIMEOUT_S
    return DEFAULT_TIMEOUT_S


def pytest_collection_modifyitems(config, items):
    """Ensure slow/gpu tests receive appropriate per-test timeouts when pytest-timeout is active."""
    if not config.pluginmanager.hasplugin("timeout"):
        return
    for item in items:
        if item.get_closest_marker("timeout") is not None:
            continue
        if item.get_closest_marker("slow") is not None:
            item.add_marker(pytest.mark.timeout(SLOW_TIMEOUT_S))
        elif item.get_closest_marker("gpu") is not None:
            item.add_marker(pytest.mark.timeout(GPU_TIMEOUT_S))


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_call(item):
    """Fallback SIGALRM per-test timeout when pytest-timeout is not installed."""
    use_fallback = (
        not item.config.pluginmanager.hasplugin("timeout")
        and hasattr(signal, "SIGALRM")
        and threading.current_thread() is threading.main_thread()
    )
    if not use_fallback:
        yield
        return

    secs = _item_timeout(item)
    if secs <= 0:
        yield
        return

    def _raise_timeout(signum, frame):
        raise VernierTestTimeout(f"test exceeded {secs}s timeout (fallback SIGALRM): {item.nodeid}")

    prev_handler = signal.signal(signal.SIGALRM, _raise_timeout)
    prev_timer = signal.setitimer(signal.ITIMER_REAL, float(secs))
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0.0)
        signal.signal(signal.SIGALRM, prev_handler)
        if prev_timer[0] > 0.0:
            signal.setitimer(signal.ITIMER_REAL, prev_timer[0], prev_timer[1])


# ---- Session-scoped shared fixtures ---------------------------------------------------------------------------------
@pytest.fixture(scope="session")
def vernier_lib():
    """Shared loaded libvernier handle (one dlopen/cffi load per worker process)."""
    from vernier import lowlevel

    return lowlevel.load()


@pytest.fixture(scope="session")
def gpu_available(vernier_lib):
    """True when libvernier.so was compiled with GPU=1 and a CUDA device is usable."""
    return bool(hasattr(vernier_lib.lib, "vn_gpu_available") and vernier_lib.lib.vn_gpu_available() == 1)


@pytest.fixture(scope="session")
def atlas_rows():
    """Pristine read-only atlas rows loaded once from atlas/frontier.jsonl (independent of AT._ATLAS_CACHE)."""
    from vernier import planner_atlas as AT

    if not AT.DEFAULT_ATLAS_PATH.is_file():
        pytest.skip("atlas/frontier.jsonl not present")
    with open(AT.DEFAULT_ATLAS_PATH) as f:
        return [json.loads(line) for line in f if line.strip()]


@pytest.fixture(scope="session")
def atlas_by_id(atlas_rows):
    """Read-only dict mapping atlas row id -> row dict."""
    return {r["id"]: r for r in atlas_rows}


@pytest.fixture(scope="session")
def builtin_prices():
    """Session-cached lookup callable builtin_prices(name) -> read-only price table dict."""
    from vernier import prices

    cache = {}

    def _get(name: str):
        if name not in cache:
            cache[name] = prices.load_builtin(name)
        return cache[name]

    return _get


@pytest.fixture(scope="session")
def quick_calibrated_prices():
    """Session-scoped quick host calibration table (read-only)."""
    from vernier import prices

    return prices.calibrate(host_tag="unit", quick=True)


@pytest.fixture(scope="session")
def stored_designs():
    """Session-scoped stored certified designs from tests/unit/test_cert_data/stored_designs.json."""
    data_path = Path(__file__).resolve().parent / "unit" / "test_cert_data" / "stored_designs.json"
    return json.loads(data_path.read_text())


@pytest.fixture(scope="session")
def n4_cert_shared(stored_designs):
    """Session-scoped certified first N4 union design shared across cert/lean/recert tests."""
    from vernier import cert as C

    d = [
        x for x in stored_designs
        if x["family"] == "N4"
        and x["plan"]["meta"]["model"].get("final", {}).get("rule", "union") == "union"
    ][0]
    from vernier import retained as R

    # stored designs are linear/1 (pre-cos^2-law) certificates: reproduce them under their own law
    # (and before the window antenna factor: constant-rate stage law, VERNIER_WINDOW_ANTENNA=off)
    import os
    old = os.environ.get("VERNIER_WINDOW_ANTENNA")
    os.environ["VERNIER_WINDOW_ANTENNA"] = "off"
    try:
        with R.use(R.LINEAR):
            return d, C.certify(d["plan"], price_table=d["price_table"])
    finally:
        if old is None:
            os.environ.pop("VERNIER_WINDOW_ANTENNA", None)
        else:
            os.environ["VERNIER_WINDOW_ANTENNA"] = old

# ---- gpu_mem(gib): GPU tests sized for a 4 GB budget skip when the device has less free memory
# (desktop GPUs may reserve several GiB for the display server). VERNIER_GPU_MEM_SKIP=0 runs them anyway;
# without nvidia-smi nothing is skipped.
def _gpu_free_gib():
    import shutil
    import subprocess
    if not shutil.which("nvidia-smi"):
        return None
    try:
        out = subprocess.run(["nvidia-smi", "--query-gpu=memory.free", "--format=csv,noheader,nounits"],
                             capture_output=True, text=True, timeout=10).stdout.split()
        return float(out[0]) / 1024.0 if out else None
    except Exception:  # noqa: BLE001
        return None


def pytest_runtest_setup(item):
    m = item.get_closest_marker("gpu_mem")
    if m is None or os.environ.get("VERNIER_GPU_MEM_SKIP", "1") == "0":
        return
    need = float(m.args[0]) if m.args else 6.0
    free = _gpu_free_gib()
    if free is not None and free < need:
        pytest.skip(f"needs >= {need:g} GiB free device memory, {free:.1f} GiB free (VERNIER_GPU_MEM_SKIP=0 runs it)")


# ---- GPU context poisoning guard: an intermittent CUDA error in one GPU test becomes sticky for the
# process (every later CUDA call fails with VN_EINTERNAL / VN_EBACKEND), so one root failure turned into 15-137
# cascading failures in make test-gpu on the shared local card. The first such failure still fails the run; the
# remaining gpu tests of the session are skipped with its node id (a poisoned context cannot be recovered in-process:
# rerun make test-gpu). VERNIER_GPU_CASCADE=1 keeps the old behaviour.
_GPU_POISON = {"by": None}
_GPU_POISON_MARKERS = ("VN_EINTERNAL", "VN_EBACKEND")


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_makereport(item, call):
    outcome = yield
    rep = outcome.get_result()
    if (rep.when == "call" and rep.failed and _GPU_POISON["by"] is None
            and item.get_closest_marker("gpu") is not None and os.environ.get("VERNIER_GPU_CASCADE", "0") != "1"):
        txt = str(rep.longrepr)
        if any(m in txt for m in _GPU_POISON_MARKERS):
            _GPU_POISON["by"] = item.nodeid


@pytest.fixture(autouse=True)
def _skip_after_gpu_poison(request):
    if _GPU_POISON["by"] is not None and request.node.get_closest_marker("gpu") is not None:
        pytest.skip(f"CUDA context poisoned by an earlier failure ({_GPU_POISON['by']}); rerun make test-gpu")
    yield
