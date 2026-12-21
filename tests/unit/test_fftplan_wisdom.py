# SPDX-License-Identifier: GPL-3.0-or-later
"""Process-wide FFTW wisdom (src/core/fftw_wisdom.c) and its generator (scripts/fftwisdom.py).

Each case runs in a fresh subprocess (the wisdom is resolved once per process): the C library and the generator agree
on the per-machine default path; a generated wisdom file is found and covers its problems; explicit
VERNIER_FFTW_MODE=estimate (the bit-identity setting) and VERNIER_FFTW_WISDOM=none load nothing; a missing file
falls back (no wisdom, no policy); VERNIER_FFTW_RECORD logs the problems."""
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
LIB = Path(os.environ.get("VERNIER_LIB") or (ROOT / "build" / "libvernier.so"))
TOOL = ROOT / "scripts" / "fftwisdom.py"

PROBE = r'''
import ctypes, json, sys
lib = ctypes.CDLL(sys.argv[1], mode=ctypes.RTLD_GLOBAL)
lib.vn_x_fftw_wisdom_path.restype = ctypes.c_char_p
loaded = lib.vn_x_fftw_wisdom_init()
keys = json.loads(sys.argv[2])
lib.vn_x_fftw_lock()
hits = [lib.vn_x_fftw_wisdom_has_locked(n, s, ip, uf) for n, s, ip, uf in keys]
lib.vn_x_fftw_unlock()
print(json.dumps({"loaded": loaded, "policy": lib.vn_x_fftw_wisdom_policy(),
                  "path": lib.vn_x_fftw_wisdom_path().decode(), "hits": hits}))
'''


def _have_fftw():
    if not LIB.exists():
        return False
    import ctypes
    try:
        ctypes.CDLL(str(LIB)).vn_x_fftw_wisdom_init
    except (OSError, AttributeError):
        return False
    r = subprocess.run([sys.executable, "-I", str(TOOL), "path"], capture_output=True, text=True,
                       env=dict(os.environ, VERNIER_LIB=str(LIB)))
    return r.returncode == 0


pytestmark = [pytest.mark.skipif(not _have_fftw(), reason="needs build/libvernier.so with FFTW"),
              pytest.mark.skipif(not TOOL.is_file(), reason="scripts/fftwisdom.py not in this tree")]

KEYS = [[256, 1, 0, 16], [192, -1, 0, 0], [128, -1, 1, 0]]
MISSING = [320, -1, 0, 0]


def _env(**kw):
    env = {k: v for k, v in os.environ.items() if not k.startswith("VERNIER_FFTW")}
    env["VERNIER_LIB"] = str(LIB)
    env.update(kw)
    return env


def _probe(env, keys):
    r = subprocess.run([sys.executable, "-I", "-c", PROBE, str(LIB), json.dumps(keys)], capture_output=True,
                       text=True, env=env, check=True)
    return json.loads(r.stdout)


@pytest.fixture(scope="module")
def wisdom_dir(tmp_path_factory):
    d = tmp_path_factory.mktemp("wis")
    kf = d / "keys.txt"
    kf.write_text("".join(" ".join(map(str, k)) + "\n" for k in KEYS))
    env = _env(VERNIER_FFTW_WISDOM_DIR=str(d / "dir"))
    path = subprocess.run([sys.executable, "-I", str(TOOL), "path"], capture_output=True, text=True, env=env,
                          check=True).stdout.strip()
    cpu = str(sorted(os.sched_getaffinity(0))[0])
    subprocess.run([sys.executable, "-I", str(TOOL), "plan", str(kf), "--out", path, "--cpus", cpu,
                    "--level", "patient"], env=env, check=True, capture_output=True)
    return d, path


def test_default_path_agrees_and_covers(wisdom_dir):
    d, path = wisdom_dir
    out = _probe(_env(VERNIER_FFTW_WISDOM_DIR=str(d / "dir")), KEYS + [MISSING])
    assert out["loaded"] == 1 and out["policy"] == 1
    assert out["path"] == path            # C fingerprint == generator fingerprint
    assert out["hits"] == [1, 1, 1, 0]    # in-place / preserve / plain problems found, the missing size not


def test_explicit_modes_load_no_default(wisdom_dir):
    d, _ = wisdom_dir
    for mode in ("estimate", "measure", "patient", "eager"):
        out = _probe(_env(VERNIER_FFTW_WISDOM_DIR=str(d / "dir"), VERNIER_FFTW_MODE=mode), KEYS)
        assert out["loaded"] == 0 and out["policy"] == 0 and out["hits"] == [0, 0, 0]
    out = _probe(_env(VERNIER_FFTW_WISDOM_DIR=str(d / "dir"), VERNIER_FFTW_WISDOM="none"), KEYS)
    assert out["loaded"] == 0


def test_explicit_file_and_missing_file(wisdom_dir, tmp_path):
    d, path = wisdom_dir
    out = _probe(_env(VERNIER_FFTW_WISDOM=path, VERNIER_FFTW_MODE="estimate"), KEYS)
    assert out["loaded"] == 1 and out["policy"] == 0 and out["hits"] == [1, 1, 1]   # shared-file bit-identity mode
    out = _probe(_env(VERNIER_FFTW_WISDOM_DIR=str(tmp_path / "nothing")), KEYS)
    assert out["loaded"] == 0 and out["policy"] == 0 and out["path"] == ""          # fallback: today's policy


def test_record(wisdom_dir, tmp_path):
    d, _ = wisdom_dir
    rec = tmp_path / "rec.txt"
    _probe(_env(VERNIER_FFTW_WISDOM_DIR=str(d / "dir"), VERNIER_FFTW_RECORD=str(rec)), KEYS[:1] + [MISSING])
    assert rec.read_text().split("\n")[:2] == ["256 1 0 16 1", "320 -1 0 0 0"]


# With wisdom loaded, a size the file covers keeps its wisdom plan (never replanned), a size it
# does not cover keeps the adaptive ESTIMATE -> MEASURE upgrade (VERNIER_FFTW_UPGRADE_SCALE=0: break-even count 0,
# so the second request replans); VERNIER_FFTW_MODE=wisdom (strict) never replans.
UPGRADE = r'''
import ctypes, json, sys
lib = ctypes.CDLL(sys.argv[1], mode=ctypes.RTLD_GLOBAL)
out = {}
for n in (256, 320):   # 256 backward is in KEYS (preserve flag 16 -> mode 2), 320 is not
    p1, p2 = ctypes.c_void_p(), ctypes.c_void_p()
    assert lib.vn_fft_plan_get_preserve(ctypes.c_int64(n), 1, ctypes.byref(p1)) == 0
    assert lib.vn_fft_plan_get_preserve(ctypes.c_int64(n), 1, ctypes.byref(p2)) == 0
    out[str(n)] = int(p1.value != p2.value)
out["strict"] = lib.vn_x_fftw_wisdom_strict()
print(json.dumps(out))
'''


def _upgrade(env):
    r = subprocess.run([sys.executable, "-I", "-c", UPGRADE, str(LIB)], capture_output=True, text=True, env=env,
                       check=True)
    return json.loads(r.stdout)


def test_uncovered_sizes_keep_adaptive_upgrade(wisdom_dir, tmp_path):
    d, _ = wisdom_dir
    base = dict(VERNIER_FFTW_WISDOM_DIR=str(d / "dir"), VERNIER_FFTW_UPGRADE_SCALE="0")
    assert _upgrade(_env(**base)) == {"256": 0, "320": 1, "strict": 0}          # covered final, uncovered upgraded
    assert _upgrade(_env(VERNIER_FFTW_MODE="wisdom", **base)) == {"256": 0, "320": 0, "strict": 1}
    nod = dict(base, VERNIER_FFTW_WISDOM_DIR=str(tmp_path / "nothing"))
    assert _upgrade(_env(**nod)) == {"256": 1, "320": 1, "strict": 0}           # no wisdom: main's policy
