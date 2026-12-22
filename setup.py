# SPDX-License-Identifier: GPL-3.0-or-later
"""Build hook: compile libvernier.so with the Makefile and ship it inside the package (vernier/_lib/).

Metadata lives in pyproject.toml. `pip install .` or `python -m build` runs `make build/libvernier.so` (needs a C17
compiler with OpenMP and FFTW3f; FFTW_PREFIX, GPU=1, CUDA_ARCH and other make variables come from the environment or
local.mk, extra arguments from $VERNIER_MAKE_ARGS) and copies the library and the public headers into the wheel, which
is tagged platform-specific (py3-none-<platform>). Editable installs (`pip install -e .`) skip this: they use
build/libvernier.so from `make` directly.
"""
import os
import shlex
import shutil
import subprocess
from pathlib import Path

from setuptools import Distribution, setup
from setuptools.command.build_py import build_py

try:
    from setuptools.command.bdist_wheel import bdist_wheel
except ImportError:  # setuptools < 70.1
    from wheel.bdist_wheel import bdist_wheel

HERE = Path(__file__).resolve().parent


class BuildPyWithLib(build_py):
    def run(self):
        super().run()
        if getattr(self, "editable_mode", False) or os.environ.get("VERNIER_SKIP_LIB") == "1":
            return
        jobs = os.environ.get("VERNIER_BUILD_JOBS", str(os.cpu_count() or 1))
        args = shlex.split(os.environ.get("VERNIER_MAKE_ARGS", ""))
        subprocess.check_call(["make", f"-j{jobs}", *args, "build/libvernier.so"], cwd=HERE)
        pkg = Path(self.build_lib) / "vernier"
        (pkg / "_lib").mkdir(parents=True, exist_ok=True)
        shutil.copy2(HERE / "build" / "libvernier.so", pkg / "_lib" / "libvernier.so")
        shutil.copytree(HERE / "include", pkg / "_include", dirs_exist_ok=True)


class BinaryDistribution(Distribution):
    """Install into platlib (the wheel carries libvernier.so), like a distribution with extension modules."""

    def has_ext_modules(self):
        return True


class PlatformWheel(bdist_wheel):
    """The wheel carries a native library but no CPython extension: any Python 3, one platform."""

    def finalize_options(self):
        super().finalize_options()
        self.root_is_pure = False

    def get_tag(self):
        _, _, plat = super().get_tag()
        return "py3", "none", plat


setup(distclass=BinaryDistribution, cmdclass={"build_py": BuildPyWithLib, "bdist_wheel": PlatformWheel})
