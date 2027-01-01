#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Build a vendored single-precision FFTW3 (OpenMP, AVX2/AVX-512 runtime-dispatched) into third_party/fftw/install
# when no system or conda FFTW3f with headers is found (`make info`). FFTW is GPL-2.0-or-later, compatible with
# Vernier's GPL-3.0-or-later.
# Needs the tarball at third_party/fftw-3.3.10.tar.gz (no download here: place it by hand on offline machines;
# source https://www.fftw.org/fftw-3.3.10.tar.gz, md5 8ccbf6a5ea78a16dbc3e1306e234cc5c).
set -eu
cd "$(dirname "$0")/.."
TAR=third_party/fftw-3.3.10.tar.gz
[ -f "$TAR" ] || { echo "missing $TAR" >&2; exit 1; }
mkdir -p third_party/fftw/src
tar -xzf "$TAR" -C third_party/fftw/src --strip-components=1
cd third_party/fftw/src
./configure --prefix="$(cd ../ && pwd)/install" --enable-float --enable-shared --enable-openmp --enable-threads \
  --enable-sse2 --enable-avx --enable-avx2 --enable-avx512 --enable-fma
make -j"${JOBS:-4}"
make install
