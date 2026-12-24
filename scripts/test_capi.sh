#!/usr/bin/env bash
# Differential test of the C API against GMP: builds CApi/c/test.c once against GMP and once
# against liblmpn.a (scripts/build_capi.sh), runs both and compares their outputs, which must be
# identical, does the same for the C++ classes (CApi/c/testxx.cpp, against GMP's gmpxx), then
# runs the property tests of the random numbers (CApi/c/test_rand.c). Needs GMP's headers and
# libraries, C++ classes included (Debian/Ubuntu: libgmp-dev; macOS: brew install gmp);
# set GMP_PREFIX if they are not on the default paths.
set -euo pipefail
cd "$(dirname "$0")/.."
./scripts/build_capi.sh
out=.lake/build/capi
cc=${CC:-cc}
cxx=${CXX:-c++}
gmp_flags=()
if [ -n "${GMP_PREFIX:-}" ]; then gmp_flags=(-I"$GMP_PREFIX/include" -L"$GMP_PREFIX/lib"); fi
extra=(-lpthread -lm)
if [ "$(uname -s)" = Linux ]; then extra+=(-ldl -Wl,--gc-sections); else extra+=(-lc++ -Wl,-dead_strip); fi

# Against GMP: a directory holding only GMP's header under the name gmp.h comes first.
"$cc" -O1 -o "$out/test_gmp" "${gmp_flags[@]}" CApi/c/test.c -lgmp
"$cc" -O1 -o "$out/test_lmpn" -I"$out/include" CApi/c/test.c "$out/lib/liblmpn.a" "${extra[@]}"
"$out/test_gmp" > "$out/test_gmp.txt"
"$out/test_lmpn" > "$out/test_lmpn.txt"
if cmp -s "$out/test_gmp.txt" "$out/test_lmpn.txt"; then
  echo "C API: $(wc -l < "$out/test_lmpn.txt") lines, identical to GMP"
else
  echo "C API: the outputs differ from GMP's:"
  diff "$out/test_gmp.txt" "$out/test_lmpn.txt" | head -40
  exit 1
fi

# The C++ classes, the same way.
"$cxx" -std=c++11 -O1 -o "$out/testxx_gmp" "${gmp_flags[@]}" CApi/c/testxx.cpp -lgmpxx -lgmp
"$cxx" -std=c++11 -O1 -o "$out/testxx_lmpn" -I"$out/include" CApi/c/testxx.cpp "$out/lib/liblmpn.a" "${extra[@]}"
"$out/testxx_gmp" > "$out/testxx_gmp.txt"
"$out/testxx_lmpn" > "$out/testxx_lmpn.txt"
if cmp -s "$out/testxx_gmp.txt" "$out/testxx_lmpn.txt"; then
  echo "C++ classes: $(wc -l < "$out/testxx_lmpn.txt") lines, identical to GMP"
else
  echo "C++ classes: the outputs differ from GMP's:"
  diff "$out/testxx_gmp.txt" "$out/testxx_lmpn.txt" | head -40
  exit 1
fi

# Random numbers differ from GMP's by design: CApi/c/test_rand.c checks their properties, against
# GMP (which shows the checks themselves are right) and against lmpn.
"$cc" -O1 -o "$out/test_rand_gmp" "${gmp_flags[@]}" CApi/c/test_rand.c -lgmp
"$cc" -O1 -o "$out/test_rand_lmpn" -I"$out/include" CApi/c/test_rand.c "$out/lib/liblmpn.a" "${extra[@]}"
"$out/test_rand_gmp" | sed 's/^/GMP, /'
"$out/test_rand_lmpn" | sed 's/^/C API, /'
