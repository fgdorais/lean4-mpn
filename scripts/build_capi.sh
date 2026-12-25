#!/usr/bin/env bash
# Builds the GMP-style C API (CApi/README.md) into .lake/build/capi:
#   include/lmpn.h, include/gmp.h   the header, under GMP's name too
#   include/gmpxx.h                  the C++ classes (header-only)
#   lib/liblmpn.a                    the shim, lean4-mpn, scalar-arrays and Lean's runtime, in one
# A program then links with `cc ... -I<dir>/include <dir>/lib/liblmpn.a -lpthread -lm`, plus
# `-ldl -Wl,--gc-sections` on Linux or `-lc++ -Wl,-dead_strip` on macOS; see CApi/README.md.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build CApi:static MPN:static MPN64:static MPN.Default:static \
  @«lean4-scalar-arrays»/ScalarArray:static Random.Engine:c.o \
  Random.Engine.MersenneTwister:c.o Random.Engine.MersenneTwister.MT19937:c.o

lean_prefix=$(lean --print-prefix)
out=.lake/build/capi
mkdir -p "$out/include" "$out/lib" "$out/obj"
cp CApi/c/lmpn.h CApi/c/gmp.h CApi/c/gmpxx.h "$out/include/"

cc=${CC:-cc}
"$cc" -O2 -fPIC -I"$lean_prefix/include" -ICApi/c -c CApi/c/lmpn.c -o "$out/obj/lmpn.o"
"$cc" -O2 -fPIC -ICApi/c -c CApi/c/printf.c -o "$out/obj/printf.o"
# The modules of lean4-random that the C API uses, its Mersenne Twister (CApi/Random.lean), with
# the modules that it imports. Keep in step with the `lake build` line above.
rnd=.lake/packages/lean4-random/.lake/build/ir/Random
cp "$rnd/Engine.c.o.export" "$out/obj/random_engine.o"
cp "$rnd/Engine/MersenneTwister.c.o.export" "$out/obj/random_mt.o"
cp "$rnd/Engine/MersenneTwister/MT19937.c.o.export" "$out/obj/random_mt19937.o"

archives=(
  .lake/build/lib/liblean4_x2dmpn_CApi.a
  .lake/build/lib/liblean4_x2dmpn_MPN_Default.a
  .lake/build/lib/liblean4_x2dmpn_MPN64.a
  .lake/build/lib/liblean4_x2dmpn_MPN.a
  .lake/packages/lean4-scalar-arrays/.lake/build/lib/liblean4_x2dscalar_x2darrays_ScalarArray.a
  "$lean_prefix/lib/lean/libInit.a"
  "$lean_prefix/lib/lean/libStd.a"
  "$lean_prefix/lib/lean/libleanrt.a"
  "$lean_prefix/lib/lean/libcadical.a"
)
# Lean's toolchain links its runtime against its own static libc++ and libuv.
for lib in libc++.a libc++abi.a libunwind.a libuv.a; do
  for dir in "$lean_prefix/lib" "$lean_prefix/lib/lean"; do
    if [ -f "$dir/$lib" ]; then archives+=("$dir/$lib"); break; fi
  done
done

rm -f "$out/lib/liblmpn.a"
case "$(uname -s)" in
  Darwin)
    libtool -static -o "$out/lib/liblmpn.a" "$out/obj/lmpn.o" "$out/obj/printf.o" "$out/obj/random_engine.o" "$out/obj/random_mt.o" "$out/obj/random_mt19937.o" "${archives[@]}" 2>/dev/null
    ;;
  *)
    {
      echo "create $out/lib/liblmpn.a"
      echo "addmod $out/obj/lmpn.o"
      echo "addmod $out/obj/printf.o"
      echo "addmod $out/obj/random_engine.o"
      echo "addmod $out/obj/random_mt.o"
      echo "addmod $out/obj/random_mt19937.o"
      for a in "${archives[@]}"; do echo "addlib $a"; done
      echo save
      echo end
    } | ar -M
    ranlib "$out/lib/liblmpn.a"
    ;;
esac
echo "built $out/lib/liblmpn.a and $out/include/lmpn.h"
