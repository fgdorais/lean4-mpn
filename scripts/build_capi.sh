#!/usr/bin/env bash
# Builds the GMP-style C API (CApi/README.md) into .lake/build/capi:
#   include/mpnz.h, include/gmp.h   the header, under GMP's name too
#   lib/libmpnz.a                    the shim, lean4-mpn, scalar-arrays and Lean's runtime, in one
# A program then links with `cc ... -I<dir>/include <dir>/lib/libmpnz.a -lpthread -lm` (-ldl too
# on Linux); see CApi/README.md.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build CApi:static MPN:static MPN64:static MPN.Default:static \
  @«lean4-scalar-arrays»/ScalarArray:static

lean_prefix=$(lean --print-prefix)
out=.lake/build/capi
mkdir -p "$out/include" "$out/lib" "$out/obj"
cp CApi/c/mpnz.h CApi/c/gmp.h "$out/include/"

cc=${CC:-cc}
"$cc" -O2 -fPIC -I"$lean_prefix/include" -ICApi/c -c CApi/c/mpnz.c -o "$out/obj/mpnz.o"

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

rm -f "$out/lib/libmpnz.a"
case "$(uname -s)" in
  Darwin)
    libtool -static -o "$out/lib/libmpnz.a" "$out/obj/mpnz.o" "${archives[@]}" 2>/dev/null
    ;;
  *)
    {
      echo "create $out/lib/libmpnz.a"
      echo "addmod $out/obj/mpnz.o"
      for a in "${archives[@]}"; do echo "addlib $a"; done
      echo save
      echo end
    } | ar -M
    ranlib "$out/lib/libmpnz.a"
    ;;
esac
echo "built $out/lib/libmpnz.a and $out/include/mpnz.h"
