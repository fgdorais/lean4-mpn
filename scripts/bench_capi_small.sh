#!/usr/bin/env bash
# Times small operations of the C API (CApi/bench/small.c) against GMP, for this checkout and,
# optionally, another checkout of lean4-mpn (such as main, in its own worktree):
#   scripts/bench_capi_small.sh [OTHER_CHECKOUT]
# Builds the C API in each checkout (scripts/build_capi.sh), then prints one line per operation
# and size: `op limbs gmp other this`, in ns per operation, the fastest of RUNS runs (default 5)
# of ITERS operations (default 1000000), the programs taking turns. Needs GMP's headers and
# library (Debian/Ubuntu: libgmp-dev; macOS: brew install gmp); set GMP_PREFIX if they are not
# on the default paths. OPS and SIZES choose the operations and the sizes in limbs.
set -euo pipefail
cd "$(dirname "$0")/.."
here=$(pwd)
other=${1:-}
runs=${RUNS:-5}
iters=${ITERS:-1000000}
ops=${OPS:-add sub accum add_ui sub_ui accum_ui mul_ui accmul_ui mul addmul}
sizes=${SIZES:-1 2 4 8 16}
cc=${CC:-cc}
out=$here/.lake/build/capi/bench
mkdir -p "$out"
gmp_flags=()
if [ -n "${GMP_PREFIX:-}" ]; then gmp_flags=(-I"$GMP_PREFIX/include" -L"$GMP_PREFIX/lib"); fi
extra=(-lpthread -lm)
if [ "$(uname -s)" = Linux ]; then extra+=(-ldl -Wl,--gc-sections); else extra+=(-lc++ -Wl,-dead_strip); fi

build() { # checkout, binary
  (cd "$1" && ./scripts/build_capi.sh >/dev/null)
  "$cc" -O2 -o "$2" -I"$1/.lake/build/capi/include" CApi/bench/small.c \
    "$1/.lake/build/capi/lib/liblmpn.a" "${extra[@]}"
}
"$cc" -O2 -o "$out/small_gmp" "${gmp_flags[@]}" CApi/bench/small.c -lgmp
build "$here" "$out/small_this"
bins=("$out/small_gmp")
if [ -n "$other" ]; then build "$(cd "$other" && pwd)" "$out/small_other"; bins+=("$out/small_other"); fi
bins+=("$out/small_this")

echo "# $(uname -sm), $(git rev-parse --short HEAD)${other:+ vs $(git -C "$other" rev-parse --short HEAD)}"
echo "# op limbs gmp${other:+ other} this (ns/op, fastest of $runs x $iters)"
for op in $ops; do
  for n in $sizes; do
    best=()
    for _ in "${bins[@]}"; do best+=(1e30); done
    for _ in $(seq "$runs"); do
      for k in "${!bins[@]}"; do
        t=$("${bins[$k]}" "$op" "$n" "$iters" | awk '{print $3}')
        best[$k]=$(awk -v a="${best[$k]}" -v b="$t" 'BEGIN{print (b < a) ? b : a}')
      done
    done
    echo "$op $n ${best[*]}"
  done
done
