#!/usr/bin/env bash
# The tests that write Γ's heads out as a literal: every test file with a `def gHeads` (and, beside
# it in some, `gCodes`), each proving `gHeads_eq : gammaHeads c = gHeads` on its fixture, range by
# range (`gHeads_eq_A`, joined by `tieEq_range`; one decision over all heads exceeds 12 GiB).
# `gammaHeads` (KcoreSpec/TieHeads.lean) reads `kernelSyms`, `gammaHead` (the head and sorts the
# instance decoder gives a symbol's name) and `Semantics.subsorts`, so a change to what the reader
# puts in a definition's symbols, instance names or subsorts moves these literals. Such a change
# runs this script among its checks, and the literals are re-recorded from the fixture when Γ's heads
# moved by meaning.
# The list is found at run time, so a new test with a `gHeads` literal is included.
# Each file runs as lean_scoped runs one: one thread, a 12 GiB scope without swap.
# Usage: test/gheads.sh [--eq]   (from anywhere; library built). Exit 1 when a file fails.
#   --eq   each file only up to and including `theorem gHeads_eq` (a copy under .lake/gheads/ that
#          ends there and closes the file's namespace): the heads alone, without the tie's sections
#          after it, which can be red for another reason (the classes of the ties that went stale
#          with the sorted ite family, TICKETS (227)).
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
eq=0; [ "${1:-}" = --eq ] && eq=1
mapfile -t ts < <(git grep -l '^def gHeads' -- 'test/*.lean')
mkdir -p .lake/gheads
fail=()
for t in "${ts[@]}"; do
  b=$(basename "$t" .lean); log=.lake/gheads/$b.log; run=$t
  if [ $eq = 1 ]; then
    ns=$(grep -m1 '^namespace ' "$t" | cut -d' ' -f2)
    n=$(grep -n -m1 '^theorem gHeads_eq :' "$t" | cut -d: -f1)
    if [ -z "$ns" ] || [ -z "$n" ]; then echo "gheads: $t has no namespace or gHeads_eq"; fail+=("$t"); continue; fi
    run=.lake/gheads/${b}Eq.lean
    { head -n "$n" "$t"; echo "end $ns"; } > "$run"
  fi
  if LEAN_NUM_THREADS=1 systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 \
       timeout 3600 lake env lean -j1 "$run" >"$log" 2>&1; then
    echo "gheads: $t ok"
  else
    echo "gheads: $t FAILED (log $log)"; fail+=("$t")
  fi
done
echo "gheads: ${#ts[@]} files, ${#fail[@]} failed"
[ ${#fail[@]} -eq 0 ]
