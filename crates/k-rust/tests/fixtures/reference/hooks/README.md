# Hook reference fixtures

These cases pin builtin hook results and documented [hook oracle deviations](../../../../../../docs/compatibility.md#hook-specification-exceptions).

[evidence-probes.k](evidence-probes.k) numbers the 37 observations for the K 7.1.337 run (`4a46d123`).
The [LLVM stderr](evidence-probes.llvm.err) contains observations 01–32 before the interpreter aborts.
The [Haskell stderr](evidence-probes.haskell.err) records 01–06, 33, 35 and 37 in the last configuration before the missing `STRING.rfind` hook terminates kore-exec.
Both main runs produced empty stdout.

The [LLVM exception probe](evidence-exceptions.k) runs only 33–37, each in a separate child of the same interpreter.
Its [stderr](evidence-exceptions.llvm.err) labels each exception and its [stdout](evidence-exceptions.llvm.out) contains the corresponding raw Linux wait status.

The [empty-needle probe](evidence-empty-needle.k) measures three counts and five replacements.
[LLVM stdout](evidence-empty-needle.llvm.out) follows the order in its rule.
[Haskell stdout](evidence-empty-needle.haskell.out) gives `replace` with limits 1, 2 and 3, then `replaceFirst`.
The [krun adapter](evidence-empty-needle-rpc.sh) uses one plain Haskell `kore-rpc` process, captures the [branch point](evidence-empty-needle.haskell.branch.json), and submits its four successors together with a one-second step timeout per successor.
The [raw batch response](evidence-empty-needle.haskell.cases.json) retains each timeout and its last configuration.
