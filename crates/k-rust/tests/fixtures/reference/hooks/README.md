# Hook reference fixtures

These cases pin builtin hook results and documented [hook oracle deviations](../../../../../../docs/compatibility.md#hook-specification-exceptions).

[evidence-probes.k](evidence-probes.k) numbers the 37 observations for the K 7.1.337 run (`4a46d123`).
The [LLVM stderr](evidence-probes.llvm.err) contains observations 01–32 before the interpreter aborts.
The [Haskell stderr](evidence-probes.haskell.err) records 01–06, 33, 35 and 37 in the last configuration before the missing `STRING.rfind` hook terminates kore-exec.
Both main runs produced empty stdout.

The [LLVM exception probe](evidence-exceptions.k) runs only 33–37, each in a separate child of the same interpreter.
Its [stderr](evidence-exceptions.llvm.err) labels each exception and its [stdout](evidence-exceptions.llvm.out) contains the corresponding raw Linux wait status.
