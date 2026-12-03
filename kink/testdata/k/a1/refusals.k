// Re-pin adoption A-1 (ADOPTION.md section 2.3): work a run passes over that leaves no diagnostic
// but is on k-rust's run-level lists (k-rust tests/contradicted_claims.rs, `REFUSALS`).
// - run(N): `fpad` pads to N bytes; at 2^40 the memory allowance refuses that on every host, the
//   condition stays undecided, and `fpos` gives 2: the leaf `val(2)` carries no diagnostic and
//   `allowanceRefusals` holds the refusal. `fpad` gives 2, as `fpos` does: at every N > 0 that
//   the allowance does not refuse, both equations apply at the same priority (a pad of N bytes
//   has length N > 0), and with different values f(N) would be one function with two values,
//   a contradicted tie (kk:t836; k-rust INTEG8's tie-nomodel decides such values apart). With one
//   value the tie is consistent, so the control run(1) is clean and run(2^40) is the probe it was.
// - runh(N): `hcount` reads `categoryChar("a")`, an application of `STRING.category`, which
//   k-rust does not evaluate (a Unicode property query; no registry row, the same on every host),
//   left unevaluated as an unsupported hook; the equation is passed over and `hpos` gives 2:
//   `unsupportedHooks` holds it. It read `countAllOccurrences("a", "")` until k-rust's decided
//   String rows made the empty needle the point `count-empty-needle`, which a run of a total
//   symbol leaves unevaluated with no unsupported hook.
//   If k-rust comes to evaluate `STRING.category`, move the probe to another hook it leaves
//   unevaluated: a hook outside the backend's namespaces will not do, since it is read through
//   its equations like an unhooked function.
module REFUSALS-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= run(Int) [symbol(run)]
                | runh(Int) [symbol(runh)]
                | val(Int) [symbol(val)]
  syntax Int ::= f(Int) [function, total, symbol(f)]
               | h(Int) [function, total, symbol(h)]
endmodule
module REFUSALS
  imports REFUSALS-SYNTAX
  imports INT
  imports BYTES
  imports STRING
  imports BOOL
  configuration <k> $PGM:Prog </k>
  rule [fpad]: f(N) => 2 requires lengthBytes(padRightBytes(.Bytes, N, 0)) >Int 0
  rule [fpos]: f(N) => 2 requires N >Int 0
  rule [hcount]: h(N) => 1 requires lengthString(categoryChar("a")) >Int N
  rule [hpos]: h(N) => 2 requires N >Int 0
  rule [run]: <k> run(N) => val(f(N)) </k>
  rule [runh]: <k> runh(N) => val(h(N)) </k>
endmodule
