// KINK-CENSUS-RUNLIST: the behaviour RUN_LIST_HOOKS rests on (k-rust docs/compatibility.md
// "Backend scope", the console paragraph), probed through kink's own run path by kink-native
// `an_execute_request_takes_no_value_of_a_hook_without_an_evaluator`. `directionalityChar`
// (`STRING.directionality`, one of domains.md's deprecated String hooks) has no evaluator in
// k-rust: an execute request takes no value of it, and a run that needs its value lists it on
// `unsupportedHooks`.
// - `rhs(S)` needs the value in a rule's right-hand side; `cond(S)` in its `requires`.
// - `len(S)` is the control: `lengthString` has an evaluator, so the run ends at a value and lists
//   nothing.
// Kept out of the top-level fixtures, which the heavy catalogue sweep enumerates.
module NOEVAL-SYNTAX
  imports BASIC-K
  imports STRING-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= rhs(String) [symbol(rhs)] | cond(String) [symbol(cond)] | len(String) [symbol(len)]
                | done(KItem) [symbol(done)]
endmodule
module NOEVAL
  imports NOEVAL-SYNTAX
  imports STRING
  imports INT
  configuration <k> $PGM:Prog </k>
  rule rhs(S) => done(directionalityChar(S))
  rule cond(S) => done(1) requires directionalityChar(S) ==String "L"
  rule len(S) => done(lengthString(S))
endmodule
