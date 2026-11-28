// Flow fixture ([budget] baseline_max_polls): one rewrite step whose right-hand side is a
// function the simplifier evaluates by `N` applications of its equations, all inside that step.
// The run visits two states whatever `N` is, so a bound of states does not tell `sum(400)` from
// `sum(2)`; a bound of polls, which counts the work inside a step, does. Its manifests are
// written by kink-flow tests/coverage.rs, so the fixture is no case of the modality differential.
module INNER-SYNTAX
  imports INT-SYNTAX
  syntax Exp ::= Int
               | "sum" "(" Exp ")" [strict, symbol(sum)]
endmodule

module INNER
  imports INNER-SYNTAX
  imports INT
  configuration <k> $PGM:Exp </k>

  syntax KResult ::= Int
  syntax Int ::= total(Int, Int) [function, symbol(total)]
  rule total(N, A) => total(N -Int 1, A +Int N) requires N >Int 0
  rule total(N, A) => A requires N <=Int 0
  rule [sum]: sum(I:Int) => total(I, 0)
endmodule
