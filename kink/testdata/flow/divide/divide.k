// Flow fixture (F-13): a guarded division. Without the guard, `1 / 0` takes a step whose
// result is undefined (`1 /Int 0`) where the baseline is stuck. The rule applies but its result
// has no value, so it gives no successor (t02 [ruling.kore] (3)): the mutant's `1 / 0` is
// final, the baseline's stuck configuration, and the mutant survives (kink R1-UNDEF-REVERT; kink27 R1-UNDEF read the
// step as no end and killed through a removed end).
module DIVIDE-SYNTAX
  imports INT-SYNTAX
  syntax Exp ::= Int
               | Exp "/" Exp [strict, symbol(div)]
endmodule

module DIVIDE
  imports DIVIDE-SYNTAX
  imports INT
  configuration <k> $PGM:Exp </k>

  syntax KResult ::= Int
  rule [div]: I1:Int / I2:Int => I1 /Int I2 requires I2 =/=Int 0
endmodule
