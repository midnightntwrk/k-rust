// The compare --explain fixture (KN-COMPARE; crates/kink-flow/README.md, "Explaining a
// difference"): `print I ;` leaves I in <out>.
module COMPARE-EXPLAIN-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
endmodule

module COMPARE-EXPLAIN
  imports COMPARE-EXPLAIN-SYNTAX
  imports BASIC-K
  imports INT
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  rule [print]: <k> print I ; => .K ... </k> <out> _ => I </out>
endmodule
