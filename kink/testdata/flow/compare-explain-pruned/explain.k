// The compare --explain fixture of a pruned cell (AGREEPRUNE2): `print I ;` leaves I in <out>,
// and `clear ;`, which no program of FLOW.toml runs, leaves 0. A mutant of `clear` is reached by
// no program, so agreement pruning proves each program agrees with no run.
module COMPARE-EXPLAIN-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "clear" ";" [symbol(clear)]
endmodule

module COMPARE-EXPLAIN
  imports COMPARE-EXPLAIN-SYNTAX
  imports BASIC-K
  imports INT
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  rule [print]: <k> print I ; => .K ... </k> <out> _ => I </out>
  rule [clear]: <k> clear ; => .K ... </k> <out> _ => 0 </out>
endmodule
