// Baseline of the vanished-end fixture (FZ-08 review B1). `pick(A, B)` has two candidate rules
// of one priority. `split` divides 10 by 0 or 1, chosen by the rounding of the tie
// `Float2Int(2.5)`, which the definition does not fix (FLOAT.float2int, class `float-rounding`).
// k-rust rounds it to 2, so the divisor is 0, `split`'s right-hand side is undefined and the
// candidate vanishes beside `plain`, which ends with 0. The run lists the implementation-chosen
// value, but without `max_work` no leaf carries it: in the model that rounds to 3, `split` ends
// with 10. So the baseline's leaves are not every end of every model.
// (Moved: `split` read the letter case of `Base2String(255, 16)`, the mark `letter-case`, now the
// open point base2string-letter-case, a recorded reading that marks nothing; before that the
// first key of a two-key `keys_list`, now the open point collection-member-order.)

module VANISH-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= pick(Int, Int)  [symbol(pick)]
endmodule

module VANISH
  imports VANISH-SYNTAX
  imports INT
  imports FLOAT
  imports K-EQUAL

  configuration <k> $PGM:Pgm </k>
                <out> 0 </out>

  rule [split]: <k> pick(_, _) => .K ... </k>
                <out> _ => 10 /Int (Float2Int(2.5) -Int 2) </out>
  rule [plain]: <k> pick(_, _) => .K ... </k> <out> _ => 0 </out>
endmodule
