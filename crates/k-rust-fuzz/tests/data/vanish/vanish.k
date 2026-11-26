// Baseline of the vanished-end fixture (FZ-08 review B1). `pick(A, B)` has two candidate rules
// of one priority. `split` divides 10 by 0 or 1, chosen by the letter case of
// `Base2String(255, 16)`, which the definition leaves to the backend (STRING.base2string, class
// `letter-case`). k-rust writes `ff`, so `split`'s right-hand side is undefined and the
// candidate vanishes beside `plain`, which ends with 0. The run lists the implementation-chosen
// value, but without `max_work` no leaf carries it: in the model that writes `FF`, `split` ends
// with 10. So the baseline's leaves are not every end of every model.
// (Moved: `split` read the first key of a two-key `keys_list`, whose mark `order` became the open
// point collection-member-order, kk:t451-collection-member-order, which marks nothing.)

module VANISH-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= pick(Int, Int)  [symbol(pick)]
endmodule

module VANISH
  imports VANISH-SYNTAX
  imports INT
  imports STRING
  imports K-EQUAL

  configuration <k> $PGM:Pgm </k>
                <out> 0 </out>

  rule [split]: <k> pick(_, _) => .K ... </k>
                <out> _ => 10 /Int (#if Base2String(255, 16) ==String "ff" #then 0 #else 1 #fi) </out>
  rule [plain]: <k> pick(_, _) => .K ... </k> <out> _ => 0 </out>
endmodule
