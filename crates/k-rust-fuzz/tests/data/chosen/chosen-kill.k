// Mutant of chosen.k whose `list-keys` appends the first argument to the listing:
// `listKeys(A, B)` ends with keys_list(...) followed by A, which the baseline never reaches.
// For A =/= B both sides read the open point collection-member-order: a default-mode run takes
// its reading `value-order` on both sides (no mark; on the anchor `listKeys(1, 2)` the ends
// [1, 2] and [1, 2, 1]), and a strict run, as a campaign's, stops at the point on both sides, so
// the case is not judged; for A == B neither side reads an open value, and the mutant's end
// [A, A] is a kill. `tie` also appends its argument: `tie(10)` ends with the marked rounding
// followed by 10, an end the baseline never reaches, so a case whose baseline end carries the
// `float-rounding` mark and whose ends differ.

module CHOSEN-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= listKeys(Int, Int)  [symbol(listKeys)]
               | listSet(Int, Int)   [symbol(listSet)]
               | tie(Int)            [symbol(tie)]
endmodule

module CHOSEN
  imports CHOSEN-SYNTAX
  imports INT
  imports MAP
  imports SET
  imports LIST
  imports FLOAT
  imports COLLECTIONS

  configuration <k> $PGM:Pgm </k>
                <out> .List </out>

  rule [list-keys]: <k> listKeys(A, B) => .K ... </k>
                    <out> _ => keys_list((A |-> 0) [ B <- 1 ]) ListItem(A) </out>
  rule [list-set]:  <k> listSet(A, B) => .K ... </k>
                    <out> _ => Set2List(List2Set(ListItem(A) ListItem(B))) </out>
  rule [tie]:       <k> tie(N) => .K ... </k>
                    <out> _ => ListItem(Float2Int(Int2Float(2 *Int N +Int N /Int 10, 53, 11) /Float 2.0)) ListItem(N) </out>
endmodule
