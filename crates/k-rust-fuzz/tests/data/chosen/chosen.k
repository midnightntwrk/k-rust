// Rules whose right-hand sides read a value the definition leaves open.
//
// `listKeys` and `listSet` read the listing order of a map's keys (MAP.keys_list) and of a set's
// elements (SET.set2list). With two distinct keys or elements that order is the open point
// collection-member-order: a default-mode run takes its reading `value-order` and records it on
// the leaf, with no mark; a strict run stops there (`open(collection-member-order)`). With equal
// arguments there is one key or element, whose listing is determined: no reading, no stop.
//
// `tie(N)` writes `Float2Int(Int2Float(2 *Int N +Int N /Int 10, 53, 11) /Float 2.0)`: for N from
// 10 to 19 the argument is N + 0.5, a tie, whose rounding the definition does not fix
// (FLOAT.float2int, class `float-rounding`; k-rust rounds to the even integer, `tie(10)` 10 and
// `tie(15)` 16), and the leaf carries an `implementation-chosen-value` mark; for N from 0 to 9
// it is N exactly and the leaf is unmarked.
// (Moved: `hex(N)` read the letter case of `Base2String(N, 16)`, the mark `letter-case`, now the
// open point base2string-letter-case, a recorded reading that marks nothing; before that the
// marked examples were `listKeys` and `listSet`, whose mark `order` became the open point
// collection-member-order, kk:t451-collection-member-order.)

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
                    <out> _ => keys_list((A |-> 0) [ B <- 1 ]) </out>
  rule [list-set]:  <k> listSet(A, B) => .K ... </k>
                    <out> _ => Set2List(List2Set(ListItem(A) ListItem(B))) </out>
  rule [tie]:       <k> tie(N) => .K ... </k>
                    <out> _ => ListItem(Float2Int(Int2Float(2 *Int N +Int N /Int 10, 53, 11) /Float 2.0)) </out>
endmodule
