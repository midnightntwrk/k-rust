// Rules whose right-hand sides read a value the definition leaves open.
//
// `listKeys` and `listSet` read the listing order of a map's keys (MAP.keys_list) and of a set's
// elements (SET.set2list). With two distinct keys or elements that order is the open point
// collection-member-order: a default-mode run takes its reading `value-order` and records it on
// the leaf, with no mark; a strict run stops there (`open(collection-member-order)`). With equal
// arguments there is one key or element, whose listing is determined: no reading, no stop.
//
// `hex(N)` reads the letter case of `Base2String(N, 16)`, which the definition leaves to the
// backend (STRING.base2string, class `letter-case`): for N from 10 to 15 the one digit is a
// letter and the leaf carries an `implementation-chosen-value` mark; for N from 0 to 9 the digit
// is decimal and the leaf is unmarked.
// (Moved: the marked examples were `listKeys` and `listSet`, whose mark `order` became the open
// point collection-member-order, kk:t451-collection-member-order, which marks nothing.)

module CHOSEN-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= listKeys(Int, Int)  [symbol(listKeys)]
               | listSet(Int, Int)   [symbol(listSet)]
               | hex(Int)            [symbol(hex)]
endmodule

module CHOSEN
  imports CHOSEN-SYNTAX
  imports INT
  imports MAP
  imports SET
  imports LIST
  imports STRING
  imports COLLECTIONS

  configuration <k> $PGM:Pgm </k>
                <out> .List </out>

  rule [list-keys]: <k> listKeys(A, B) => .K ... </k>
                    <out> _ => keys_list((A |-> 0) [ B <- 1 ]) </out>
  rule [list-set]:  <k> listSet(A, B) => .K ... </k>
                    <out> _ => Set2List(List2Set(ListItem(A) ListItem(B))) </out>
  rule [hex]:       <k> hex(N) => .K ... </k>
                    <out> _ => ListItem(Base2String(N, 16)) </out>
endmodule
