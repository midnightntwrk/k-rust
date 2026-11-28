// A coverage fact that rests on work no leaf carries (FZ-05 review 2, decision D18). `sib(A, B)`
// has two rules of one priority. `sib-chosen`'s right-hand side divides 10 by 0 or 1, chosen by
// the rounding of the tie `Float2Int(2.5)`, which the definition does not fix (FLOAT.float2int,
// class `float-rounding`); k-rust rounds it to 2, so the division is by 0 and the right-hand
// side is undefined. Under strategy `all` and without `max_work` the candidate then vanishes
// beside `sib-ok`, which ends cleanly with 1: the run lists the implementation-chosen value, no
// leaf carries it, and coverage holds `sib-chosen`.
// (Moved: `sib-chosen` read the letter case of `Base2String(255, 16)`, the mark `letter-case`,
// now the open point base2string-letter-case, a recorded reading that marks nothing; before that
// the first key of a two-key `keys_list`, now the open point collection-member-order.)
//
// The read is in the right-hand side on purpose: a `requires` that reads the chosen value
// decides which candidates apply, so the backend puts the mark on the surviving leaf, which is
// then not clean.

module SIBLING-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= sib(Int, Int)  [symbol(sib)]
endmodule

module SIBLING
  imports SIBLING-SYNTAX
  imports INT
  imports FLOAT
  imports K-EQUAL

  configuration <k> $PGM:Pgm </k>
                <out> 0 </out>

  rule [sib-chosen]: <k> sib(_, _) => .K ... </k>
                     <out> _ => 10 /Int (Float2Int(2.5) -Int 2) </out>
  rule [sib-ok]:     <k> sib(_, _) => .K ... </k> <out> _ => 1 </out>
endmodule
