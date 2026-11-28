// A diamond (FZ-DIFFEND): `go(N)` reaches `d(N)` at depth 2 through `b(N)` or through `c(N)`.
// Only the `c` path reads an implementation-chosen value: `Float2Int(2.5) /Int 2`
// (`FLOAT.float2int`, class `float-rounding`), whose value is 1 whether the tie rounds to 2 or
// to 3 but marks all the same. Under `state-set` the two arrivals at `d(N)` merge: the result
// has one `d(N)` leaf, and the `c` path's mark is on the result's list, not on that leaf; under
// `path-set` the `c` path's leaf carries it. Strategy `any` follows `b` (written first), which
// reads nothing.
// (Moved: `cd` read `lengthString(Base2String(255, 16))`, the mark `letter-case`, now the open
// point base2string-letter-case, a recorded reading that marks nothing; before that the size of
// a two-key `keys_list`, now the open point collection-member-order.)

module DIAMOND-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= go(Int)  [symbol(go)]
endmodule

module DIAMOND
  imports DIAMOND-SYNTAX
  imports INT
  imports FLOAT
  imports BOOL

  syntax KItem ::= b(Int) | c(Int) | d(Int)

  configuration <k> $PGM:Pgm </k>

  rule [ab]: <k> go(N) => b(N) ... </k>
  rule [ac]: <k> go(N) => c(N) ... </k>
  rule [bd]: <k> b(N) => d(N) ... </k>
  rule [cd]: <k> c(N) => d(N +Int Float2Int(2.5) /Int 2 -Int 1) ... </k>
endmodule
