// A diamond (FZ-DIFFEND): `go(N)` reaches `d(N)` at depth 2 through `b(N)` or through `c(N)`.
// Only the `c` path reads an implementation-chosen value: `lengthString(Base2String(255, 16))`
// (`STRING.base2string`, class `letter-case`), whose value is 2 in either letter case but marks
// all the same. Under `state-set` the two arrivals at `d(N)` merge: the result has one `d(N)`
// leaf, and the `c` path's mark is on the result's list, not on that leaf; under `path-set` the
// `c` path's leaf carries it. Strategy `any` follows `b` (written first), which reads nothing.
// (Moved: `cd` read the size of a two-key `keys_list`, whose mark `order` became the open point
// collection-member-order, kk:t451-collection-member-order, which marks nothing.)

module DIAMOND-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= go(Int)  [symbol(go)]
endmodule

module DIAMOND
  imports DIAMOND-SYNTAX
  imports INT
  imports STRING
  imports BOOL

  syntax KItem ::= b(Int) | c(Int) | d(Int)

  configuration <k> $PGM:Pgm </k>

  rule [ab]: <k> go(N) => b(N) ... </k>
  rule [ac]: <k> go(N) => c(N) ... </k>
  rule [bd]: <k> b(N) => d(N) ... </k>
  rule [cd]: <k> c(N) => d(N +Int lengthString(Base2String(255, 16)) -Int 2) ... </k>
endmodule
