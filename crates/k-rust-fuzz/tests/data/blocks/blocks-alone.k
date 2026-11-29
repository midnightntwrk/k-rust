// `blocks.k` without rule `second`: on `a(0)` rule `first` applies and its result
// `b(10 /Int 0)` has no value, and no rule of a larger priority number exists. The readings of
// `rule-blocks-with-undefined-result` still differ, by finality: under `applied-blocks` `a(0)` has
// no successor and is not final, under `undefined-rhs-does-not-block` no rule applies and it is
// final. A campaign's run takes the decided `applied-blocks`: `a(0)` exists and has no
// successor, a clean undefined step at the configuration before it.

module BLOCKS-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= a(Int)  [symbol(a)]
endmodule

module BLOCKS
  imports BLOCKS-SYNTAX
  imports INT

  syntax KItem ::= b(Int)  [symbol(b)]

  configuration <k> $PGM:Pgm </k>

  rule [first]: <k> a(X) => b(10 /Int X) ... </k> [priority(40)]
endmodule
