// A step whose successors depend on whether a rule applied with an undefined result keeps the
// rules of a larger priority number from being tried (the parameter
// `rule-blocks-with-undefined-result`). On `a(0)` rule `first` applies (it has no requires) and
// its result `b(10 /Int 0)` has no value. Under `applied-blocks` `a(0)` has no successor; under
// `undefined-rhs-does-not-block` rule `second` is tried there and gives `c(0)`. A strict run, as
// every fuzz run is, stops at that step, taking no reading. On `a(2)` rule `first` gives `b(5)`,
// and `second` is not tried under either reading.

module BLOCKS-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= a(Int)  [symbol(a)]
endmodule

module BLOCKS
  imports BLOCKS-SYNTAX
  imports INT

  syntax KItem ::= b(Int)  [symbol(b)]
                 | c(Int)  [symbol(c)]

  configuration <k> $PGM:Pgm </k>

  rule [first]:  <k> a(X) => b(10 /Int X) ... </k> [priority(40)]
  rule [second]: <k> a(X) => c(X) ... </k>
endmodule
