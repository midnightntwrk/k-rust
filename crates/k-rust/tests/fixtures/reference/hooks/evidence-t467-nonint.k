module EVIDENCE-T467-NONINT-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= sample(Int)
endmodule

module EVIDENCE-T467-NONINT
  imports EVIDENCE-T467-NONINT-SYNTAX
  imports RANGEMAP
  imports INT
  imports STRING
  imports BOOL
  imports K-EQUAL

  syntax KItem ::= idk(KItem) [function, total]
  rule idk(X) => X

  // r(A, B) is the range [A, B), written through the symbol's label because the outer parser
  // reads a bracket in a rule body as the start of an attribute list
  syntax Range ::= r(KItem, KItem) [function, total]
  rule r(A, B) => `RangeMap:Range`(A, B)

  configuration <k> $PGM:Pgm </k>

  // String bounds
  rule <k> sample(1) => size(r(idk("a"), idk("z")) r|-> idk(1)) </k>
  rule <k> sample(2) => (r(idk("a"), idk("z")) r|-> idk(1)) [ idk("m") ] orDefault idk(0) </k>
  // Bool bounds
  rule <k> sample(3) => size(r(idk(false), idk(true)) r|-> idk(1)) </k>
  // mixed: Int lower bound, String upper bound
  rule <k> sample(4) => size(r(idk(0), idk("z")) r|-> idk(1)) </k>
  rule <k> sample(5) => idk(5) in_keys(r(idk(0), idk("z")) r|-> idk(1)) </k>
  // a non-Int key at a range map of Int bounds
  rule <k> sample(6) => (r(idk(0), idk(10)) r|-> idk(1)) [ idk("m") ] orDefault idk(0) </k>
  rule <k> sample(7) => idk("m") in_keys(r(idk(0), idk(10)) r|-> idk(1)) </k>
  rule <k> sample(8) => (r(idk(0), idk(10)) r|-> idk(1)) [ idk("m") ] </k>
  // control: Int bounds, an Int key
  rule <k> sample(9) => (r(idk(0), idk(10)) r|-> idk(1)) [ idk(5) ] </k>
  // mixed the other way: String lower bound, Int upper bound
  rule <k> sample(10) => size(r(idk("a"), idk(5)) r|-> idk(1)) </k>
  rule <k> sample(11) => idk(3) in_keys(r(idk("a"), idk(5)) r|-> idk(1)) </k>
  rule <k> sample(12) => idk(-7) in_keys(r(idk("a"), idk(5)) r|-> idk(1)) </k>
endmodule
