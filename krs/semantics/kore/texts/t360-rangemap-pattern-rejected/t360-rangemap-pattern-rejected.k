// A RangeMap pattern binding variables in a rewrite rule's left side.
module T360-RANGEMAP-PATTERN-REJECTED
  imports INT
  imports RANGEMAP
  syntax KItem ::= "go" [symbol(go)] | "a" [symbol(a)] | m(RangeMap) [symbol(m)]
  rule <k> go => m([0, 2) r|-> a) </k>
  rule <k> m(([A, B) r|-> V) Rest) => V </k>
endmodule
