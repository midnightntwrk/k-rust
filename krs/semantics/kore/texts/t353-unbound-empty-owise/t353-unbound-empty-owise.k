// An equation at 0 whose right side holds a variable of a sort with no constructor, allowed by
// unboundVariables, beside an [owise] equation.
module T353-UNBOUND-EMPTY-OWISE
  imports INT
  syntax Empty
  syntax T ::= "a" [symbol(a)] | g(Empty) [symbol(g)]
  syntax T ::= f(Int) [function, symbol(f)]
  rule f(0) => g(Y:Empty) [unboundVariables(Y)]
  rule f(_) => a [owise]
endmodule
