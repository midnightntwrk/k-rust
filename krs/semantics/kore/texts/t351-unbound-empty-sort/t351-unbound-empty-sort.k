// An equation whose right side holds a variable of a sort with no constructor, allowed by
// unboundVariables, beside a second equation of the same application.
module T351-UNBOUND-EMPTY-SORT
  syntax Empty
  syntax T ::= "a" [symbol(a)] | g(Empty) [symbol(g)]
  syntax T ::= f() [function, symbol(f)]
  rule f() => g(Y:Empty) [unboundVariables(Y)]
  rule f() => a
endmodule
