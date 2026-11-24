// A sort-parametric function of the text's own declared under the identifier ite, without a hook,
// in a definition that does not import K-EQUAL, with an equation of its instance at Foo.
module T335-ITE-OWN-SYMBOL
  imports BOOL
  syntax {S} S ::= pick(Bool, S, S) [function, symbol(ite)]
  syntax Foo ::= "a" [symbol(a)] | "b" [symbol(b)] | f(Foo) [function, symbol(f)]
  rule pick(true, X:Foo, _:Foo) => X
  rule f(X) => pick(false, X, b)
endmodule
