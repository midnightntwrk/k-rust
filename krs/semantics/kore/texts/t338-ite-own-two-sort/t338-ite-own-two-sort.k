// A function of the text's own at two sort parameters declared under the identifier ite, without
// a hook, in a definition that does not import K-EQUAL, with an equation of its instance at Foo, Foo.
module T338-ITE-OWN-TWO-SORT
  imports BOOL
  syntax {S1, S2} S2 ::= cast(S1) [function, symbol(ite)]
  syntax Foo ::= "a" [symbol(a)] | "b" [symbol(b)] | f(Foo) [function, symbol(f)]
  rule cast(a) => b
  rule f(X) => cast(X)
endmodule
