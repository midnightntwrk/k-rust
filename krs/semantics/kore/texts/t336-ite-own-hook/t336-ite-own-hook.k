// A sort-parametric function of the text's own declared under the identifier ite and hooked to
// KEQUAL.ite, in a definition that does not import K-EQUAL, with an equation of its instance at Foo.
module T336-ITE-OWN-HOOK
  imports BOOL
  syntax {S} S ::= pick(Bool, S, S) [function, symbol(ite), hook(KEQUAL.ite)]
  syntax Foo ::= "a" [symbol(a)] | "b" [symbol(b)] | f(Foo) [function, symbol(f)]
  rule pick(true, X:Foo, _:Foo) => X
  rule f(X) => pick(false, X, b)
endmodule
