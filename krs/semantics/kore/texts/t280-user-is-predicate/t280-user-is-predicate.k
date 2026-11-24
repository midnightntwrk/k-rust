// A function isFoo(K) : Bool that the text declares, under the symbol name isFoo, with no sort Foo,
// given by two rules.
module T280-USER-IS-PREDICATE-SYNTAX
  imports BOOL-SYNTAX
  imports SORT-K
  syntax T ::= "a" [symbol(a)] | "b" [symbol(b)]
  syntax Cmd ::= go(T) [symbol(go)] | done(Bool) [symbol(done)]
  syntax Bool ::= isFoo(K) [function, symbol(isFoo)]
endmodule

module T280-USER-IS-PREDICATE
  imports T280-USER-IS-PREDICATE-SYNTAX
  configuration <k> $PGM:Cmd </k>
  rule isFoo(a) => true
  rule isFoo(_) => false [owise]
  rule [go]: <k> go(X) => done(isFoo(X)) </k>
endmodule
