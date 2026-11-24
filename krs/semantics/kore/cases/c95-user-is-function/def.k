// A function isFoo(K) : Bool that the text declares, under the symbol name isFoo, with no sort Foo:
// the text's own function, given by its equations, applied in a rule's right side.
module CASE-SYNTAX
  imports BOOL-SYNTAX
  imports SORT-K
  syntax T ::= "a" | "b"
  syntax S ::= go(T, T) | ok(Bool, Bool)
  syntax Bool ::= isFoo(K) [function, symbol(isFoo)]
endmodule
module CASE
  imports CASE-SYNTAX
  configuration <k> $PGM:S </k>
  rule isFoo(a) => true
  rule isFoo(_) => false [owise]
  rule <k> go(X, Y) => ok(isFoo(X), isFoo(Y)) </k>
endmodule
