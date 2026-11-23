// <String at a proper prefix, at a string and itself, and at the longer string first.
module CASE-SYNTAX
  imports BOOL-SYNTAX
  imports STRING-SYNTAX
  syntax S ::= a(String, String) | b(Bool, Bool, Bool, Bool)
endmodule
module CASE
  imports CASE-SYNTAX
  imports BOOL
  imports STRING
  configuration <k> $PGM:S </k>
  rule <k> a(X, Y) => b(X <String Y, X <String X, Y <String X, X ==String Y) </k>
endmodule
