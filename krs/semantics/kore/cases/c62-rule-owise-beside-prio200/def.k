// An [owise] rewrite rule beside a rewrite rule of priority 200: neither is tried first.
module CASE-SYNTAX
  imports INT-SYNTAX
  syntax S ::= a(Int) | b(Int) | c(Int)
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  imports BOOL
  configuration <k> $PGM:S </k>
  rule <k> a(X) => b(X) </k> [owise]
  rule <k> a(X) => c(X) </k> [priority(200)]
endmodule
