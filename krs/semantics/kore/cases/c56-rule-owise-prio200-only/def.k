// A rewrite rule with both owise and priority(200), the text's only rule: the two marks state one priority, and the rule applies.
module CASE-SYNTAX
  imports INT-SYNTAX
  syntax S ::= a(Int) | b(Int)
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  configuration <k> $PGM:S </k>
  rule <k> a(X) => b(X) </k> [owise, priority(200)]
endmodule
