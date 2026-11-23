// A rewrite rule with both owise and priority(40), the text's only rule: its priority is undetermined, and both readings give the same step.
module CASE-SYNTAX
  imports INT-SYNTAX
  syntax S ::= a(Int) | b(Int)
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  configuration <k> $PGM:S </k>
  rule <k> a(X) => b(X) </k> [owise, priority(40)]
endmodule
