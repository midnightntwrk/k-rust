// A rewrite rule carrying owise and priority(200), beside a second rewrite rule over the same left side.
module T369-RULE-OWISE-PRIO200-SIBLING-REJECTED
  imports INT
  imports BOOL
  syntax Cmd ::= a(Int) [symbol(a)] | b(Int) [symbol(b)] | c() [symbol(c)]
  configuration <k> $PGM:Cmd </k>
  rule <k> a(X) => b(X) </k> [owise, priority(200)]
  rule <k> a(_) => c() </k>
endmodule
