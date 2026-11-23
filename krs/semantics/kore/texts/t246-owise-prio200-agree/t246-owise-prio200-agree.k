// A function equation and a rewrite rule, each carrying both owise and priority(200); beside the
// equation, an equation of the default priority.
module T246-OWISE-PRIO200-AGREE
  imports INT
  imports BOOL
  syntax Int ::= f(Int) [function, symbol(f)]
  syntax Cmd ::= a(Int) [symbol(a)] | b(Int) [symbol(b)]
  configuration <k> $PGM:Cmd </k>
  rule f(X) => X requires X >Int 0
  rule f(_) => 0 [owise, priority(200)]
  rule <k> a(X) => b(f(X)) </k> [owise, priority(200)]
endmodule
