// A text that imports K-EQUAL-SYNTAX and not K-EQUAL, with a requires that is a conjunction #And:
// on an equation, and on a rule.
module T352-KEQ-SYNTAX-ONLY-AND
  imports K-EQUAL-SYNTAX
  imports BOOL-SYNTAX
  syntax Bool ::= f(Bool) [function, symbol(f)]
  syntax Cmd ::= go(Bool) [symbol(go)] | "done" [symbol(done)]
  rule f(B) => true requires B #And true
  rule go(B) => done requires B #And true
endmodule
