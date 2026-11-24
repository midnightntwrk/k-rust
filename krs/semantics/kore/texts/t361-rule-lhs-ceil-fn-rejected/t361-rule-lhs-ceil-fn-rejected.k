// A function application under #Ceil in a rewrite rule's left side.
module T361-RULE-LHS-CEIL-FN-REJECTED
  imports INT
  syntax Exp ::= go(Int) [symbol(go)] | "done" [symbol(done)] | "other" [symbol(other)]
  rule <k> go(X) #And #Ceil(1 /Int X) => done ... </k>
endmodule
