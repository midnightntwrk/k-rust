// A ? variable alone on a function equation's right side, named by its ensures.
module T364-EQ-RHS-QUESTION-VAR-REJECTED
  imports INT
  syntax Int ::= h(Int) [function, symbol(h)]
  rule h(X) => ?Z ensures ?Z *Int 2 ==Int X
endmodule
