module T409-PRIORITY-NOT-NUMERAL
  imports INT
  syntax S ::= a(Int) | b(Int) | c(Int)
  rule a(X) => b(X) [priority(-1)]
  rule a(X) => c(X)
endmodule
