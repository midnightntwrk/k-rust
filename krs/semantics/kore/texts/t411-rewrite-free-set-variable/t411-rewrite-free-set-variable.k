module T411-REWRITE-FREE-SET-VARIABLE
  imports INT
  syntax S ::= a(Int) | b(Int) | c(Int)
  rule a(@X) => b(@X)
  rule a(X) => c(X) [priority(60)]
endmodule
