module E3-EQ-EXISTS-ARGNAME-FIX-ML
  imports BOOL
  syntax Bool ::= p(Bool) [function, symbol(p)]
  rule p(X) => #Exists X:Bool. (X #And {X #Equals true})
endmodule
