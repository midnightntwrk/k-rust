module E3-EQ-EXISTS-NOENS-ONE-ML
  imports BOOL
  syntax One ::= "one" [symbol(one)]
  syntax One ::= f(Bool) [function, symbol(f)]
  rule f(_) => #Exists B:One. B
endmodule
