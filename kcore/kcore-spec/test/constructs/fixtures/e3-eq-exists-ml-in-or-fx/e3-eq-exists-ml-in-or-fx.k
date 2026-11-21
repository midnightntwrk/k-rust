module E3-EQ-EXISTS-ML-IN-OR-FX
  imports BOOL
  syntax Bool ::= fx(Bool) [function, symbol(fx)]
  rule fx(X) => X #Or (#Exists B:Bool. (B #And {B #Equals X}))
endmodule
