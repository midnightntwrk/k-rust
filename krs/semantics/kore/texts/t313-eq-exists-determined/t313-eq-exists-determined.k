// Existential equations whose value the text may determine: a binder the body does not hold (p at
// Bool, q at Int), a binder named like the argument (pa), a total function whose right side is
// the Booleans other than false (fb), and a nested binder under notBool (fn).
module T313-EQ-EXISTS-DETERMINED
  imports INT
  imports BOOL
  syntax Bool ::= p(Bool) [function, symbol(p)] | pa(Bool) [function, symbol(pa)]
                | fb() [function, total, symbol(fb)] | fn(Bool) [function, symbol(fn)]
  syntax Int ::= q(Int) [function, symbol(q)]
  rule p(X) => #Exists Z:Int. X
  rule q(X) => #Exists Z:Int. X
  rule pa(X) => #Exists X:Bool. X
  rule fb() => #Exists B:Bool. (B #And #Not({B #Equals false}))
  rule fn(X) => #Exists B:Bool. notBool(#Exists C:Bool. (C #And {C #Equals B}))
endmodule
