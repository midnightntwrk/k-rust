// #Exists on a function equation's right side: over Int, the body an integer that the argument
// pins down where one exists (h); in an alternative of #Or, over a sort S whose one constructor
// s takes an S (fl, with k and lp functions with no equation); a binder of S that the body does
// not hold, no argument being of sort S (p).
module T312-EQ-EXISTS-UNCONFINED
  imports INT
  imports BOOL
  syntax S ::= s(S) [symbol(s)] | lp() [function, symbol(lp)]
  syntax Bool ::= k(S) [function, symbol(k)] | fl() [function, symbol(fl)] | p(Bool) [function, symbol(p)]
  syntax Int ::= h(Int) [function, symbol(h)]
  rule h(X) => #Exists Z:Int. (Z #And {(Z *Int 2 ==Int X) #Equals true})
  rule fl() => true #Or (#Exists B:S. (k(B) #And {B #Equals lp()}))
  rule p(X) => #Exists Z:S. X
endmodule
