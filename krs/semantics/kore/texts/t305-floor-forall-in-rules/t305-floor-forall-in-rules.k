// #Floor and #Forall at a term position of a rewrite rule's side, each rule on a head of its own:
// #Floor of an Int term and of a Bool term on a right side (gi, gb), of a Bool variable and of
// true #Or false on a left side (lb, lo); #Forall over Int on a left side and on a right side
// (li, ri), and over Exp on a left side (c).
module T305-FLOOR-FORALL-IN-RULES
  imports INT
  imports BOOL
  syntax Exp ::= a() [symbol(a)] | b() [symbol(b)] | c(Exp) [symbol(c)] | "done" [symbol(done)]
  syntax Exp ::= gi(Int) [symbol(gi)] | gb(Bool) [symbol(gb)] | lb(Bool) [symbol(lb)] | lo(Bool) [symbol(lo)]
               | li(Int) [symbol(li)] | ri(Int) [symbol(ri)]
  rule [floor-int]:         <k> gi(X) => gi(#Floor(X)) ... </k>
  rule [floor-bool]:        <k> gb(B) => gb(#Floor(B)) ... </k>
  rule [floor-bool-lhs]:    <k> lb(#Floor(_:Bool)) => done ... </k>
  rule [floor-bool-or-lhs]: <k> lo(#Floor(true #Or false)) => done ... </k>
  rule [forall-int-lhs]:    <k> li(#Forall Y:Int. Y) => done ... </k>
  rule [forall-int-rhs]:    <k> ri(_) => ri(#Forall Y:Int. Y) ... </k>
  rule [forall-exp-lhs]:    <k> c(#Forall Y:Exp. Y) => a() ... </k>
endmodule
