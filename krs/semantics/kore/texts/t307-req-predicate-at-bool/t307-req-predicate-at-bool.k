// A predicate pattern at Bool as a rule's whole requires, on six heads, each beside a rule of
// priority 60 that steps it to other: #Ceil (gc), #Top (gt), #Floor of a #Ceil (gf), #Exists (ge),
// #Forall (ga) and #Implies (gi).
module T307-REQ-PREDICATE-AT-BOOL
  imports INT
  imports BOOL
  syntax Exp ::= gc(Int) [symbol(gc)] | gt(Int) [symbol(gt)] | gf(Int) [symbol(gf)]
               | ge(Int) [symbol(ge)] | ga(Int) [symbol(ga)] | gi(Int) [symbol(gi)]
               | "done" [symbol(done)] | "other" [symbol(other)]
  syntax Int ::= f(Int) [function, symbol(f)]
  rule f(X) => X
  rule <k> gc(X) => done ... </k> requires #Ceil(1 /Int X)
  rule <k> gc(_) => other ... </k> [priority(60)]
  rule <k> gt(_) => done ... </k> requires #Top
  rule <k> gt(_) => other ... </k> [priority(60)]
  rule <k> gf(X) => done ... </k> requires #Floor(#Ceil(1 /Int X):Bool)
  rule <k> gf(_) => other ... </k> [priority(60)]
  rule <k> ge(X) => done ... </k> requires #Exists Y:Int. {X #Equals Y +Int 1}
  rule <k> ge(_) => other ... </k> [priority(60)]
  rule <k> ga(_) => done ... </k> requires #Forall Y:Int. {f(Y) #Equals Y}
  rule <k> ga(_) => other ... </k> [priority(60)]
  rule <k> gi(X) => done ... </k> requires {X #Equals 1} #Implies #Ceil(1 /Int X)
  rule <k> gi(_) => other ... </k> [priority(60)]
endmodule
