// A rule whose right side holds #Bottom under a constructor (go), one whose right side is an
// existential conjoined with #Bottom (c), and one whose ensures no value of its existential
// variable satisfies (e), each on a head of its own.
module T308-RULE-RHS-BOTTOM-INSIDE
  imports INT
  imports BOOL
  syntax Exp ::= go(Int) [symbol(go)] | pair(Int, Int) [symbol(pair)]
               | c() [symbol(c)] | e() [symbol(e)] | d(Int) [symbol(d)]
  syntax Int ::= f(Int) [function, symbol(f)]
  rule f(0) => 1
  rule <k> go(X) => pair(f(X), #Bottom) ... </k>
  rule <k> c() => d(?Z:Int) #And #Bottom ... </k>
  rule <k> e() => d(?Z:Int) ... </k> ensures ?Z *Int 2 ==Int 1
endmodule
