// A variable no left side binds, held on the right side only under a function: an existential
// under f (c), an existential held only by the ensures (c2), and a set variable whose right
// occurrence is under the function g (cs), each on a head of its own.
module T310-RHS-OPEN-UNDER-FN
  imports INT
  imports BOOL
  syntax Exp ::= a() [symbol(a)] | c() [symbol(c)] | d(Int) [symbol(d)] | c2() [symbol(c2)]
               | cs(Exp, Exp) [symbol(cs)] | ds(Exp) [symbol(ds)]
  syntax Int ::= f(Int) [function, total, symbol(f)]
  syntax Exp ::= g(Exp) [function, symbol(g)]
  rule f(X) => X *Int X
  rule g(_) => a()
  rule <k> c() => d(f(?Z:Int)) ... </k>
  rule <k> c2() => c2() ... </k> ensures ?Z ==Int 0
  rule <k> cs(@S, @S) => ds(g(@S)) ... </k>
endmodule
