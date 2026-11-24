// A rule of the text for the sort predicate kompile generates (isFoo), at a pattern of the sort Foo,
// giving false: the twin of t343's rule.
module T344-PRED-USER-EQUATION-FALSE
  imports BOOL
  syntax Foo ::= "a" [symbol(a)] | pair(Foo, Foo) [symbol(pair)]
  rule isFoo(pair(_, _)) => false
endmodule
