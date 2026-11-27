requires "evidence-probes.k"

module EVIDENCE-EMPTY-NEEDLE-CASES
  imports EVIDENCE-PROBES-CASES

  syntax List ::= "boundedReplacements" [function, total]
  rule boundedReplacements =>
       ListItem(replace(s("ab"), s(""), s("x"), i(1)))
       ListItem(replace(s("ab"), s(""), s("x"), i(2)))
       ListItem(replace(s("ab"), s(""), s("x"), i(3)))
       ListItem(replaceFirst(s("ab"), s(""), s("x")))
endmodule

module EVIDENCE-EMPTY-NEEDLE-LLVM [concrete]
  imports EVIDENCE-EMPTY-NEEDLE-CASES

  rule <k> pc =>
       ListItem(countAllOccurrences(s("abc"), s("")))
       ListItem(countAllOccurrences(s(""), s("")))
       ListItem(countAllOccurrences(s("a"), s("")))
       boundedReplacements // replace 1, 2, 3, then replaceFirst
       ListItem(replaceAll(s("ab"), s(""), s("x"))) ... </k>
endmodule

module EVIDENCE-EMPTY-NEEDLE-HASKELL [symbolic]
  imports EVIDENCE-EMPTY-NEEDLE-CASES

  syntax KItem ::= "dispatch" | pendingCount(String, String)
                 | pendingReplaceAll(String, String, String)
  rule <k> pc => boundedReplacements ~> dispatch ... </k>
  // At the branch, krun reports the four completed calls. Each successor
  // identifies the next application before the backend attempts its equations.
  rule <k> _:List ~> dispatch => pendingCount("abc", "") ... </k>
  rule <k> _:List ~> dispatch => pendingCount("", "") ... </k>
  rule <k> _:List ~> dispatch => pendingCount("a", "") ... </k>
  rule <k> _:List ~> dispatch => pendingReplaceAll("ab", "", "x") ... </k>
  rule <k> pendingCount(H, N) => ListItem(countAllOccurrences(H, N)) ... </k>
  rule <k> pendingReplaceAll(H, N, R) => ListItem(replaceAll(H, N, R)) ... </k>
endmodule

module EVIDENCE-EMPTY-NEEDLE
  imports EVIDENCE-EMPTY-NEEDLE-LLVM
  imports EVIDENCE-EMPTY-NEEDLE-HASKELL
endmodule
