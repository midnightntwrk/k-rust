// Set and List patterns of two frame variables on a rule's left side: two frames alone, an element
// beside two frames, and (List) an element between two frames.
module T812-COLLECTION-PATTERNS-TWO-FRAMES
  imports INT
  imports SET
  imports LIST
  syntax Exp ::= s(Set) | se(Set) | l(List) | lh(List) | lm(List)
               | rs(Set) | rse(KItem, Set) | rl(List) | rlh(KItem, List) | rlm(KItem, List)
  rule <k> s(S1:Set _S2:Set) => rs(S1) ... </k>
  rule <k> se(SetItem(X) S1:Set _S2:Set) => rse(X, S1) ... </k>
  rule <k> l(L1:List _L2:List) => rl(L1) ... </k>
  rule <k> lh(ListItem(X) L1:List _L2:List) => rlh(X, L1) ... </k>
  rule <k> lm(L1:List ListItem(X) _L2:List) => rlm(X, L1) ... </k>
endmodule
