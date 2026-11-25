// A token sort with no hook, Key, and two of its tokens, k1 and k2, written as #token terms as
// kk:c39-tokens-preds writes its tokens in rules: isK1 is true at k1 and false at every other
// element of Key, and atK2, a function not declared total, applies it at k2. What a domain value
// of Key denotes in the kompiled text, and whether the two are apart there, is this entry's point.
module T440-HOOKLESS-TOKEN-DV
  imports BOOL
  syntax Key ::= r"k[0-9]+" [token]
  syntax Bool ::= isK1(Key) [function, total, symbol(isK1)]
                | atK2()    [function, symbol(atK2)]
  rule isK1(#token("k1", "Key")) => true
  rule isK1(_) => false [owise]
  rule atK2() => isK1(#token("k2", "Key"))
endmodule
