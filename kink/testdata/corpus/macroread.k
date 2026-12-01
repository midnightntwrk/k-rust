// A program a macro expands rests on the reading the macro rule's parse took: `lit()` is
// `kw(abc)` only where the rule's `abc` is the literal `Kw`, which a regular expression of the
// rule view at a higher precedence also matches (literal-own-prec-in-rule-view). `plain()` is
// the control: its macro rule's parse takes no reading.
module MACROREAD
  imports BOOL
  syntax Kw ::= "abc" [token, prec(1)]
  syntax KItem ::= kw(Kw) | done() | lit() [macro] | plain() [macro]
  rule lit() => kw(abc)
  rule plain() => done()
  configuration <k> $PGM:KItem </k>
  rule <k> kw(_) => done() </k>
endmodule
