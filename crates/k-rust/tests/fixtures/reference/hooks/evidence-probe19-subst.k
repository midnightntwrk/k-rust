requires "substitution.md"

module EVIDENCE-PROBE19-SUBST-SYNTAX
  imports KVAR-SYNTAX
  syntax Exp ::= KVar
               | "let" KVar "=" Exp "in" Exp [binder]
               | "lam" KVar "." Exp [binder]
  syntax Pgm ::= one(Exp, KVar, KVar) | many(Exp, KVar, KVar)
endmodule

module EVIDENCE-PROBE19-SUBST
  imports EVIDENCE-PROBE19-SUBST-SYNTAX
  imports SUBSTITUTION
  configuration <k> $PGM:Pgm </k>
  rule <k> one(T, A, B) => T[A / B] </k>
endmodule

module EVIDENCE-PROBE19-SUBST-MANY
  imports EVIDENCE-PROBE19-SUBST
  imports MAP
  rule <k> many(T, X, Y) => T[X |-> Y] </k>
endmodule
