// A definition whose programs are KORE patterns: the syntax module is kore-syntax.k's grammar,
// the one the native kore.k reads its inputs and writes its answers with.
requires "../../../../../krs/semantics/kore/native/kore-syntax.k"

module KORE-PATTERN-SYNTAX
  imports KORE-NATIVE-SYNTAX
endmodule

module KORE-PATTERN
  imports KORE-PATTERN-SYNTAX
  configuration <k> $PGM:KorePattern </k>
endmodule
