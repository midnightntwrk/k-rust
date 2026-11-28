module EVIDENCE-NAN14-CASES-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= probe(Int)
endmodule

module EVIDENCE-NAN14-CASES
  imports EVIDENCE-NAN14-CASES-SYNTAX
  imports FLOAT
  imports K-EQUAL
  imports STRING
  imports SET
  imports MAP
  configuration <k> $PGM:Pgm </k>

  // Keep the Float hooks in the kompiled rules so each backend receives the call.
  syntax Float ::= operand(Float) [function]
  rule operand(F) => F

  rule <k> probe(1) => NaN ==K NaN </k> [label(eq-default)]
  rule <k> probe(2) => operand(NaN) ==Float NaN </k>
  rule <k> probe(3) => operand(NaN) =/=Float NaN </k>
  rule <k> probe(4) => NaNf ==K NaNf </k> [label(eq-single)]
  rule <k> probe(5) => operand(NaNf) ==Float NaNf </k>
  rule <k> probe(6) => operand(NaNf) =/=Float NaNf </k>
  rule <k> probe(7) => NaNd ==K NaNd </k> [label(eq-double)]
  rule <k> probe(8) => operand(NaNd) ==Float NaNd </k>
  rule <k> probe(9) => operand(NaNd) =/=Float NaNd </k>
  rule <k> probe(10) => NaNf ==K NaNd </k> [label(eq-cross)]

  rule <k> probe(11) => signFloat(operand(NaN)) </k>
  rule <k> probe(12) => signFloat(--Float operand(NaN)) </k>
  rule <k> probe(13) => signFloat(absFloat(operand(NaN))) </k>
  rule <k> probe(14) => signFloat(operand(0.0) /Float 0.0) </k>
  rule <k> probe(15) => signFloat(--Float (operand(0.0) /Float 0.0)) </k> [label(sign-neg-quotient)]
  rule <k> probe(16) => (operand(0.0) /Float 0.0) ==K NaN </k>
  rule <k> probe(17) => (--Float operand(NaN)) ==K NaN </k>
  rule <k> probe(18) => Float2String(operand(NaN)) </k>
  rule <k> probe(19) => Float2String(--Float operand(NaN)) </k>
  rule <k> probe(20) => Float2String(operand(0.0) /Float 0.0) </k>

  rule <k> probe(21) => size(SetItem(NaN) SetItem(NaN)) </k>
  rule <k> probe(22) => size((.Set |Set SetItem(NaN)) |Set SetItem(NaN)) </k>
  syntax Map ::= updatedNaNMap() [function]
  rule updatedNaNMap() => (.Map [NaN <- 1]) [NaN <- 2]
  rule <k> probe(23) => updatedNaNMap() </k>
  rule <k> probe(24) => size(updatedNaNMap()) </k>

  rule <k> probe(25) => isNaN(operand(NaN)) </k>
  rule <k> probe(26) => isNaN(operand(NaNf)) </k>
  rule <k> probe(27) => isNaN(operand(NaNd)) </k>
  rule <k> probe(28) => isNaN(--Float operand(NaN)) </k>
  rule <k> probe(29) => isNaN(absFloat(operand(NaN))) </k>
  rule <k> probe(30) => isNaN(operand(0.0) /Float 0.0) </k>
  rule <k> probe(31) => isNaN(--Float (operand(0.0) /Float 0.0)) </k>
endmodule
