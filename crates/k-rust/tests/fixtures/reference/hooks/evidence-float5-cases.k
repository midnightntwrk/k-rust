module EVIDENCE-FLOAT5-CASES-SYNTAX
  imports INT-SYNTAX
  imports FLOAT-SYNTAX
  syntax Subject ::= lo(Int, Int) | hi(Int, Int) | literal(Float)
  syntax Pgm ::= sample(Subject, Int, Float)
endmodule

module EVIDENCE-FLOAT5-CASES
  imports EVIDENCE-FLOAT5-CASES-SYNTAX
  imports FLOAT
  configuration <k> $PGM:Pgm </k>

  syntax Float ::= value(Subject) [function]
  rule value(lo(P,E)) => minValueFloat(P,E)
  rule value(hi(P,E)) => maxValueFloat(P,E)
  rule value(literal(F)) => F

  // The facts use the literal zero of the subject's format. The separate
  // comparisons also accept another literal for a direct bounds check.
  syntax KItem ::= observe(Float, Int, Float) [function]
                 | facts(Bool, Bool, Bool, Bool, Int, Int)
  rule <k> sample(S,I,Z) => observe(value(S),I,Z) </k>
  rule observe(F,0,_) => F
  rule observe(F,1,Z) => facts(F >Float Z, F ==Float Z, isInfinite(F),
                               isNaN(F), precisionFloat(F), exponentBitsFloat(F))
  rule observe(F,2,_) => Float2Int(F)
  rule observe(F,3,Z) => F >Float Z
  rule observe(F,4,Z) => F ==Float Z
  rule observe(F,5,_) => isInfinite(F)
  rule observe(F,6,_) => isNaN(F)
  rule observe(F,7,_) => precisionFloat(F)
  rule observe(F,8,_) => exponentBitsFloat(F)
  rule observe(F,9,_) => F >Float maxValueFloat(precisionFloat(F),exponentBitsFloat(F))
endmodule
