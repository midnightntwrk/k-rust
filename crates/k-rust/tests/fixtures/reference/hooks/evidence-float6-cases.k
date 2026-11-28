module EVIDENCE-FLOAT6-CASES-SYNTAX
  imports INT-SYNTAX
  imports FLOAT-SYNTAX
  syntax Subject ::= hi(Int, Int) | literal(Float)
                   | plus(Subject, Float) | times(Subject, Float)
  syntax Pgm ::= raw(Subject) | facts(Subject, Float, Float)
               | integer(Subject) | versus(Subject, Int, Int)
               | greater(Subject, Float) | less(Subject, Float) | equal(Subject, Float)
               | infinite(Subject) | nan(Subject)
endmodule

module EVIDENCE-FLOAT6-CASES
  imports EVIDENCE-FLOAT6-CASES-SYNTAX
  imports FLOAT
  configuration <k> $PGM:Pgm </k>

  syntax Float ::= value(Subject) [function]
  rule value(hi(P,E)) => maxValueFloat(P,E)
  rule value(literal(F)) => F
  rule value(plus(S,F)) => value(S) +Float F
  rule value(times(S,F)) => value(S) *Float F

  syntax KItem ::= classify(Float, Float, Float) [function]
                 | flags(Bool, Bool, Bool, Bool, Bool)
                 | compare(Float, Float) [function]
                 | ordering(Bool, Bool, Bool)
  rule <k> raw(S) => value(S) </k>
  rule <k> facts(S,Z,I) => classify(value(S),Z,I) </k>
  rule classify(F,Z,I) => flags(F >Float Z, F <Float I, F ==Float I,
                                isInfinite(F), isNaN(F))
  rule <k> integer(S) => Float2Int(value(S)) </k>
  rule <k> versus(S,P,E) => compare(value(S),maxValueFloat(P,E)) </k>
  rule compare(F,M) => ordering(F <Float M, F ==Float M, F >Float M)
  rule <k> greater(S,F) => value(S) >Float F </k>
  rule <k> less(S,F) => value(S) <Float F </k>
  rule <k> equal(S,F) => value(S) ==Float F </k>
  rule <k> infinite(S) => isInfinite(value(S)) </k>
  rule <k> nan(S) => isNaN(value(S)) </k>
endmodule
