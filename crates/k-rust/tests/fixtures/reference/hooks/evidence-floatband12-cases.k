module EVIDENCE-FLOATBAND12-CASES-SYNTAX
  imports FLOAT-SYNTAX
  imports STRING-SYNTAX
  imports INT-SYNTAX
  syntax Subject ::= literal(Float) | parsed(String) | hi(Int, Int)
  syntax Pgm ::= compare(Subject, Int, Int, Float) | integer(Subject)
               | spell(Subject) | readBack(Subject)
endmodule

module EVIDENCE-FLOATBAND12-CASES
  imports EVIDENCE-FLOATBAND12-CASES-SYNTAX
  imports FLOAT
  imports STRING
  configuration <k> $PGM:Pgm </k>

  syntax Float ::= value(Subject) [function]
  rule value(literal(F)) => F
  rule value(parsed(S)) => String2Float(S)
  rule value(hi(P,E)) => maxValueFloat(P,E)

  // M is the backend's bound and I is the same-format infinity literal.
  syntax KItem ::= bounds(Float, Float, Float) [function]
                 | flags(Bool, Bool, Bool, Bool)
  rule <k> compare(S,P,E,I) => bounds(value(S),maxValueFloat(P,E),I) </k>
  rule bounds(F,M,I) => flags(F ==Float M, F <Float I, F ==Float I, F >Float M)
  rule <k> integer(S) => Float2Int(value(S)) </k>
  rule <k> spell(S) => Float2String(value(S)) </k>
  rule <k> readBack(S) => String2Float(Float2String(value(S))) ==Float value(S) </k>
endmodule
