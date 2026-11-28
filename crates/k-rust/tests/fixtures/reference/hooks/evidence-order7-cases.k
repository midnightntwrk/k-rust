module EVIDENCE-ORDER7-CASES-SYNTAX
  imports FLOAT-SYNTAX
  syntax Subject ::= angle(Float, Float) | power(Float, Float)
  syntax Pgm ::= raw(Subject) | zero(Subject) | scaled(Subject)
endmodule

module EVIDENCE-ORDER7-CASES
  imports EVIDENCE-ORDER7-CASES-SYNTAX
  imports FLOAT
  configuration <k> $PGM:Pgm </k>

  syntax Float ::= value(Subject) [function]
  rule value(angle(A,B)) => atan2Float(A,B)
  rule value(power(A,B)) => A ^Float B

  rule <k> raw(S) => value(S) </k>
  rule <k> zero(S) => value(S) ==Float 0.0 </k>
  rule <k> scaled(S) => Float2Int(value(S) *Float 1000000.0) </k>
endmodule
