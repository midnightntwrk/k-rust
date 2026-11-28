requires "evidence-bytes10-cases.string.k"

module EVIDENCE-STR11-CASES-SYNTAX
  imports BYTES10-STRING-SYNTAX
  syntax Pgm ::= ordinal(String) | roundTrip(String) | joined(String, String)
               | slice(String, Int, Int) | search(String, String, Int) | asBytes(String)
endmodule

module EVIDENCE-STR11-CASES
  imports EVIDENCE-STR11-CASES-SYNTAX
  imports BYTES10-OBSERVE
  imports BYTES
  syntax KItem ::= result(String, Int, Points) | report(String) [function]
  rule report(S) => result(S, lengthString(S), points(S, 0, lengthString(S)))
  configuration <k> $PGM:Pgm </k>
  rule <k> literal(S) => report(S) </k>
  rule <k> ordinal(S) => ordChar(S) </k>
  rule <k> character(I) => report(chrChar(I)) </k>
  rule <k> roundTrip(S) => report(chrChar(ordChar(S))) </k>
  rule <k> joined(S,T) => report(S +String T) </k>
  rule <k> slice(S,I,J) => report(substrString(S,I,J)) </k>
  rule <k> search(S,T,I) => findString(S,T,I) </k>
  rule <k> asBytes(S) => String2Bytes(S) </k>
endmodule
