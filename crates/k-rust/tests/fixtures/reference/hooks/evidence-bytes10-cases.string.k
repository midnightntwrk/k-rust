module BYTES10-STRING-SYNTAX
  imports STRING-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= literal(String) | character(Int)
endmodule

module BYTES10-OBSERVE
  imports INT
  imports STRING
  syntax Points ::= "endPoints" | point(Int, Points)
                  | points(String, Int, Int) [function]
  syntax KItem ::= observed(Int, Points) | inspectString(String) [function]
  rule inspectString(S) => observed(lengthString(S), points(S, 0, lengthString(S)))
  rule points(_, I, I) => endPoints
  rule points(S, I, N) => point(ordChar(substrString(S, I, I +Int 1)), points(S, I +Int 1, N))
    requires I <Int N
endmodule

module BYTES10-STRING
  imports BYTES10-STRING-SYNTAX
  imports BYTES10-OBSERVE
  configuration <k> $PGM:Pgm </k>
  rule <k> literal(S) => inspectString(S) </k>
  rule <k> character(I) => inspectString(chrChar(I)) </k>
endmodule
