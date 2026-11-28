module EVIDENCE-STR13-CASES-SYNTAX
  imports STRING
  imports INT
  syntax Pgm ::= lengthOf(String) [symbol(lengthOf)]
               | ordinalOf(String) [symbol(ordinalOf)]
               | sliceOf(String) [symbol(sliceOf)]
               | findB(String) [symbol(findB)]
               | equalStrings(String, String) [symbol(equalStrings)]
               | "escaped" | "verbatim" | "mixed"
endmodule

module EVIDENCE-STR13-CASES
  imports EVIDENCE-STR13-CASES-SYNTAX
  configuration <k> $PGM:Pgm </k>
  rule <k> lengthOf(S) => lengthString(S) </k>
  rule <k> ordinalOf(S) => ordChar(S) </k>
  rule <k> sliceOf(S) => substrString(S, 1, 2) </k>
  rule <k> findB(S) => findString(S, "b", 0) </k>
  rule <k> equalStrings(S,T) => S ==String T </k>
  rule <k> escaped => "\u0100" </k> [label(escaped)]
  rule <k> verbatim => "Ā" </k> [label(verbatim)]
  rule <k> mixed => "aĀb" </k> [label(mixed)]
endmodule
