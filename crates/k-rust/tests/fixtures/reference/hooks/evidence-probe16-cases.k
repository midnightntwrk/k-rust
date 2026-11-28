module EVIDENCE-PROBE16-CASES-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= probe(Int)
endmodule

module EVIDENCE-PROBE16-CASES
  imports EVIDENCE-PROBE16-CASES-SYNTAX
  imports STRING
  imports FLOAT
  imports ARRAY
  imports RANGEMAP
  imports SET
  imports K-EQUAL
  configuration <k> $PGM:Pgm </k>

  // Give the observers their operands in a separate rewrite so that the
  // frontend cannot constant-fold the operation under measurement.
  syntax KItem ::= countIn(String, String) | readExponent(Float)
                 | compareArrays(Array, Array) | inspectRanges(RangeMap)
                 | rangesAndSize(Set, Int)
  rule <k> countIn(S, T) => countAllOccurrences(S, T) </k>
  rule <k> readExponent(F) => exponentFloat(F) </k>
  rule <k> compareArrays(A, B) => A ==K B </k>
  rule <k> inspectRanges(M) => rangesAndSize(keys(M), size(M)) </k>

  rule <k> probe(1) => countIn("aaa", "aa") </k>
  rule <k> probe(2) => countIn("aaaa", "aa") </k>
  rule <k> probe(3) => countIn("abab", "ab") </k>

  rule <k> probe(4) => readExponent(1.0) </k>
  rule <k> probe(5) => readExponent(2.0) </k>
  rule <k> probe(6) => readExponent(0.5) </k>
  rule <k> probe(7) => readExponent(1.0f) </k>
  rule <k> probe(8) => readExponent(2.2250738585072014e-308) </k>
  rule <k> probe(9) => readExponent(4.9406564584124654e-324) </k>

  rule <k> probe(10) => compareArrays(makeArray(2, 0), makeArray(2, 0) [ 0 <- 0 ]) </k>
  rule <k> probe(11) => compareArrays(makeArray(2, 0) [ 0 <- 0 ], makeArray(2, 0) [ 0 <- 0 ]) </k>

  // Each update starts with a singleton. Neither expression concatenates maps.
  rule <k> probe(12) => inspectRanges(([0, 1) r|-> 1) [ [1, 2) <- 1 ]) </k>
  rule <k> probe(13) => inspectRanges(updateRangeMap([0, 1) r|-> 1, [1, 2) r|-> 1)) </k>
endmodule
