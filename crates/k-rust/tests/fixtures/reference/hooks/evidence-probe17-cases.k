module EVIDENCE-PROBE17-CASES-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= probe(Int)
endmodule

module EVIDENCE-PROBE17-CASES
  imports EVIDENCE-PROBE17-CASES-SYNTAX
  imports STRING
  imports MAP
  imports SET
  imports K-EQUAL
  configuration <k> $PGM:Pgm </k>

  syntax ProbeKey ::= r"key[0-9]+" [token]
  syntax ProbeKey ::= unknownKey(Int) [function, total]

  // Pass the scrutinee through a rewrite, including the argument to the
  // uncovered function, so that the observer runs in the interpreter.
  syntax KItem ::= compareKey(Int) | setKeys(Int) | mapKeys(Int)
                 | equalTokens(ProbeKey, ProbeKey)
                 | replaceEvery(String, String, String)
                 | replaceUpTo(String, String, String, Int)
  rule <k> compareKey(I) => unknownKey(I) ==K #token("key0", "ProbeKey") </k>
  rule <k> setKeys(I) => size(SetItem(unknownKey(I)) SetItem(#token("key0", "ProbeKey"))) </k>
  rule <k> mapKeys(I) => size((unknownKey(I) |-> 0) (#token("key0", "ProbeKey") |-> 0)) </k>
  rule <k> equalTokens(A, B) => A ==K B </k>
  rule <k> replaceEvery(S, T, R) => replaceAll(S, T, R) </k>
  rule <k> replaceUpTo(S, T, R, N) => replace(S, T, R, N) </k>

  rule <k> probe(1) => compareKey(0) </k>
  rule <k> probe(2) => setKeys(0) </k>
  rule <k> probe(3) => mapKeys(0) </k>
  rule <k> probe(4) => equalTokens(#token("key0", "ProbeKey"), #token("key0", "ProbeKey")) </k>
  rule <k> probe(5) => replaceEvery("aaa", "aa", "b") </k>
  rule <k> probe(6) => replaceUpTo("aaa", "aa", "b", 2) </k>
  rule <k> probe(7) => replaceEvery("abab", "ab", "b") </k>
  rule <k> probe(8) => replaceUpTo("a", "a", "b", 18446744073709551616) </k>
  rule <k> probe(9) => replaceUpTo("a", "a", "b", 1) </k>
endmodule
