// The K literals of the entry's points, each the result of a rule, so that kore.txt holds the
// string literal kompile writes for each: rule escaped's literal, the escape of U+0100, and rule
// verbatim's, the character itself, both the string of U+0100 alone; rule mixed's, the string of
// U+0061 U+0100 U+0062; and rule bytes's, the string of the two code points U+00C4 and U+0080.
// The literals of escaped, verbatim and mixed are KCore's PROBE13 fixture's
// (crates/k-rust/tests/fixtures/reference/hooks/evidence-str13-cases.k:20-22).
module T713-STRING-CODE-POINT-ABOVE-255
  imports STRING
  syntax KItem ::= "escaped" | "verbatim" | "mixed" | "bytes"
  rule <k> escaped => "\u0100" </k> [label(escaped)]
  rule <k> verbatim => "Ā" </k> [label(verbatim)]
  rule <k> mixed => "aĀb" </k> [label(mixed)]
  rule <k> bytes => "\xc4\x80" </k> [label(bytes)]
endmodule
