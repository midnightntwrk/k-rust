requires "json.md"

module EVIDENCE-T805-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= sample(Int)
endmodule

module EVIDENCE-T805
  imports EVIDENCE-T805-SYNTAX
  imports INT
  imports STRING
  imports FLOAT
  imports JSON
  configuration <k> $PGM:Pgm </k>

  // Keep ground hook inputs out of the frontend's constant folding.
  syntax String ::= s(String) [function, total]
  syntax JSON ::= j(JSON) [function, total]
  rule s(X) => X
  rule j(X) => X

  // t805 (2): repeated names.
  rule <k> sample(1) => String2JSON(s("{\"a\":1,\"a\":2}")) </k>
  rule <k> sample(2) => JSON2String(j({ "a" : 1 , "a" : 2 })) </k>
  rule <k> sample(3) => JSON2String(String2JSON(s("{\"a\":1,\"a\":2}"))) </k>
  // t805 (3): a number past binary64.
  rule <k> sample(4) => String2JSON(s("1e400")) </k>
  rule <k> sample(5) => JSON2String(String2JSON(s("1e400"))) </k>
  // t805 (4): a lone high surrogate escape.
  rule <k> sample(6) => String2JSON(s("\"\\ud800\"")) </k>
  rule <k> sample(7) => JSON2String(String2JSON(s("\"\\ud800\""))) </k>
  rule <k> sample(8) => lengthString({String2JSON(s("\"\\ud800\""))}:>String) </k>
  // Controls: in-range numbers, a plain escape, a paired surrogate escape.
  rule <k> sample(9) => String2JSON(s("1e3")) </k>
  rule <k> sample(10) => String2JSON(s("1e308")) </k>
  rule <k> sample(11) => String2JSON(s("\"\\u0041\"")) </k>
  rule <k> sample(12) => String2JSON(s("\"\\ud800\\udc00\"")) </k>
  // t475: whether a number's value or only its printing differs from its text.
  rule <k> sample(13) => {String2JSON(s("1e3"))}:>Float ==Float 1000.0 </k>
  rule <k> sample(14) => Float2String({String2JSON(s("1e3"))}:>Float) </k>
  rule <k> sample(15) => String2JSON(s("1000.0")) </k>
  rule <k> sample(16) => String2JSON(s("2e3")) </k>
  rule <k> sample(17) => String2JSON(s("1.5")) </k>
  rule <k> sample(18) => String2JSON(s("1000")) </k>
  rule <k> sample(19) => String2JSON(s("9e1")) </k>
  rule <k> sample(20) => String2JSON(s("1e340")) </k>
  // t805 (4): a lone low surrogate escape.
  rule <k> sample(21) => String2JSON(s("\"\\udc00\"")) </k>
  rule <k> sample(22) => lengthString({String2JSON(s("\"\\udc00\""))}:>String) </k>
endmodule
