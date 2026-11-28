module EVIDENCE-NAN14B-CASES-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= probe(Int)
endmodule

module EVIDENCE-NAN14B-CASES
  imports EVIDENCE-NAN14B-CASES-SYNTAX
  imports FLOAT
  imports K-EQUAL
  imports SET
  imports MAP
  configuration <k> $PGM:Pgm </k>

  rule <k> probe(1) => NaN ==K NaNd </k> [label(eq-default-d)]
  rule <k> probe(2) => size(SetItem(NaN) |Set SetItem(NaNd)) </k>
  rule <k> probe(3) => size((.Map [NaN <- 1]) [NaNd <- 2]) </k>

  rule <k> probe(4) => NaN ==K NaNp53x11 </k> [label(eq-default-p53)]
  rule <k> probe(5) => size(SetItem(NaN) |Set SetItem(NaNp53x11)) </k>
  rule <k> probe(6) => size((.Map [NaN <- 1]) [NaNp53x11 <- 2]) </k>

  rule <k> probe(7) => NaNd ==K NaND </k> [label(eq-d-upper)]
  rule <k> probe(8) => size(SetItem(NaNd) |Set SetItem(NaND)) </k>
  rule <k> probe(9) => size((.Map [NaNd <- 1]) [NaND <- 2]) </k>

  rule <k> probe(10) => NaNf ==K NaNp24x8 </k> [label(eq-f-p24)]
  rule <k> probe(11) => size(SetItem(NaNf) |Set SetItem(NaNp24x8)) </k>
  rule <k> probe(12) => size((.Map [NaNf <- 1]) [NaNp24x8 <- 2]) </k>

  rule <k> probe(13) => NaNf ==K NaNF </k> [label(eq-f-upper)]
  rule <k> probe(14) => size(SetItem(NaNf) |Set SetItem(NaNF)) </k>
  rule <k> probe(15) => size((.Map [NaNf <- 1]) [NaNF <- 2]) </k>

  rule <k> probe(16) => NaN ==K NaN </k> [label(eq-control)]
  rule <k> probe(17) => size(SetItem(NaN) |Set SetItem(NaN)) </k>
  rule <k> probe(18) => size((.Map [NaN <- 1]) [NaN <- 2]) </k>

  // Keep signFloat in the kompiled rules for backend evaluation.
  syntax Float ::= operand(Float) [function]
  rule operand(F) => F
  rule <k> probe(19) => signFloat(operand(NaN)) </k>
  rule <k> probe(20) => signFloat(operand(NaNd)) </k>
  rule <k> probe(21) => signFloat(operand(NaNp53x11)) </k>
  rule <k> probe(22) => signFloat(operand(NaND)) </k>
  rule <k> probe(23) => signFloat(operand(NaNf)) </k>
  rule <k> probe(24) => signFloat(operand(NaNp24x8)) </k>
  rule <k> probe(25) => signFloat(operand(NaNF)) </k>

  // Let kompile evaluate the two format queries on the bare literal.
  rule <k> probe(26) => precisionFloat(NaN) </k> [label(default-precision)]
  rule <k> probe(27) => exponentBitsFloat(NaN) </k> [label(default-exponent-bits)]

  rule <k> probe(28) => 1.0 ==K 1.0d </k> [label(eq-one-default-d)]
  rule <k> probe(29) => size(SetItem(1.0) |Set SetItem(1.0d)) </k>
  rule <k> probe(30) => size((.Map [1.0 <- 1]) [1.0d <- 2]) </k>

  rule <k> probe(31) => 1.0 ==K 1.0p53x11 </k> [label(eq-one-default-p53)]
  rule <k> probe(32) => size(SetItem(1.0) |Set SetItem(1.0p53x11)) </k>
  rule <k> probe(33) => size((.Map [1.0 <- 1]) [1.0p53x11 <- 2]) </k>

  rule <k> probe(34) => 1.0d ==K 1.0D </k> [label(eq-one-d-upper)]
  rule <k> probe(35) => size(SetItem(1.0d) |Set SetItem(1.0D)) </k>
  rule <k> probe(36) => size((.Map [1.0d <- 1]) [1.0D <- 2]) </k>

  rule <k> probe(37) => 1.0f ==K 1.0p24x8 </k> [label(eq-one-f-p24)]
  rule <k> probe(38) => size(SetItem(1.0f) |Set SetItem(1.0p24x8)) </k>
  rule <k> probe(39) => size((.Map [1.0f <- 1]) [1.0p24x8 <- 2]) </k>

  rule <k> probe(40) => Infinity ==K Infinityd </k> [label(eq-inf-default-d)]
  rule <k> probe(41) => size(SetItem(Infinity) |Set SetItem(Infinityd)) </k>
  rule <k> probe(42) => size((.Map [Infinity <- 1]) [Infinityd <- 2]) </k>

  rule <k> probe(43) => Infinityf ==K Infinityp24x8 </k> [label(eq-inf-f-p24)]
  rule <k> probe(44) => size(SetItem(Infinityf) |Set SetItem(Infinityp24x8)) </k>
  rule <k> probe(45) => size((.Map [Infinityf <- 1]) [Infinityp24x8 <- 2]) </k>

  rule <k> probe(46) => 1.0 ==K 1.0 </k> [label(eq-one-control)]
  rule <k> probe(47) => size(SetItem(1.0) |Set SetItem(1.0)) </k>
  rule <k> probe(48) => size((.Map [1.0 <- 1]) [1.0 <- 2]) </k>

  rule <k> probe(49) => 1.0 ==K 1.00 </k> [label(eq-one-mantissa)]
  rule <k> probe(50) => size(SetItem(1.0) |Set SetItem(1.00)) </k>
  rule <k> probe(51) => size((.Map [1.0 <- 1]) [1.00 <- 2]) </k>
endmodule
