// Flow fixture ([run] determinacy, kink trust.md "What a determinacy kill trusts"): a program
// shows an integer in decimal. A digit of base 10 is never a letter, so no run of the baseline
// reads a value the definition leaves open; `Base2String`'s letter case is one
// (domains.md: "determined by the backend"), which k-rust notes on a run that takes a letter
// digit (class `letter-case`).
module DETERMINACY-SYNTAX
  imports INT-SYNTAX
  imports STRING-SYNTAX
  syntax Prog ::= start(Int) [symbol(start)]
                | str(String) [symbol(str)]
endmodule

module DETERMINACY
  imports DETERMINACY-SYNTAX
  imports INT
  imports STRING
  configuration <k> $PGM:Prog </k>
  rule [show]: <k> start(I) => str(Base2String(I, 10)) </k>
endmodule
