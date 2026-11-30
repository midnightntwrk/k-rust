module PROBE-SYNTAX
  imports INT-SYNTAX
  syntax Probe ::= probe(Int)
endmodule

module PROBE
  imports PROBE-SYNTAX
  imports INT
  imports STRING
  imports LIST
  configuration <k> $PGM:Probe </k>

  syntax KItem ::= done(List)
  // kk:t466-string-int-conversions-off-syntax (9): the numeral Int2String and Base2String write
  rule <k> probe(0) => done(
         ListItem(Int2String(7))                                   // 01
         ListItem(Int2String(0))                                   // 02
         ListItem(Int2String(-7))                                  // 03
         ListItem(Int2String(123456789012345678901234567890))      // 04
         ListItem(Int2String(-0))                                  // 05
         ListItem(Base2String(5, 2))                               // 06
         ListItem(Base2String(0, 2))                               // 07
         ListItem(Base2String(255, 16))                            // 08
         ListItem(Base2String(-5, 2))                              // 09
         ListItem(Base2String(35, 36))                             // 10
         ListItem(Base2String(8, 8))                               // 11
         ListItem(lengthString(Int2String(7)))                     // 12
         ListItem(lengthString(Base2String(5, 2)))                 // 13
       ) </k>
endmodule
