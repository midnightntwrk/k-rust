module PROBE-SYNTAX
  imports INT-SYNTAX
  syntax Probe ::= probe(Int)
endmodule

module PROBE
  imports PROBE-SYNTAX
  imports INT
  imports STRING
  imports BYTES
  imports LIST
  configuration <k> $PGM:Probe </k>

  syntax KItem ::= done(List)
  // probe(0): Bytes literals (kk:t405-hook-attribute (12)) and the latin1 points (kk:t461-bytes-string-char-map)
  rule <k> probe(0) => done(
         ListItem(Bytes2Int(b"ab", BE, Unsigned))        // 01
         ListItem(lengthBytes(b"ab"))                     // 02
         ListItem(b"ab"[0])                               // 03
         ListItem(b"ab"[1])                               // 04
         ListItem(Bytes2Int(b"\xff", BE, Unsigned))       // 05
         ListItem(lengthBytes(b"\xff\x00\t"))             // 06
         ListItem(b"\xff\x00\t"[2])                       // 07
         ListItem(b"\\\""[0])                             // 08
         ListItem(b"\\\""[1])                             // 09
         ListItem(Int2Bytes(2, 24930, BE))                // 10
         ListItem(Int2Bytes(3, 16711680, BE))             // 11
         ListItem(Int2Bytes(1, 0, BE))                    // 12
         ListItem(lengthString(Bytes2String(b"\xc3\xa9")))            // 13
         ListItem(ordChar(substrString(Bytes2String(b"\xc3\xa9"), 0, 1)))  // 14
         ListItem(ordChar(substrString(Bytes2String(b"\xc3\xa9"), 1, 2)))  // 15
         ListItem(ordChar(Bytes2String(b"\xff")))         // 16
         ListItem(String2Bytes("\xe9"))                   // 17
         ListItem(lengthBytes(String2Bytes("\xe9")))      // 18
         ListItem(String2Bytes("ab"))                     // 19
         ListItem(Bytes2String(b"ab"))                    // 20
       ) </k>
  // probe(1): String2Bytes at a code point above 255, latin1 naming no Bytes there
  rule <k> probe(1) => done(
         ListItem(lengthBytes(String2Bytes("Ā")))   // 21
         ListItem(String2Bytes("Ā"))                 // 22
       ) </k>
endmodule
