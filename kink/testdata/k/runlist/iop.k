// KINK-CENSUS-RUNLIST (fz26 P7-SIMPLE-KINK, review R2-S1): iopw.k with rule b, which applies the
// String2Bytes/Bytes2String pair. Until definition-exclusion v11 the pair was on the census and
// excluded the whole definition, every program alike. KCore's text settles the pair's map
// (kk:t461-bytes-string-char-map, latin1; a registry row bytes-string-char-map until T461ROWS)
// and k-rust evaluates exactly it, so each program is judged
// by its own run, as in iopw.k.
module IOP-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= "w" | "g" | "b" | "n"
endmodule

module IOP
  imports IOP-SYNTAX
  imports K-IO
  imports INT
  imports STRING
  imports BYTES
  configuration <k> $PGM:Pgm </k> <r> .K </r>
  rule <k> w => .K ... </k> <r> _ => #write(1, "x") </r>
  rule <k> g => .K ... </k> <r> _ => #getc(0) </r>
  rule <k> b => .K ... </k> <r> _ => Bytes2String(String2Bytes("ab")) </r>
  rule <k> n => .K ... </k> <r> _ => 1 </r>
endmodule
