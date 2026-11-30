// KINK-CENSUS-RUNLIST (fz26 P7-SIMPLE-KINK review B1): the bytes pair in a left-hand-side map key.
// go("ab") fails the match after evaluating both hooks, so no rule names them. Until
// definition-exclusion v11 the pair was on the census and the definition was excluded. KCore's
// text settles the pair's map (kk:t461-bytes-string-char-map, latin1; a registry row
// bytes-string-char-map until T461ROWS) and k-rust evaluates exactly it, so each program is
// judged by its own run.
module LHS-SYNTAX
  imports DOMAINS-SYNTAX
  syntax Pgm ::= go(String)
endmodule

module LHS
  imports LHS-SYNTAX
  imports DOMAINS
  imports BYTES
  configuration <k> $PGM:Pgm </k> <m> "zz" |-> 7 </m> <r> 0 </r>
  rule <k> go(S:String) => .K ... </k> <m> Bytes2String(String2Bytes(S)) |-> V:Int ... </m> <r> _ => V </r>
endmodule
