// The String2Bytes/Bytes2String pair off decision 1's census (definition-exclusion v11). KCore's
// text settles the map between a byte and a character (kk:t461-bytes-string-char-map, latin1; a
// registry row `bytes-string-char-map`, default `latin1`, until T461ROWS): each byte is the
// character whose code point is its value, and each character of code point at most 255 is the
// byte of its value. A settled point has no reading, so no leaf records one. k-rust evaluates
// exactly that map (k-rust-backend `builtin/bytes.rs`), so a run that evaluates the pair reads a
// determined value, and nothing is excluded for the hooks themselves.
// - enc(I): String2Bytes of the one-character string of code point I + 1, read back as an
//   unsigned big-endian Int. From enc(232) it is "é" (U+00E9), the byte 0xe9, done(233); a mutant
//   that respells the rule's `1` to `0` reads "è", the byte 0xe8, done(232).
// - dec(I): Bytes2String of the one byte of value I + 1, read back by ordChar. From dec(232) it is
//   the byte 0xe9, "é", done(233); the same respelling gives done(232).
// - At a code point above 255 the map names no byte sequence, so String2Bytes takes no value
//   there: k-rust leaves the application unevaluated on every route (the hook is `total`, so it
//   denotes some Bytes the definition does not name). enc(255) reads chrChar(256), "Ā". A run
//   whose end holds that application states no Int, so a comparison through it must be no kill:
//   a mutant respelling `1` to `2` on enc(254) reads "Ā" where the baseline reads "ÿ", done(255).
module LATIN1-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= enc(Int) [symbol(enc)]
                | dec(Int) [symbol(dec)]
                | done(Int) [symbol(done)]
endmodule
module LATIN1
  imports LATIN1-SYNTAX
  imports INT
  imports STRING
  imports BYTES
  configuration <k> $PGM:Prog </k>
  rule [enc]: <k> enc(I) => done(Bytes2Int(String2Bytes(chrChar(I +Int 1)), BE, Unsigned)) </k>
  rule [dec]: <k> dec(I) => done(ordChar(Bytes2String(Int2Bytes(I +Int 1, BE, Unsigned)))) </k>
endmodule
