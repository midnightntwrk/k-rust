// A sort T with two constructor productions, z and s(T). The kompiled text writes their functional,
// no-confusion and no-junk sentences; this entry rules on whether those sentences, or the statement
// that z and s are constructors for T in matching logic's sense, state that every element of T is
// built by finitely many applications of z and s, so that no element e of T is s(e).
module T710-CTOR-TERMS-FINITE
  syntax T ::= "z" [symbol(z)] | s(T) [symbol(s)]
endmodule
