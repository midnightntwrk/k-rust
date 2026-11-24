// Constructor productions (no function attribute) declared with assoc, comm, idem and unit, alone
// and together, each in a sort of its own beside a nullary constructor and with Int below it.
module T406-CTOR-ALGEBRAIC-ATTRIBUTE
  imports INT
  // comm alone
  syntax P ::= Int | "p0" [symbol(p0)] | p(P, P) [comm, symbol(p)]
  // assoc alone
  syntax Q ::= Int | "q0" [symbol(q0)] | q(Q, Q) [assoc, symbol(q)]
  // idem alone
  syntax R ::= Int | "r0" [symbol(r0)] | r(R, R) [idem, symbol(r)]
  // unit alone, with the unit a constructor of the sort
  syntax U ::= Int | "u0" [symbol(u0)] | u(U, U) [unit(u0), symbol(u)]
  // assoc and comm
  syntax V ::= Int | "v0" [symbol(v0)] | v(V, V) [assoc, comm, symbol(v)]
  // all four
  syntax W ::= Int | "w0" [symbol(w0)] | w(W, W) [assoc, comm, idem, unit(w0), symbol(w)]
endmodule
