// A constructor cap at Gas overloading the function cap at N, of result N, with cap(z) => z, and
// the constructor in a rule's left side.
module T331-OVL-FUN-LHS-SYNTAX
  imports INT-SYNTAX
  syntax N ::= "z" [symbol(z)]
  syntax Gas ::= N
  syntax Gas ::= "inf" [symbol(inf)]
  syntax Gas ::= cap(Gas) [symbol(capGas), overload(cap)]
  syntax N ::= cap(N) [function, total, symbol(capN), overload(cap)]
  syntax Pgm ::= run(Gas) [symbol(run)]
  syntax Pgm ::= done(Gas) [symbol(done)]
endmodule

module T331-OVL-FUN-LHS
  imports T331-OVL-FUN-LHS-SYNTAX
  imports INT
  configuration <k> $PGM:Pgm </k>
  rule cap(z) => z
  rule <k> run(cap(G:Gas)) => done(G) </k>
endmodule
