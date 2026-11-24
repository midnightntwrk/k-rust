// A constructor overloading a function, twice: plus at Exp over the function plus at Int, whose
// equation gives one value at different arguments, and cap at Gas over the function cap at N,
// whose equation gives a value built by another constructor of Gas.
module T330-OVL-FUN-CTOR
  imports INT
  syntax Exp ::= Int
  syntax Exp ::= Exp "+" Exp [symbol(plusExp), overload(plus)]
  syntax Int ::= Int "+" Int [function, symbol(plusInt), overload(plus)]
  rule I1:Int + I2:Int => I1 +Int I2

  syntax N ::= "z" [symbol(z)]
  syntax Gas ::= N | "inf" [symbol(inf)]
  syntax Gas ::= cap(Gas) [symbol(capGas), overload(cap)]
  syntax Gas ::= cap(N)   [function, total, symbol(capN), overload(cap)]
  rule cap(z) => inf
endmodule
