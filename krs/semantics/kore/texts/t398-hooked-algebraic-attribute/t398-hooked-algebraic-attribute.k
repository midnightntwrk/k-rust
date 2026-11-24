// Hooked symbols of INT that belong to no collection, declared with assoc, comm, idem and unit:
// one whose hook satisfies the laws it is declared with, one whose hook violates them.
module T398-HOOKED-ALGEBRAIC-ATTRIBUTE
  imports INT
  syntax Int ::= zero() [function, total, symbol(zero)]
  rule zero() => 0
  // INT.add: associative and commutative, with unit 0, and not idempotent.
  syntax Int ::= hadd(Int, Int) [function, total, assoc, comm, unit(zero), hook(INT.add), symbol(hadd)]
  // INT.max: associative, commutative and idempotent.
  syntax Int ::= hmax(Int, Int) [function, total, assoc, comm, idem, hook(INT.max), symbol(hmax)]
  // INT.sub: none of the four laws holds of it.
  syntax Int ::= hsub(Int, Int) [function, total, assoc, comm, idem, unit(zero), hook(INT.sub), symbol(hsub)]
endmodule
