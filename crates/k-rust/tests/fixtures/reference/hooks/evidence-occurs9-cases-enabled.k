requires "evidence-occurs9-cases.k"
module EVIDENCE-OCCURS9-CASES-ENABLED
  imports EVIDENCE-OCCURS9-CASES
  claim <k> check(Y:T, s(z)) => found </k> requires Y ==K s(z)
endmodule
