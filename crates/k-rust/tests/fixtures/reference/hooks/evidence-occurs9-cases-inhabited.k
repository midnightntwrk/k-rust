requires "evidence-occurs9-cases.k"
module EVIDENCE-OCCURS9-CASES-INHABITED
  imports EVIDENCE-OCCURS9-CASES
  claim <k> hold(Y:T) => found </k> requires Y ==K s(z)
endmodule
