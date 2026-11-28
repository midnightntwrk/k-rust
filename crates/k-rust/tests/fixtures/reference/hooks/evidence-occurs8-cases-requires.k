requires "evidence-occurs8-cases.k"
module EVIDENCE-OCCURS8-CASES-REQUIRES
  imports EVIDENCE-OCCURS8-CASES
  claim <k> hold(Y:T) => found </k> requires Y ==K s(Y)
endmodule
