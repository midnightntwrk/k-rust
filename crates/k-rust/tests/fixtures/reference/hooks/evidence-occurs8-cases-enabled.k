requires "evidence-occurs8-cases.k"
module EVIDENCE-OCCURS8-CASES-ENABLED
  imports EVIDENCE-OCCURS8-CASES
  claim <k> check(Y:T, z) => found </k> requires Y ==K z
endmodule
