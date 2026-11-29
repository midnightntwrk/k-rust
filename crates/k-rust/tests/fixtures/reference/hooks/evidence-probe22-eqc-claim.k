requires "probe22.k"
module PROBE22-EQC
  imports EVIDENCE-PROBE22
  claim <k> hold(X:A, c) => ok </k> requires f(X) ==K f(c)
endmodule
