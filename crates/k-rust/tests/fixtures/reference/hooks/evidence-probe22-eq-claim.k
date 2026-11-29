requires "probe22.k"
module PROBE22-EQ
  imports EVIDENCE-PROBE22
  claim <k> hold(X:A, Y:A) => ok </k> requires f(X) ==K f(Y)
endmodule
