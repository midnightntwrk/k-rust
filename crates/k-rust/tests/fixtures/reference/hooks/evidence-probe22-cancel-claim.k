requires "probe22.k"
module PROBE22-CANCEL
  imports EVIDENCE-PROBE22
  claim <k> hold(X:A, Y:A) => hold(Y, Y) </k> requires f(X) ==K f(Y)
endmodule
