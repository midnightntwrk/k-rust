requires "probe22.k"
module PROBE22-CANCELC
  imports EVIDENCE-PROBE22
  claim <k> hold(X:A, c) => hold(c, c) </k> requires f(X) ==K f(c)
endmodule
