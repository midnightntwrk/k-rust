requires "evidence-probes.k"

module EVIDENCE-ZERO-SIGN
  imports EVIDENCE-PROBES-CASES

  rule <k> pc =>
       ListItem(observeZero(f(-0.0) -Float f(0.0)))    // 01 binary64
       ListItem(observeZero(f(0.0) -Float f(-0.0)))    // 02
       ListItem(observeZero(f(-0.0) +Float f(-0.0)))   // 03
       ListItem(observeZero(f(0.0) +Float f(-0.0)))    // 04
       ListItem(observeZero(f(-0.0) +Float f(0.0)))    // 05
       ListItem(observeZero(f(1.0) +Float f(-1.0)))    // 06
       ListItem(observeZero(f(-1.0) +Float f(1.0)))    // 07
       ListItem(observeZero(f(-1.0) -Float f(-1.0)))   // 08
       ListItem(observeZero(f(-0.0f) -Float f(0.0f)))  // 09 binary32
       ListItem(observeZero(f(0.0f) -Float f(-0.0f)))  // 10
       ... </k>
endmodule
