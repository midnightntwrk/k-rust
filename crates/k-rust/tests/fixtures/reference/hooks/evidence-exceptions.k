requires "evidence-probes.k"
requires "ffi.md"

module EVIDENCE-EXCEPTIONS
  imports EVIDENCE-PROBES-CASES
  imports FFI

  // One interpreter, one child at a time. Each uncaught exception reaches the
  // normal LLVM termination handler. The parent collects the POSIX wait status.
  // pid_t and int are 32 bits and pointers are 64 bits on the measured Linux host.
  syntax KItem ::= launch(Int, List) | forked(Int, List, Int) | measure(Int)
                 | reaped(Int, List, Int, Int) | waitStatus(Int, Int)
  rule <k> pc => launch(33, .List) ... </k>
  rule <k> launch(N, L) => forked(N, L, Bytes2Int(
             #ffiCall(#functionAddress("fork"), .List, .List, #sint), LE, Signed)) ... </k>
    requires N <=Int 37
  rule <k> launch(38, L) => #free("child status") ~> L ... </k>

  rule <k> forked(N, _, 0) => #log("case " +String Int2String(N)) ~> measure(N) ... </k>
  rule <k> measure(N) => #trace(sample(N)) ... </k>

  rule <k> forked(N, L, PID) => reaped(N, L, PID, Bytes2Int(
             #ffiCall(#functionAddress("wait"),
                      ListItem(Int2Bytes(8, #address(#alloc("child status", 4, 4)), LE)),
                      ListItem(#pointer), #sint), LE, Signed)) ... </k>
    requires PID >Int 0
  rule <k> reaped(N, L, PID, PID) => launch(N +Int 1,
             L ListItem(waitStatus(N, Bytes2Int(#alloc("child status", 4, 4), LE, Unsigned)))) ... </k>
endmodule
