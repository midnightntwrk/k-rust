// Flow fixture (R3): subtraction, each step counted in a second cell, so that a parse which
// regroups a subtraction changes the result left in <k> and not the count in <steps>.
module STEPS-SYNTAX
  imports INT-SYNTAX
  syntax Exp ::= Int
               | "(" Exp ")" [bracket]
               > left:
                 Exp "-" Exp [strict, symbol(sub)]
endmodule

module STEPS
  imports STEPS-SYNTAX
  imports INT
  configuration <k> $PGM:Exp </k> <steps> 0 </steps>

  syntax KResult ::= Int
  rule [sub]: <k> I1:Int - I2:Int => I1 -Int I2 ... </k> <steps> N:Int => N +Int 1 </steps>
endmodule
