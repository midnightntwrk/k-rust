// A vending machine. A program is one customer's session: commands separated by `;`.
// `coin N` adds N to the credit; `slug N` is a worn coin, which the machine may keep (adding N)
// or return (adding nothing), so a session holding one has two runs; `buy P` sells an item
// priced P where the credit covers it, and stops the session otherwise; `refund` returns the
// credit.
module VENDING-SYNTAX
  imports INT-SYNTAX
  syntax Cmd  ::= "coin" Int  [symbol(coin)]
                | "slug" Int  [symbol(slug)]
                | "buy" Int   [symbol(buy)]
                | "refund"    [symbol(refund)]
  syntax Cmds ::= Cmd
                | Cmd ";" Cmds [symbol(seq)]
endmodule

module VENDING
  imports VENDING-SYNTAX
  imports INT
  imports BOOL
  imports STRING
  configuration <T>
                  <k> $PGM:Cmds </k>
                  <credit> 0 </credit>
                  <vended> 0 </vended>
                  <returned> 0 </returned>
                </T>

  rule [next]: <k> C:Cmd ; Cs:Cmds => C ~> Cs ... </k>
  rule [coin]: <k> coin N => .K ... </k> <credit> C => C +Int N </credit>
  rule [slug-kept]: <k> slug N => .K ... </k> <credit> C => C +Int N </credit>
  rule [slug-returned]: <k> slug _ => .K ... </k>
  rule [buy]: <k> buy P => .K ... </k>
              <credit> C => C -Int P </credit>
              <vended> V => V +Int 1 </vended>
    requires P <=Int C
  rule [refund]: <k> refund => .K ... </k>
                 <credit> C => 0 </credit>
                 <returned> R => R +Int C </returned>

  // The ends FLOW.toml declares (`[[end]]`): functions of the configuration, which no rule
  // applies. A session the machine served ran every command ...
  syntax Bool ::= served(TCell) [function, total, symbol(served)]
  rule served(<T> <k> .K </k> _:CreditCell _:VendedCell _:ReturnedCell </T>) => true
  rule served(_) => false [owise]

  // ... and an unpaid one stopped at a `buy` its credit does not cover, short by `shortfall`.
  syntax Bool ::= unpaid(TCell) [function, total, symbol(unpaid)]
  rule unpaid(<T> <k> buy P ~> _ </k> <credit> C </credit> _:VendedCell _:ReturnedCell </T>)
    => P >Int C
  rule unpaid(_) => false [owise]

  syntax String ::= shortfall(TCell) [function, symbol(shortfall)]
  rule shortfall(<T> <k> buy P ~> _ </k> <credit> C </credit> _:VendedCell _:ReturnedCell </T>)
    => "short by " +String Int2String(P -Int C)
endmodule
