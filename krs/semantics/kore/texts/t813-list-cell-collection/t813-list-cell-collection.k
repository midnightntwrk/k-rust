// A cell <y> of multiplicity * and type List under <ys>, whose content sort Cmd has the two values
// go and done. Four rules after the manual's introduction and elimination rules for a List cell
// collection: front adds an instance at the front, back adds one at the back, pop takes the
// instance at the front and popback the one at the back, each with the collection in its left side.
module T813-LIST-CELL-COLLECTION
  syntax Cmd ::= "go" [symbol(go)] | "done" [symbol(done)]
  syntax KItem ::= front(Cmd) [symbol(front)] | back(Cmd) [symbol(back)]
                 | "pop" [symbol(pop)] | "popback" [symbol(popback)]
  configuration <t> <k> $PGM:K </k> <ys> <y multiplicity="*" type="List"> go </y> </ys> </t>
  rule <k> front(C) => .K ... </k> <ys> (.Bag => <y> C </y>) ... </ys>
  rule <k> back(C) => .K ... </k> <ys> ... (.Bag => <y> C </y>) </ys>
  rule <k> pop => C ... </k> <ys> (<y> C </y> => .Bag) ... </ys>
  rule <k> popback => C ... </k> <ys> ... (<y> C </y> => .Bag) </ys>
endmodule
