// A cell of multiplicity * and type Set whose content sort has two values, go and done, and a rule
// that writes one instance where the collection stands. The kompiled text states the cell's sort a
// subsort of the collection's sort and the collection sort's no-junk sentence; this entry rules on
// whether those sentences, with the text's other sentences and SET.Set's prose, have a model.
module T261-CELL-NOJUNK-FINITE
  syntax Cmd ::= "go" [symbol(go)] | "done" [symbol(done)]
  syntax KItem ::= intro(Cmd) [symbol(intro)]
  configuration <t> <k> $PGM:K </k> <xs> <x multiplicity="*" type="Set"> go </x> </xs> </t>
  rule <k> intro(C) => .K ... </k> <xs> (.Bag => <x> C </x>) ... </xs>
endmodule
