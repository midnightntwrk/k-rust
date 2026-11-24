// A cell of multiplicity * and type Set, and a rule that writes one instance where the collection
// stands, as the manual's introduction rules do (user_manual.md:1071-1072). The kompiled text states
// the cell's sort a subsort of the collection's sort and the collection sort's no-junk sentence;
// this entry rules on what those sentences, with the prelude's injection triangle, state.
module T260-CELL-COLLECTION-SUBSORT
  imports INT
  syntax KItem ::= intro(Int) [symbol(intro)]
  configuration <t> <k> $PGM:K </k> <xs> <x multiplicity="*" type="Set"> 0 </x> </xs> </t>
  rule <k> intro(I) => .K ... </k> <xs> (.Bag => <x> I </x>) ... </xs>
endmodule
