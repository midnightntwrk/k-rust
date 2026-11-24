// Two sets with an element in common: (a) at the library Set sort, S SetItem(1) at S = SetItem(1);
// (b) at a cell collection of multiplicity="*" and type="Set", two instances <x> 1 </x> put into
// the empty collection by one right side. Two entry points: the program a(SetItem(1)) runs part
// (a) alone, b(1) part (b) alone; the case's program go reaches both. Each part has a second rule
// of the same priority whose result always has a value (doneA, doneB), so that its configuration
// has a successor whatever the overlap gives.
module CASE-SYNTAX
  imports INT-SYNTAX
  imports SET
  syntax S ::= "go" | a(Set) | b(Int) | ra(Set) | "rb" | "doneA" | "doneB"
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  imports SET
  configuration <t> <k> $PGM:S </k> <xs> <x multiplicity="*" type="Set"> 0 </x> </xs> </t>
  rule <k> go => a(SetItem(1)) </k>
  rule <k> go => b(1) </k>
  rule <k> a(S) => ra(S SetItem(1)) </k>
  rule <k> a(_) => doneA </k>
  rule <k> b(I) => rb </k> <xs> .Bag => <x> I </x> <x> I </x> </xs>
  rule <k> b(_) => doneB </k>
endmodule
