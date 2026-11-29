module EVIDENCE-PROBE21-LIST-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= fill(Int, Int, Int) | fillFour(Int, Int, Int) | fillEmpty(Int, Int, Int)
               | updateOne(Int, Int) | updateTwo(Int, Int, Int) | updateThree(Int, Int, Int, Int)
               | trim(Int, Int) | getAt(Int) | setAt(Int, Int) | make(Int, Int)
endmodule

module EVIDENCE-PROBE21-LIST
  imports EVIDENCE-PROBE21-LIST-SYNTAX
  imports LIST
  configuration <k> $PGM:Pgm </k>

  rule <k> fill(I, N, V) => fillList(ListItem(1) ListItem(2), I, N, V) </k>
  rule <k> fillFour(I, N, V) => fillList(ListItem(1) ListItem(2) ListItem(3) ListItem(4), I, N, V) </k>
  rule <k> fillEmpty(I, N, V) => fillList(.List, I, N, V) </k>

  rule <k> updateOne(I, A) => updateList(ListItem(1) ListItem(2), I, ListItem(A)) </k>
  rule <k> updateTwo(I, A, B) => updateList(ListItem(1) ListItem(2), I, ListItem(A) ListItem(B)) </k>
  rule <k> updateThree(I, A, B, C) => updateList(ListItem(1) ListItem(2), I, ListItem(A) ListItem(B) ListItem(C)) </k>

  rule <k> trim(A, B) => range(ListItem(1) ListItem(2), A, B) </k>
  rule <k> getAt(I) => (ListItem(1) ListItem(2))[I] </k>
  rule <k> setAt(I, V) => (ListItem(1) ListItem(2))[I <- V] </k>
  rule <k> make(N, V) => makeList(N, V) </k>
endmodule
