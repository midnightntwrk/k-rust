// The parametric premise's check at a cell collection (kink-patch tests/premise.rs): K-EQUAL's
// `=/=K` equation where a fresh constructor is inserted at the instance sort of a Map cell
// collection, so that an instance whose key no key equation computes keeps its injection and
// `==K` meets it against its collection (k-rust's `cell-below-its-collection` reading).
module PREMISE-CELLS
  imports BASIC-K
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax Val ::= "z" [symbol(z)]
  configuration <k> .K </k>
                <accts>
                  <acct multiplicity="*" type="Map">
                    <id> 0 </id>
                    <bal> 0 </bal>
                  </acct>
                </accts>
endmodule
