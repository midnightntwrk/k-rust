// MInt at two widths, so that the kompiled text writes each width sort's declaration and the sorts SortMInt{X} at them.
module T800-MINT-KORE-WIDTH
  imports MINT-SYNTAX
  syntax MInt{64}
  syntax MInt{8}
  syntax S ::= c(MInt{64}) | d(MInt{8})
endmodule
