// N1's second universe text (n1/README.md, "The universe texts"): the [concrete] modules of K 7.1.337's
// builtin files, which universe.k's haskell compile leaves out (user_manual.md:3098: a [concrete]
// module is included only in concrete backends). STRING-BUFFER reaches STRING-BUFFER-HOOKED
// (domains.md:1968-1976) and BYTES reaches BYTES-CONCRETE (domains.md:2227-2229), as K's own modules
// reach them. It is kompiled for the llvm backend, a concrete backend, so its compiled text holds
// them; that the haskell backend leaves them out is a fact about that backend, not about K.
module UNIVERSE-CONCRETE
  imports STRING-BUFFER
  imports BYTES
endmodule
