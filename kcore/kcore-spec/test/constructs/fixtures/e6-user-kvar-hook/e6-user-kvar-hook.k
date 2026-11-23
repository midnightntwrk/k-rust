// A user's file declaring a sort as KVAR-SYNTAX declares KVar (`[token, hook(KVAR.KVar)]`), and a
// constructor over it. The declaration is read by its content, whoever wrote it: a token sort of the
// definition's own whose hook no library sort has (Parse.ownTokenHookedSort?), its values its
// literals, as KVAR-SYNTAX's KVar in a K installation's file; the constructor over it is read.
module E6-USER-KVAR-HOOK
  imports INT
  syntax Name [token, hook(KVAR.KVar)]
  syntax KItem ::= go(Name) [symbol(go)]
endmodule
