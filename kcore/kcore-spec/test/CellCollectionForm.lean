import KcoreSpec.Parse
import KcoreSpec.Spec
import KoreParser.Parser

namespace CellCollectionForm
open KCore

private def decls := r#"[]
module M
  sort SortX{} []
  hooked-sort SortY{} [hook{}("SET.Set"),element{}(entry{}())]
  symbol parent{}(SortY{}) : SortX{} [cell{}()]
  symbol instance{}() : SortX{} [cell{}()]
  symbol entry{}(SortX{}) : SortY{} []
  symbol embed{A,B}(A) : B [sortInjection{}()]
  symbol other{A,B}(A) : B []
endmodule []
"#

private def text := (Kore.parseDefinition decls).toOption.get!
private def C := Spec.namedSort "SortX"
private def Y := Spec.namedSort "SortY"
private def v := Spec.evarK "Renamed" C

private def arm (n : String) (target : Kore.KSort) : Kore.Pattern :=
  .exist target v (.app ⟨⟨n⟩⟩ [C, target] [.var (.evar v)])

private def sentence (target : Kore.KSort) (arms : List Kore.Pattern) : Kore.Axiom :=
  ⟨[], .or target arms, [⟨⟨⟨"constructor"⟩⟩, [], []⟩]⟩

private def err := sentence Y [arm "embed" Y, .bottom Y]
private def names : Parse.Names :=
  { Parse.Names.empty with cellText := some text, cellPairs := [("X","Y")] }

-- Attribute-independent, including when attribute-based classification would take precedence.
private def decorated : Kore.Axiom :=
  { err with attributes := [⟨⟨⟨"simplification"⟩⟩, [], []⟩] }

def exactForm : Bool := [err, decorated].all fun ax =>
  Spec.dropOf? text ⟨17, "M", ax⟩ == some Spec.CellErratum.cellCollectionNoJunk.key &&
  Parse.classifyAxiom names ax == .unread (.erratum .cellCollectionNoJunk)

#guard exactForm

-- Each mutation stays in the theory and retains the parser's previous classification.
#guard [sentence Y [arm "embed" Y, .bottom Y, .bottom Y],
        sentence Y [arm "other" Y, .bottom Y],
        sentence C [arm "embed" C, .bottom C],
        sentence Y [arm "embed" C, .bottom Y],
        sentence Y [arm "embed" Y, .bottom C],
        { err with sortVars := [⟨⟨⟨"R"⟩⟩⟩] }].all fun ax =>
  (Spec.dropOf? text ⟨17, "M", ax⟩).isNone &&
  Parse.classifyAxiom names ax == Parse.classifyAxiom { names with cellText := none } ax

private def extraArm := sentence Y [arm "inj" Y, .bottom Y, .bottom Y]

-- The parser still accounts for the broader constructor form at a recorded pair.
#guard Parse.classifyAxiom names extraArm == .unread .cellCollectionInjection
#guard (Spec.dropOf? text ⟨17, "M", extraArm⟩).isNone

end CellCollectionForm
