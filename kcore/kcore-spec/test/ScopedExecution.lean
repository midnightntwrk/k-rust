import KcoreSpec.ScopedExecution

namespace ScopedExecutionTest
open KCore KCore.Parse KoreAML ML

private def single (ss : List Kore.Sentence) : Kore.Definition := ⟨[], [⟨⟨⟨"MAIN"⟩⟩, ss, []⟩]⟩
private def sortDecl (s : String) : Kore.Sentence := .sort ⟨⟨⟨s⟩⟩, [], []⟩
private def marks := [attr "constructor", attr "functional"]
private def sig := single [sortDecl "SortS", symbolDecl "Lblz" [] "S" marks,
  symbolDecl "Lbls" ["S"] "S" marks, symbolDecl "Lblbare" [] "S" []]
private def rs := [Spec.ReadingId.functionalAttr]
private def start := ap "Lbls" [ap "Lblz" []]

#eval show IO Unit from do
  let .ok (.declarations d) := readDefinition sig | throw (IO.userError "declaration read")
  let .ok f := d.declaredStart rs start | throw (IO.userError "evidenced constructor tree refused")
  unless f.sort == "SortS" do throw (IO.userError "wrong start sort")
  let .error (.valueHead "Lblbare") := d.declaredStart rs (ap "Lblbare" [])
    | throw (IO.userError "bare symbol supplied a value")
  let .error (.valueHead "Lbls") := d.declaredStart [] start
    | throw (IO.userError "functional reading was not selected")
  let .error (.invalidPattern (.pattern (.argCount _ 1 0))) := d.declaredStart rs (ap "Lbls" [])
    | throw (IO.userError "ill-formed start classified as unsupported")
  let .error (.invalidPattern (.pattern (.undeclaredSymbol _))) := d.declaredStart rs (ap "dotk" [])
    | throw (IO.userError "inactive KSEQ supplied a start")
  let k := single [sortDecl "SortS"]
  let .ok (.declarations d) := readDefinition k | throw (IO.userError "sort-only read")
  let .error (.sortDomain s) := d.declaredStart rs (.top (srt "S")) | throw (IO.userError "invented sort carrier")
  unless s == srt "S" do throw (IO.userError "wrong carrier in refusal")

-- The constructor templates must use the exact KORE names, also when there is no Sort prefix.
#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition
    "[] module M sort A{} [] sort B{} [] symbol z{}():A{} [constructor{}(),functional{}()] symbol f{}(A{},A{}):B{} [constructor{}(),functional{}()] endmodule []")
  let .ok (.declarations d) := readDefinition k | throw (IO.userError "unprefixed sorts")
  let .ok final := d.declaredStart rs (ap "f" [ap "z" [], ap "z" []]) | throw (IO.userError "two arguments from A")
  unless final.sort == "B" do throw (IO.userError "result sort B")
  let .error (.invalidPattern (.pattern (.argSort _ _ _ _))) :=
    d.declaredStart rs (ap "f" [ap "z" [], ap "f" [ap "z" [], ap "z" []]])
    | throw (IO.userError "argument with another declared sort")

private def slot := RegisteredSlot.sort ⟨0, by decide⟩
private theorem off : (DeclarationNames.ofText (selectedText sig 0)).active slot.head = false := by decide +kernel

-- One change of interpretation preserves the domain schema, Γ, the step relation, the denotation
-- of this start and the domain at its declared sort. The perturbation at the slot is unrestricted.
example {d : DeclarationRead (selectedText sig 0)} (f : DeclarationRead.Final d rs start)
    {M : Type} {I J : Interpretation KoreAML.Sym M} (app : I.evalApp = J.evalApp)
    (other : ∀ σ, σ ≠ slot.head → I.evalSymb σ = J.evalSymb σ) (e : Valuation M) :
    (I ⊧ᴵP d.valueSchema rs ↔ J ⊧ᴵP d.valueSchema rs) ∧
    (I ⊧ᴵP Faithful.readΓ rs (.declarations (k := sig) d) ↔ J ⊧ᴵP Faithful.readΓ rs (.declarations (k := sig) d)) ∧
    (∀ a b, SortedStep.Steps I a b ↔ SortedStep.Steps J a b) ∧
    (KoreAML.den start).interpret I e = (KoreAML.den start).interpret J e ∧
    (inhOf (sym (.sort f.sort))).interpret I e = (inhOf (sym (.sort f.sort))).interpret J e := by
  obtain ⟨hs, hg, hn⟩ := d.inactive_slot_checks f.schema slot off app other
  exact ⟨hs, hg, hn, f.inactive_slot slot off app other e⟩

example (k : Kore.Definition) (d : KCore.Definition) (cs : List Spec.ConvReading) :
    Faithful.readΓ rs (.configured (k := k) d) = Faithful.Γ d.sem ∧
    TieCheck.readTieCheck rs cs (.configured (k := k) d) = TieCheck.tieCheck rs cs k d.sem ∧
    TieCheck.readSchemaCheck rs cs (.configured (k := k) d) = TieCheck.schemaDomainsCheck rs cs k d.sem :=
  ⟨rfl, rfl, rfl⟩

end ScopedExecutionTest
