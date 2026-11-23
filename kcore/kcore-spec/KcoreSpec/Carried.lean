/-
  KCore. The sentences a definition carries as written (`Presentation.carried`): sentences of the
  user module that no part of the semantics reads, which `emit` writes back unchanged, so that the
  tie (`Tied`: the text is `emit` of its reading, up to order) still says the text is exactly what
  was read. Reviewed layer.

  Γ is built from the semantics (`Definition.sem`) and the laws (`Presentation.laws`); no part of it
  reads `Presentation.carried`, so a carried sentence adds no axiom to Γ by construction.
  `carriedOK` says what each carried sentence is (`CarriedForm`), and so what it is to Γ: no axiom
  (a claim), a statement about Γ whose entailment is owed (a lemma), or a statement about a symbol
  Γ does not have that every model of Γ can be extended to satisfy (a macro symbol's declaration and
  `functional` axiom). `Presentation.ok` asks it, so `wf` does.
-/
import KcoreSpec.Kore.Read

set_option autoImplicit false

namespace KCore

open KoreAML.Parse (hasAttr)

/-- The forms of the sentences a definition carries as written. -/
inductive CarriedForm where
  /-- A claim: a goal stated of the theory, no axiom of the text (the text's theory,
  `Kore.Definition.axiomDecls`, holds its axioms only). -/
  | claim
  /-- A lemma: an axiom with the `simplification` attribute whose pattern is no `\rewrites`. The text
  states it of its symbols and defines nothing by it. It is a statement about Γ, not an axiom of Γ:
  the theorems about Γ are theorems about the text where Γ entails the lemma, which is owed (the
  account lists it as owed; a row ties it in a lemma class: entailed, at values, or under a
  hypothesis on the interpretation where it applies a parameter symbol) and not shown by the tie. -/
  | lemma
  /-- The declaration of a macro or alias symbol (`macro`, `macro-rec`, `alias`, `alias-rec`). Its
  applications stand for its expansion, which the text has done: the reader refuses a read sentence
  that applies it (`macroSymbol`), so Γ has no such symbol and no read sentence names it. A
  declaration adds a symbol to the signature and states nothing. -/
  | macroDecl
  /-- The `functional` axiom `∃v. v = f(x₁, …, xₙ)` (its one attribute `functional` besides its
  places, the xᵢ element variables other than v, v of f's result sort) of a symbol f that a carried
  macro declaration declares, without sort parameters, with a result sort that has a value in the
  semantics (`Semantics.valueSorts`). In every model of Γ that sort has an element (a value is a term of the
  constructors and injections, which Γ makes total), so interpreting f as the constant function onto
  one gives a model of the axiom: Γ with it states nothing more of Γ's own symbols. -/
  | macroFunctional
  deriving Repr, DecidableEq, Inhabited

/-- The attributes of a macro or alias symbol's declaration. -/
def macroAttrs (as : List Kore.AppPattern) : Bool :=
  hasAttr as "macro" || hasAttr as "macro-rec" || hasAttr as "alias" || hasAttr as "alias-rec"

/-- The symbol a macro or alias declaration declares without sort parameters, with its result sort
(`none` for a sort-parametric one, which still has the form `macroDecl`). -/
def macroDecl? : Kore.Sentence → Option (String × Option Kore.KSort)
  | .symbol x => if macroAttrs x.attributes then
      some (x.symbol.ident.ident.name, if x.symbol.sortVars.isEmpty then some x.sort else none) else none
  | .hookedSymbol x => if macroAttrs x.attributes then
      some (x.symbol.ident.ident.name, if x.symbol.sortVars.isEmpty then some x.sort else none) else none
  | _ => none

/-- A lemma's form: the `simplification` attribute, and a pattern that is no `\rewrites`. -/
def lemmaAx (a : Kore.Axiom) : Bool :=
  hasAttr a.attributes "simplification" && match a.pattern with
    | .rewrites .. => false
    | _ => true

/-- The attributes that say where a sentence was written (`Source`, `Location`), and nothing about
what it states (`Parse.isPlaceAttr` is this test). -/
def placeAttr (ap : Kore.AppPattern) : Bool :=
  ap.head.ident.name == "org'Stop'kframework'Stop'attributes'Stop'Source" ||
    ap.head.ident.name == "org'Stop'kframework'Stop'attributes'Stop'Location"

/-- The symbol f and v's sort of an axiom `∃v. v = f(x₁, …, xₙ)` whose one attribute is `functional`
besides its places (`placeAttr`: a place states nothing, so the axiom is this form wherever it was
written), f applied at no sort, each xᵢ an element variable other than v. -/
def functionalAx? (a : Kore.Axiom) : Option (String × Kore.KSort) :=
  match a.attributes.filter (!placeAttr ·), a.pattern with
  | [⟨⟨⟨"functional"⟩⟩, [], []⟩], .exist _ v (.equals _ _ (.var (.evar w)) (.app f [] ps)) =>
    if decide (w = v) && ps.all (fun p => match p with
        | .var (.evar x) => !decide (x.var = v.var)
        | _ => false) then some (f.ident.name, v.sort) else none
  | _, _ => none

/-- The form of a carried sentence, among the carried sentences `l` (whose macro declarations a
`functional` axiom's symbol is looked up in), `valueSort` saying which sorts have a value. -/
def carriedForm? (valueSort : Kore.KSort → Bool) (l : List Kore.Sentence) : Kore.Sentence → Option CarriedForm
  | .claim _ => some .claim
  | .axiom a =>
    if lemmaAx a then some .lemma
    else match functionalAx? a with
      | some (f, r) =>
        if (l.filterMap macroDecl?).any (fun (g, r') => g == f && decide (r' = some r)) && valueSort r then
          some .macroFunctional
        else none
      | none => none
  | s => (macroDecl? s).map fun _ => .macroDecl

/-- Every carried sentence has one of the forms (`CarriedForm`). -/
def carriedOK (valueSort : Kore.KSort → Bool) (l : List Kore.Sentence) : Bool :=
  l.all fun s => (carriedForm? valueSort l s).isSome

end KCore
