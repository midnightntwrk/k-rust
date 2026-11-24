/-
  KCore, tooling (compiled, not reviewed). Of each reason the reader refuses a text with
  (`RefusalReason`), which kind of refusal it is: the text has **no meaning** (it is no
  well-formed, well-sorted KORE theory: a pattern or an application against its declaration's
  sorts or arity), or it is **unsupported** (a meaningful theory, possibly one whose
  models disagree on what the reading would fix, that KCore does not read). The second kind is
  what a KCore gap is; the first is no gap, as no reading could give the text a semantics.
  Attributes are not sentences: an unreadable place, an unknown key, or a `hooked-symbol` that
  names no hook leaves the theory's sentences intact, so refusing it is KCore's choice, `unsupported`
  (owner ruling, 2026-11-24).

  `RefusalReason.kind` is a match with an arm per reason and no wildcard, so a reason added to
  `RefusalReason` does not compile here until it is tagged. An arm marked `UNSURE` is a reason
  that conflates the two kinds (its docstring names cases of each) or whose kind turns on a choice
  the owner makes; it is tagged `unsupported` where it conflates them, since a refusal wrongly
  tagged `noMeaning` hides a gap.
-/
import KcoreSpec.Parse

set_option autoImplicit false

namespace KCore.Parse

/-- The kind of a refusal: the text has no meaning, or it is meaningful KORE KCore does not read. -/
inductive RefusalKind where
  /-- The KORE is ill-formed, or states something contradictory, or is unreadable as logic. -/
  | noMeaning
  /-- Meaningful KORE that KCore does not read (yet). -/
  | unsupported
  deriving Repr, DecidableEq, Inhabited

/-- The kind's name as the refusal's data writes it. -/
def RefusalKind.name : RefusalKind → String
  | .noMeaning => "no-meaning"
  | .unsupported => "unsupported"

/-- The kind of each reason. One arm per reason, no wildcard. -/
def RefusalReason.kind : RefusalReason → RefusalKind
  -- UNSURE: no module is the empty theory, meaningful, but no K definition (no configuration).
  | .noModule => .unsupported
  -- another prelude (another K version, or a changed one) is a theory the registry does not stand for
  | .preludeDiffers => .unsupported
  -- a malformed or doubled `Source`: a place states no sentence, the theory is intact
  | .moduleSource => .unsupported
  -- a malformed or doubled `Location`, as `moduleSource`
  | .moduleLocation => .unsupported
  -- UNSURE: a text without `<generatedTop>`/counter/`<k>` is a theory, not one KCore's
  -- configuration reading covers; no kompiled text lacks them
  | .configuration => .unsupported
  -- a cell of mixed arguments is a well-formed symbol KCore's cell tree does not read
  | .cellShape => .unsupported
  -- a declared `isX`, `projectX`, initializer without its equation is an unconstrained function
  | .missingEquation => .unsupported
  -- the counter's equation of another shape is an equation KCore does not read
  | .counterShape => .unsupported
  -- no `$PGM`, or `$PGM` at two sorts by two initializers: a theory KCore's program reading omits
  | .pgmSort => .unsupported
  -- part of a library module: a theory, which KCore reads only as the whole library's
  | .builtinIncomplete => .unsupported
  -- UNSURE: as logic a macro symbol is a free symbol; its K meaning (its expansion) is not in
  -- the text, so whether the text means what K intends is not decided by the text
  | .macroSymbol => .unsupported
  -- UNSURE: a constructor axiom other than the induced one either states more of the
  -- constructors (meaningful, non-free values) or contradicts the induced ones (no model)
  | .inertMismatch => .unsupported
  -- a cell collection's injection is a well-sorted sentence KCore does not read
  | .cellCollectionInjection => .unsupported
  -- an alias is a definitional abbreviation, meaningful; KCore reads none
  | .aliasDeclaration => .unsupported
  -- an overload axiom of another form is an axiom KCore does not read
  | .overloadAxiom => .unsupported
  -- an axiom of a form kompile writes and KCore does not read
  | .axiomShape => .unsupported
  -- sort parameters and sort variables are KORE's; KCore reads ground sorts only
  | .parametricSort => .unsupported
  -- UNSURE: an undeclared sort is ill-formed KORE (no meaning), but the reason also fires on a
  -- declared sort whose declaration the reader refused (`account`'s note), a cascade
  | .unknownSort => .unsupported
  -- a user sort under a library sort's name (library not imported): its own sort, a name clash
  | .registrySortName => .unsupported
  -- UNSURE: as `unknownSort` (undeclared, or declared and refused); also an equation's head that
  -- is no function of `keyFns`
  | .unknownSymbol => .unsupported
  -- an application of a prelude alias that is not the identity: meaningful, not expanded
  | .aliasApplication => .unsupported
  -- UNSURE: a hooked or constructor instance of a parametric symbol is meaningful; one at sorts
  -- the text does not declare is ill-formed
  | .parametricSymbol => .unsupported
  -- `inj` is declared `inj{From, To}(From)`; another arity is an ill-formed application
  | .injShape => .noMeaning
  -- UNSURE: `Lblite{X}` at an X the definition lacks: ill-formed if X is undeclared, a cascade if
  -- X's declaration was refused (as `unknownSort`)
  | .iteShape => .unsupported
  -- `\or`, `\not`, `\ceil`, `\exists` in a term are matching logic patterns KCore's terms lack
  | .patternConnective => .unsupported
  -- names of variables state nothing (renaming is an equivalence); KCore's naming convention
  | .variableName => .unsupported
  -- UNSURE: in sorted matching logic `X:A` and `X:B` are two variables, so the text is
  -- meaningful; if K's KORE forbids a name at two sorts, it is ill-formed
  | .variableSort => .unsupported
  -- UNSURE: a `\dv` that is no value of its sort denotes nothing (a Bool `maybe`), but `lit?`
  -- also refuses Int texts naming a number (`01`, `+1`) and Floats of a precision `KFloat.spec?` lacks
  | .literal => .unsupported
  -- a `requires` of another form is a condition KCore does not read
  | .requiresShape => .unsupported
  -- a rewrite axiom of another form is a sentence KCore does not read
  | .ruleShape => .unsupported
  -- an `[owise]` premise of another form is a condition KCore does not read
  | .exclusionShape => .unsupported
  -- the text's `[owise]` excludes every other equation, a meaningful order the reading cannot state
  | .owisePriority => .unsupported
  -- a function's application in a pattern is meaningful; matching it needs the function's inverse
  | .functionInPattern => .unsupported
  -- UNSURE: a rule without a unique id is meaningful (ids state nothing); an unreadable place is
  -- the `location` case
  | .sentenceInfo => .unsupported
  -- a declaration's malformed or doubled place, as `moduleSource`
  | .location => .unsupported
  -- `hooked-symbol` naming no hook: as logic an uninterpreted symbol; KCore reads none such
  | .hookAttribute => .unsupported
  -- UNSURE: an element symbol of another arity than the hook's is ill-formed; one missing from the
  -- scan's `userHooked` may be declared and refused, or the library's (a cascade)
  | .collectionShape => .unsupported
  -- the reader's own account of what it read fails: KCore's gap by construction
  | .unaccounted => .unsupported
  -- an overload of another form (cyclic, another lift) is a meaningful axiom KCore does not read
  | .overloadForm => .unsupported
  -- a selector-domain axiom of another form says more than the read clause; meaningful
  | .projectionDomainShape => .unsupported
  -- a generator with laws (a quotient of the free terms), which KCore's values do not represent
  | .openGenerator => .unsupported
  -- UNSURE: a law of another symbol, or not an equation between terms, is meaningful; a law whose
  -- sides are of no one sort (`fnLawSortedOf`) is ill-sorted
  | .lawAxiom => .unsupported
  -- a sort attribute with a meaning for the sort that the reader does not read
  | .sortAttribute => .unsupported
  -- a hooked sort whose hook names a domain the reader does not give
  | .userHookedSort => .unsupported
  -- UNSURE: an attribute changing where or how a rule applies is meaningful; one of no meaning at
  -- a rule, or no key, or two priorities, is ill-formed
  | .ruleAttribute => .unsupported
  -- UNSURE: underdetermined (the condition's truth differs between models of a consistent text):
  -- meaningful by the definition of the kinds; the owner decides whether that is no meaning
  | .openExtent => .unsupported
  -- UNSURE: underdetermined, as `openExtent`
  | .openRequires => .unsupported
  -- UNSURE: underdetermined (models differ on the function's value), as `openExtent`; the Bool
  -- case and the unconfined-existential clause likewise
  | .existentialEquation => .unsupported
  -- an open generator in a pattern: underdetermined, or a preimage KCore does not build
  | .openGeneratorPattern => .unsupported
  -- UNSURE: underdetermined (the range-map entry is silent off its domain), as `openExtent`
  | .rangeMapPattern => .unsupported
  -- an open generator's unit law, for which `ParamSig` has no field
  | .openLaw => .unsupported
  -- every sort is nonempty in a model of the text; `Γ` does not state that: KCore's gap
  | .unheldVariable => .unsupported
  -- a K `function` without `functional` may be many-valued in a model; the 8 is KCore's bound
  | .manyValuedRightSide => .unsupported
  -- set variables are matching logic's; KCore reads patterns of at most one element
  | .setVariable => .unsupported
  -- UNSURE: underdetermined (the successor through an element no value names), as `openExtent`;
  -- the collection case is an arm KCore does not build
  | .openRight => .unsupported
  -- UNSURE: a user symbol under a registry symbol's name is a symbol of its own (meaningful),
  -- unless the library's declaration is also in the text (a name declared twice, ill-formed)
  | .registrySymbolName => .unsupported
  -- UNSURE: an attribute of no meaning at an equation, or no key, is ill-formed; one the reader
  -- cannot show dropping safe may be meaningful
  | .equationAttribute => .unsupported
  -- UNSURE: another constructor on the right contradicts distinctness (no model); the same
  -- constructor may collapse a sort; a function or variable on the right has non-free models
  | .constructorEquation => .unsupported
  -- a law between an open generator's terms, meaningful (a quotient) and not read
  | .openGeneratorEquation => .unsupported
  -- UNSURE: `∃B. f(x̄) = B ∧ E` is underdetermined where several B satisfy E, and has no model
  -- where none does
  | .existentialAxiom => .unsupported
  -- UNSURE: underdetermined (whether `k(1, 2)` is a literal's value or apart), as `openExtent`
  | .ctorResultSort => .unsupported
  -- UNSURE: an equation of a hooked symbol without a hook (see `hookAttribute`), or a compiler's
  -- equation without a user source, a sentence KCore does not read
  | .hookEquation => .unsupported
  -- the reading's `_==K_` needs sentences the text does not state; the text is meaningful
  | .hookEqualityUnstated => .unsupported
  -- a sort predicate's, projection's or initializer's equation saying other than `Γ`: meaningful
  | .generatedEquation => .unsupported
  -- an attribute no text gives a meaning there: it changes no sentence; KCore refuses it
  | .attrOutsideE2 => .unsupported
  -- UNSURE: `\mu`, `\nu`, `\next`, `\iff` and the assoc forms are meaningful matching logic; a
  -- string pattern outside `\dv` has no sort (ill-formed)
  | .unkompiledForm => .unsupported
  -- a key no E2 row has: it changes no sentence; KCore cannot show dropping it is faithful
  | .symbolAttrUnkeyed => .unsupported
  -- a connective's operand not of its sort parameter: no valid KORE pattern (kore-syntax.md:330)
  | .rhsOperandSort => .noMeaning
  -- `syntax B ::= K` states an injection of K into B, meaningful; KCore has no subsort below K
  | .sortAboveK => .unsupported

/-- The catalogue ruling that backs a `noMeaning` reason (NORTH-STAR: a refusal for no meaning
cites a ruling), as its `kk:` id; `uncited` while no catalogue entry rules it, so the gap shows.
`none` for an `unsupported` reason, which claims nothing about the text. -/
def RefusalReason.ruling (r : RefusalReason) : Option String :=
  match r.kind with
  | .unsupported => none
  | .noMeaning => match r with
    -- evidence kore-syntax.md:330 (operand sorts agree with the connective's); no entry yet
    | .rhsOperandSort => some "uncited"
    -- `inj{From, To}(From)` applied at another arity; no entry yet
    | .injShape => some "uncited"
    | _ => some "uncited"

end KCore.Parse
