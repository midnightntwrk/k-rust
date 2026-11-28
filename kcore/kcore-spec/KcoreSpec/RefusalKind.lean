/-
  KCore, tooling (compiled, not reviewed). Of each reason the reader refuses a text with
  (`RefusalReason`), which kind of refusal it is, and the ticket that is to lift it.

  The kinds (NORTH-STAR):
  - **no meaning**: a cited catalogue ruling says the KORE has none (ill-formed, ill-sorted,
    against its declaration). Coverage.
  - **open**: the text's meaning at the construct rests on an unsettled catalogue entry, the
    entry's full id. A named silence; coverage.
  - **invalid**: a cited catalogue ruling says the KORE is no valid definition, though it would
    have a definite theory (a name declared twice the same way, an import out of order), the
    entry's full id. Coverage.
  - **unsupported**: a meaningful theory (possibly one with no model, or one whose models disagree
    on what the reading would fix) that KCore does not read. A KCore gap, never coverage.
  A reason carries no payload, so it takes the weakest kind over every way it fires: `noMeaning`
  only where a ruling backs each firing, `openPoint` only where each rests on that one entry. As
  the reader is cut (2026-11-24, lanes L16 and L17) three reasons are `noMeaning`, the ill-sorted
  patterns of kk:t412-ill-sorted-application (`injShape`, `illSortedApplication`,
  `rhsOperandSort`), and none is `openPoint`: each other reason fires on a settled entry or on a
  clause no entry rules (owner's verdict on the L16 table). A refusal wrongly tagged
  `noMeaning` or `open` would hide a gap; the converse only leaves one visible.
  Attributes are not sentences: an unreadable place, an unknown key, or a `hooked-symbol` that
  names no hook leaves the theory's sentences intact, so refusing it is KCore's choice,
  `unsupported` (owner ruling, 2026-11-24). No-model is not no-meaning: a well-formed text whose
  theory has no model (the catalogue's `no-model` form) is `unsupported` where the reader refuses it.

  `RefusalReason.kind` and `RefusalReason.ticket` are matches with an arm per reason and no
  wildcard, so a reason added to `RefusalReason` does not compile here until it is tagged. A
  ticket names the KCore work that would lift the refusal, by meaning (`reader-forms`, …), a lane
  (`L9`, `L15`); a `noMeaning` or `openPoint` arm's ticket is its `kk:` id (`ticketCites`, checked
  over every reason by test/RefusalTickets.lean).
-/
import KcoreSpec.Parse

set_option autoImplicit false

namespace KCore.Parse

/-- The kind of a refusal: the text has no meaning, its meaning there is an unsettled catalogue
entry's open point, or it is meaningful KORE KCore does not read. -/
inductive RefusalKind where
  /-- A cited ruling says the KORE has no meaning: ill-formed, ill-sorted, against its declaration. -/
  | noMeaning
  /-- Meaningful KORE that KCore does not read (yet). -/
  | unsupported
  /-- K's text fixes no answer at the construct: the unsettled catalogue entry `entry` (its full
  id, as `t260-cell-collection-subsort`) leaves it open. -/
  | openPoint (entry : String)
  /-- The settled catalogue entry `entry` (its full id) rules the text no valid KORE definition,
  where the text would otherwise have a definite theory. -/
  | invalid (entry : String)
  deriving Repr, DecidableEq, Inhabited

/-- The kind's name as the refusal's data writes it. -/
def RefusalKind.name : RefusalKind → String
  | .noMeaning => "no-meaning"
  | .unsupported => "unsupported"
  | .openPoint _ => "open"
  | .invalid _ => "invalid"

/-- The kind of each reason. One arm per reason, no wildcard. -/
def RefusalReason.kind : RefusalReason → RefusalKind
  -- the empty theory is meaningful matching logic, with no configuration; no entry rules it
  | .noModule => .unsupported
  -- another prelude (another K version, or a changed one) is a theory the registry does not stand for
  | .preludeDiffers => .unsupported
  -- a malformed or doubled `Source`: a place states no sentence, the theory is intact
  | .moduleSource => .unsupported
  -- a malformed or doubled `Location`, as `moduleSource`
  | .moduleLocation => .unsupported
  -- a text without `<generatedTop>`/counter/`<k>` is a theory KCore's configuration reading does
  -- not cover; no kompiled text lacks them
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
  -- as logic a free symbol; what the macro denotes is ruled (kk:t285-macro-registry-name), so the
  -- text has a meaning, whose expansion KORE does not carry
  | .macroSymbol => .unsupported
  -- a constructor axiom other than the induced one states more (meaningful) or contradicts the
  -- induced ones (no model, not no meaning)
  | .inertMismatch => .unsupported
  -- a cell collection's injection is a well-sorted sentence KCore does not read; at a Set cell
  -- collection what it denotes is kk:t260-cell-collection-subsort (3)'s open point (the split is
  -- ticket `reader-open-split`), the second clause rests on no entry
  | .cellCollectionInjection => .unsupported
  -- an alias is a definitional abbreviation, meaningful; KCore reads none
  | .aliasDeclaration => .unsupported
  -- an overload axiom of another form is an axiom KCore does not read
  | .overloadAxiom => .unsupported
  -- an axiom of a form kompile writes and KCore does not read
  | .axiomShape => .unsupported
  -- sort parameters and sort variables are KORE's; KCore reads ground sorts only
  | .parametricSort => .unsupported
  -- an undeclared sort would be ill-formed, but no entry rules it, and the reason also fires on a
  -- declared sort whose declaration the reader refused (a cascade); decided by such an entry and
  -- a split. No KK text fires it
  | .unknownSort => .unsupported
  -- a user sort under a library sort's name (library not imported): its own sort, a name clash
  | .registrySortName => .unsupported
  -- on the KK texts (c95, t280) a user `isFoo(K) : Bool` the reader takes for a generated sort
  -- predicate (`genDeclShape`), the text's own function by kk:t280-user-is-predicate: a reader bug;
  -- the undeclared and cascade clauses fire on none
  | .unknownSymbol => .unsupported
  -- an application of a prelude alias that is not the identity: meaningful, not expanded
  | .aliasApplication => .unsupported
  -- a hooked or constructor instance of a parametric symbol is meaningful (kk:t337-ite-pick-hook);
  -- the clause at undeclared sorts rests on no entry
  | .parametricSymbol => .unsupported
  -- `inj` is declared `inj{From, To}(From)`: an application with other than two sort parameters
  -- and one argument fails validity condition 1a or 1b, so the text is no theory
  -- (kk:t412-ill-sorted-application, settled `invalid`); `inj` at a pair with no written subsort is
  -- valid (kk:t413-inj-no-subsort-pair) and does not reach this reason
  | .injShape => .noMeaning
  -- an application against its declaration in the text fails validity condition 1a or 1b
  -- (kore-syntax.md:325-326), so the text is no theory (kk:t412-ill-sorted-application)
  | .illSortedApplication => .noMeaning
  -- `Lblite{X}` at an X the definition lacks: ill-formed if X is undeclared, a cascade if X's
  -- declaration was refused; no entry decides it (kk:t335-ite-own-symbol rules the own `ite`)
  | .iteShape => .unsupported
  -- `\or`, `\not`, `\ceil`, `\exists` in a term are matching logic patterns KCore's terms lack
  | .patternConnective => .unsupported
  -- names of variables state nothing (renaming is an equivalence); KCore's naming convention
  | .variableName => .unsupported
  -- in sorted matching logic `X:A` and `X:B` are two variables, so the text is meaningful
  | .variableSort => .unsupported
  -- a `\dv` that is no value of its sort (a Bool `maybe`) has no entry; Int texts naming a number
  -- (`01`) are meaningful; Float strings are kk:t90-float-literal-forms's open point (the split is
  -- ticket `reader-open-split`)
  | .literal => .unsupported
  -- a `requires` of another form is a condition KCore does not read
  | .requiresShape => .unsupported
  -- a rewrite axiom of another form is a sentence KCore does not read
  | .ruleShape => .unsupported
  -- an `[owise]` premise of another form is a condition KCore does not read
  | .exclusionShape => .unsupported
  -- the text's `[owise]` excludes every other equation, a meaningful order the reading cannot
  -- state (settled kk:t211-eq-owise-prio250; at priority 40, kk:t212-eq-owise-prio40's open point)
  | .owisePriority => .unsupported
  -- a function's application in a pattern is meaningful; matching it needs the function's inverse
  | .functionInPattern => .unsupported
  -- a rule without a unique id is meaningful (ids state nothing); unreadable places are attributes
  | .sentenceInfo => .unsupported
  -- a declaration's malformed or doubled place, as `moduleSource`
  | .location => .unsupported
  -- `hooked-symbol` naming no hook: as logic an uninterpreted symbol; KCore reads none such
  | .hookAttribute => .unsupported
  -- The written signature is meaningful. The local declaration does not bind this implementation.
  | .localHookSignature => .unsupported
  -- an element symbol of another arity than the hook's would be ill-formed, but no entry rules it;
  -- one declared and refused, or the library's, is a cascade
  | .collectionShape => .unsupported
  -- the reader's own account of what it read fails: KCore's gap by construction
  | .unaccounted => .unsupported
  -- an overload of another form (cyclic, another lift) is a meaningful axiom KCore does not read
  | .overloadForm => .unsupported
  | .overloadMeetMissing => .unsupported
  -- a selector-domain axiom of another form says more than the read clause; meaningful
  | .projectionDomainShape => .unsupported
  -- a generator with laws (a quotient of the free terms), which KCore's values do not represent
  | .openGenerator => .unsupported
  -- a law of another symbol, or not an equation between terms, is meaningful; an ill-sorted law
  -- (`fnLawSortedOf`) rests on no entry
  | .lawAxiom => .unsupported
  -- a sort attribute with a meaning for the sort that the reader does not read
  | .sortAttribute => .unsupported
  -- a hooked sort whose hook names a domain the reader does not give
  | .userHookedSort => .unsupported
  -- an attribute changing where or how a rule applies is meaningful; an attribute of no meaning at
  -- a rule, or two priorities, rests on no entry (owise with priority 40: kk:t213-rule-owise-prio40)
  | .ruleAttribute => .unsupported
  -- two readings of a rewrite axiom's marks that order it differently against a rule of its sort:
  -- meaningful under each, and held open (kk:t410-two-priority-attributes,
  -- kk:t424-rewrite-owise-beside-another-priority, kk:t409-priority-not-numeral)
  | .priorityConflict => .unsupported
  -- the condition's truth differs between models of a consistent text whose meaning is settled
  -- (kk:t305-floor-forall-in-rules): stated, not executed
  | .openExtent => .unsupported
  -- as `openExtent` (settled kk:t320-req-open-linked, kk:t165-heat-req); the cause is
  -- `Semantics.confined`, not an entry
  | .openRequires => .unsupported
  -- models differ on the function's value, the meaning settled (kk:t312-eq-exists-unconfined)
  | .existentialEquation => .unsupported
  -- an open generator in a pattern: underdetermined, or a preimage KCore does not build
  | .openGeneratorPattern => .unsupported
  -- the range-map entry is silent off its domain, the pattern's meaning fixed: as `openExtent`
  | .rangeMapPattern => .unsupported
  -- an open generator's unit law, for which `ParamSig` has no field
  | .openLaw => .unsupported
  -- no declaration or exhibited value supplied the witness for the dropped variable
  | .unheldVariable => .unsupported
  -- under kk:t244-eq-many-valued-no-functional's at-most-one bound a right side of several values
  -- has no model there (kk:t306-eq-rhs-top-not (5)): no model, not no meaning; an `\or` of partial
  -- functions has models
  | .manyValuedRightSide => .unsupported
  -- The same kind as the forward check's specFull contradiction, which has a definite theory.
  | .functionBoundConflict => .unsupported
  -- set variables are matching logic's; KCore reads patterns of at most one element; at a rewrite
  -- axiom, kk:t411-rewrite-free-set-variable's open point (the split is `reader-open-split`)
  | .setVariable => .unsupported
  -- the successor ranges over elements no value names, the meaning settled
  -- (kk:t310-rhs-open-under-fn): as `openExtent`
  | .openRight => .unsupported
  -- a user symbol under a registry symbol's name is a symbol of its own
  -- (kk:t194-registry-symbol-name); the name declared twice rests on no entry
  | .registrySymbolName => .unsupported
  -- an attribute of no meaning at an equation, or no key, rests on no entry; one the reader cannot
  -- show dropping safe may be meaningful
  | .equationAttribute => .unsupported
  -- another constructor on the right has no model (kk:t228-ctor-distinct), not no meaning; the
  -- other cases have non-free models
  | .constructorEquation => .unsupported
  -- a law between an open generator's terms, meaningful (a quotient) and not read
  | .openGeneratorEquation => .unsupported
  -- `∃B. f(x̄) = B ∧ E` is underdetermined where several B satisfy E, and has no model where none
  -- does: never no meaning
  | .existentialAxiom => .unsupported
  -- whether `k(1, 2)` is a literal's value or apart differs between models: as `openExtent`; at an
  -- extended library sort, kk:t357-endianness-extended's open point
  | .ctorResultSort => .unsupported
  -- an equation of a hooked symbol beside its hook is meaningful (kk:t341-hook-eq-owise) or has no
  -- model (kk:t340-hook-eq-values): never no meaning
  | .hookEquation => .unsupported
  -- the reading's `_==K_` needs sentences the text does not state; the text is meaningful
  -- (kk:t352-keq-syntax-only-and)
  | .hookEqualityUnstated => .unsupported
  -- a sort predicate's, projection's or initializer's equation saying other than `Γ`: meaningful
  | .generatedEquation => .unsupported
  -- an attribute no text gives a meaning there: it changes no sentence; KCore refuses it
  | .attrOutsideE2 => .unsupported
  -- `\mu`, `\nu`, `\next`, `\iff` and the assoc forms are meaningful matching logic; a string
  -- pattern outside `\dv` (no sort) rests on no entry
  | .unkompiledForm => .unsupported
  -- a key no E2 row has: it changes no sentence; KCore cannot show dropping it is faithful
  | .symbolAttrUnkeyed => .unsupported
  -- a connective's operand not of its sort parameter fails validity condition 4
  -- (kore-syntax.md:330), so the text is no theory (kk:t412-ill-sorted-application)
  | .rhsOperandSort => .noMeaning
  -- `syntax B ::= K` states an injection of K into B, meaningful; KCore has no subsort below K
  | .sortAboveK => .unsupported
  -- the validity family (kk:t414-duplicate-declaration reason (5)): each reason is one entry's
  -- cases of one kind, `noMeaning` where the entry argues no meaning, `invalid` where the text
  -- would have a definite theory and is invalid KORE all the same
  | .ambiguousName => .noMeaning
  | .duplicateDeclaration => .invalid "t414-duplicate-declaration"
  | .unboundSortVariable => .noMeaning
  | .binderVariableSort => .invalid "t418-variable-binding"
  | .undefinedImport => .noMeaning
  | .importOrder => .invalid "t415-import-order"
  | .undeclaredInScope => .noMeaning
  | .undeclaredUse => .noMeaning
  | .sortArity => .noMeaning
  | .illFormedAlias => .noMeaning

/-- The ticket that is to lift each reason: a ticket named by meaning or a lane; a `noMeaning` or `openPoint` arm's is its `kk:` id. One arm per reason, no
wildcard. Each arm's comment is the lift. -/
def RefusalReason.ticket : RefusalReason → String
  -- read a moduleless text as the empty theory with no configuration
  | .noModule => "reader-forms"
  -- read another prelude's sentences as the text's own
  | .preludeDiffers => "reader-any-prelude"
  -- drop the unreadable place
  | .moduleSource => "reader-attrs"
  -- drop the unreadable place
  | .moduleLocation => "reader-attrs"
  -- configuration coverage (lane L9)
  | .configuration => "L9"
  -- a cell tree of mixed arguments
  | .cellShape => "reader-generated"
  -- read such a symbol as a function without clauses
  | .missingEquation => "reader-generated"
  -- read the counter getter's equation as written
  | .counterShape => "reader-generated"
  -- an initial configuration without one `$PGM` sort
  | .pgmSort => "reader-generated"
  -- read a library module's sentences one by one
  | .builtinIncomplete => "reader-generated"
  -- read the macro's expansion as equations
  | .macroSymbol => "reader-forms"
  -- read a stated constructor axiom beyond the induced ones
  | .inertMismatch => "reader-generated"
  -- hold the written cell-to-collection subsort (lane L15)
  | .cellCollectionInjection => "L15"
  -- read aliases as definitional abbreviations
  | .aliasDeclaration => "reader-forms"
  -- read other overload forms
  | .overloadAxiom => "reader-forms"
  -- read the axiom's form
  | .axiomShape => "reader-forms"
  -- read sort parameters
  | .parametricSort => "reader-sort-params"
  -- number every declared sort
  | .unknownSort => "reader-names"
  -- number a user sort apart from a registry sort of the same name
  | .registrySortName => "reader-names"
  -- read a user `isX(K) : Bool` declaration as its own function (a bug: Parse.lean:6525, t280)
  | .unknownSymbol => "reader-fix-user-is-predicate"
  -- expand prelude aliases
  | .aliasApplication => "reader-forms"
  -- number a user parametric symbol's instances
  | .parametricSymbol => "reader-sort-params"
  -- the ruling: an ill-sorted application makes the text no theory
  | .injShape => "kk:t412-ill-sorted-application"
  -- the ruling: an ill-sorted application makes the text no theory
  | .illSortedApplication => "kk:t412-ill-sorted-application"
  -- number a text's own `ite` instance
  | .iteShape => "reader-names"
  -- read matching logic connectives in terms
  | .patternConnective => "reader-ml"
  -- rename variables
  | .variableName => "reader-names"
  -- rename apart by sort
  | .variableSort => "reader-names"
  -- read non-canonical Ints; split Float strings out as open (kk:t90-float-literal-forms)
  | .literal => "reader-open-split"
  -- read the condition's form
  | .requiresShape => "reader-forms"
  -- read the rewrite axiom's form
  | .ruleShape => "reader-forms"
  -- read other exclusion forms
  | .exclusionShape => "reader-forms"
  -- read the `[owise]` premise as written, not as priority 200
  | .owisePriority => "reader-forms"
  -- match through a function's inverse
  | .functionInPattern => "reader-ml"
  -- drop ids and places
  | .sentenceInfo => "reader-attrs"
  -- drop the unreadable place
  | .location => "reader-attrs"
  -- read an uninterpreted hooked symbol
  | .hookAttribute => "reader-attrs"
  -- read the local parameter at the signature actually written
  | .localHookSignature => "reader-attrs"
  -- read collections without the element symbol
  | .collectionShape => "reader-collections"
  -- a reader gap, case by case
  | .unaccounted => "reader-forms"
  -- read other overload forms
  | .overloadForm => "reader-forms"
  -- condition constructor distinctness on the overload family's argument meets
  | .overloadMeetMissing => "overload-uncovered-arguments"
  -- read further selector-domain axioms
  | .projectionDomainShape => "reader-generated"
  -- values of a generator with laws (a quotient)
  | .openGenerator => "reader-quotients"
  -- read laws of other symbols
  | .lawAxiom => "reader-quotients"
  -- read further sort attributes
  | .sortAttribute => "reader-attrs"
  -- give further hooked domains
  | .userHookedSort => "reader-collections"
  -- read rule attributes that change where a rule applies
  | .ruleAttribute => "reader-attrs"
  -- answer the open points with one reading per text
  | .priorityConflict => "exec-open-answers"
  -- an answer for a meaning no ground search enumerates
  | .openExtent => "exec-symbolic"
  -- an answer for a meaning no ground search enumerates
  | .openRequires => "exec-symbolic"
  -- an answer for a meaning no ground search enumerates
  | .existentialEquation => "exec-symbolic"
  -- an answer for a meaning no ground search enumerates (preimages)
  | .openGeneratorPattern => "exec-symbolic"
  -- an answer for a meaning no ground search enumerates
  | .rangeMapPattern => "exec-symbolic"
  -- a unit field in `ParamSig`
  | .openLaw => "reader-quotients"
  -- `Γ` states every carrier nonempty
  | .unheldVariable => "reader-ml"
  -- read many-valued right sides under kk:t244-eq-many-valued-no-functional's bound
  | .manyValuedRightSide => "reader-ml"
  -- The forward check reports this proof under specFull.
  | .functionBoundConflict => "specFull"
  -- read set variables; split the rewrite-axiom case out as open (kk:t411-rewrite-free-set-variable)
  | .setVariable => "reader-open-split"
  -- an answer for a meaning no ground search enumerates
  | .openRight => "exec-symbolic"
  -- number a user symbol apart from a registry name
  | .registrySymbolName => "reader-names"
  -- read further equation attributes
  | .equationAttribute => "reader-attrs"
  -- read constructor equations as quotients
  | .constructorEquation => "reader-quotients"
  -- values of a generator with laws (a quotient)
  | .openGeneratorEquation => "reader-quotients"
  -- read a function the text constrains without defining
  | .existentialAxiom => "reader-ml"
  -- an answer for a meaning no ground search enumerates
  | .ctorResultSort => "exec-symbolic"
  -- read equations of hooked symbols beside their hook
  | .hookEquation => "reader-forms"
  -- state `t ∧ u` as the terms' equality, not through `_==K_`
  | .hookEqualityUnstated => "reader-ml"
  -- read further generated equations (hybrid; other configuration variables)
  | .generatedEquation => "reader-generated"
  -- drop attributes outside E2, shown faithful
  | .attrOutsideE2 => "reader-attrs"
  -- read fixpoints, `\next`, `\iff`
  | .unkompiledForm => "reader-ml"
  -- drop unkeyed attributes, shown faithful
  | .symbolAttrUnkeyed => "reader-attrs"
  -- the ruling: an ill-sorted connective operand makes the text no theory
  | .rhsOperandSort => "kk:t412-ill-sorted-application"
  -- a subsort pair with K below
  | .sortAboveK => "reader-sort-params"
  | .ambiguousName => "kk:t414-duplicate-declaration"
  | .duplicateDeclaration => "kk:t414-duplicate-declaration"
  | .unboundSortVariable => "kk:t418-variable-binding"
  | .binderVariableSort => "kk:t418-variable-binding"
  | .undefinedImport => "kk:t415-import-order"
  | .importOrder => "kk:t415-import-order"
  | .undeclaredInScope => "kk:t416-undeclared-in-scope"
  | .undeclaredUse => "kk:t417-undeclared-use"
  | .sortArity => "kk:t412-ill-sorted-application"
  | .illFormedAlias => "kk:t419-alias-sentence"

/-- The catalogue ruling that backs a `noMeaning` or `openPoint` reason (NORTH-STAR: such a
refusal cites a ruling), as its `kk:` id, its ticket. `none` for an `unsupported` reason, which
claims nothing about the text. -/
def RefusalReason.ruling (r : RefusalReason) : Option String :=
  match r.kind with
  | .unsupported => none
  | .noMeaning | .openPoint _ | .invalid _ => some r.ticket

/-- Every reason, once each (`RefusalReason.mem_all`), for the checks over all of them. -/
def RefusalReason.all : List RefusalReason :=
  [.noModule, .preludeDiffers, .moduleSource, .moduleLocation, .configuration, .cellShape,
   .missingEquation, .counterShape, .pgmSort, .builtinIncomplete, .macroSymbol, .inertMismatch,
   .cellCollectionInjection, .aliasDeclaration, .overloadAxiom, .axiomShape, .parametricSort,
   .unknownSort, .registrySortName, .unknownSymbol, .aliasApplication, .parametricSymbol,
   .injShape, .illSortedApplication, .iteShape, .patternConnective, .variableName, .variableSort, .literal,
   .requiresShape, .ruleShape, .exclusionShape, .owisePriority, .functionInPattern,
   .sentenceInfo, .location, .hookAttribute, .collectionShape, .unaccounted, .overloadForm, .overloadMeetMissing,
   .projectionDomainShape, .openGenerator, .lawAxiom, .sortAttribute, .userHookedSort,
   .ruleAttribute, .priorityConflict, .openExtent, .openRequires, .existentialEquation, .openGeneratorPattern,
   .rangeMapPattern, .openLaw, .unheldVariable, .manyValuedRightSide, .functionBoundConflict, .setVariable, .openRight,
   .registrySymbolName, .equationAttribute, .constructorEquation, .openGeneratorEquation,
   .existentialAxiom, .ctorResultSort, .hookEquation, .hookEqualityUnstated, .generatedEquation,
   .attrOutsideE2, .unkompiledForm, .symbolAttrUnkeyed, .rhsOperandSort, .sortAboveK,
   .ambiguousName, .duplicateDeclaration, .unboundSortVariable, .binderVariableSort, .undefinedImport,
   .importOrder, .undeclaredInScope, .undeclaredUse, .sortArity, .illFormedAlias, .localHookSignature]

theorem RefusalReason.mem_all (r : RefusalReason) : r ∈ RefusalReason.all := by
  cases r <;> decide

/-- A `noMeaning` arm's ticket is a `kk:` id, an `openPoint e` arm's is `kk:e`, and an
`unsupported` arm's is none: the ticket cites the ruling exactly where the kind claims one. -/
def RefusalReason.ticketCites (r : RefusalReason) : Bool :=
  match r.kind with
  | .unsupported => !r.ticket.startsWith "kk:"
  | .noMeaning => r.ticket.startsWith "kk:"
  | .openPoint e => r.ticket == "kk:" ++ e
  | .invalid e => r.ticket == "kk:" ++ e

/-- A text refused as no valid KORE definition (`validityRefusal`) is refused with the kind and the
ruling of its first violation's entry: `noMeaning` where the entry argues that the text has no
meaning, `invalid` with the entry's id where it would have a definite theory; the ticket is the
entry's `kk:` id. -/
theorem validityRefusal_kind (k : Kore.Definition) (v : Kore.Violation) :
    (validityRefusal k v).reason.kind =
      (if v.cond.noMeaning then .noMeaning else .invalid v.cond.entry.id) ∧
    (validityRefusal k v).reason.ticket = "kk:" ++ v.cond.entry.id := by
  rcases v with ⟨_, _, c⟩
  cases c with
  | pattern f =>
    cases f <;>
      simp only [validityRefusal, Kore.Condition.noMeaning, Kore.PatternFault.noMeaning,
        Kore.Condition.entry, Kore.PatternFault.entry, Kore.Entry.id, ite_true, ite_false,
        Bool.false_eq_true] <;>
      (try split) <;> exact ⟨rfl, rfl⟩
  | alias f => cases f <;> exact ⟨rfl, rfl⟩
  | redeclared n e same => cases same <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

end KCore.Parse
