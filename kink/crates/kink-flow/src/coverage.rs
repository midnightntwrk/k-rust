//! `coverage`: what the corpus covers of the obligations the specification states, family by
//! family, each obligation covered or open, and each open one stated as a target an agent can
//! act on (README, "kink-flow coverage").
//!
//! An obligation is an item derived from the definition alone, before any program runs, so each
//! family's universe is a function of the definition and the document states its size. An
//! obligation is covered when the cached baseline run of some comparable program shows the
//! family's predicate ([`crate::results`], the result cache): a program that cannot be compared
//! can kill nothing, so it tests nothing, and an item only such programs touch lists them as
//! `touched_only_by`, its target then being to make one comparable. Coverage of a family is set
//! arithmetic over the records, so adding a program runs that program alone.
//!
//! # Families
//!
//! Every family shares one scope ([`scope`]): a simplification, `symbolic` or ceil equation, a
//! rule k-rust's coverage cannot name, a claim helper, and an equation of a function only the
//! manifest's invariants reach ([`INVARIANT`]) are no obligation of any family, each read from
//! the definition, the front end's marks and the manifest's `[[coverage.invariant]]` tables
//! before any program runs.
//!
//! - `rules`: every authored rewrite rule and function equation (`owise`, `anywhere` and the
//!   authored equations of an overloaded function included), and every heating rule the compile
//!   generates from a `strict` or `seqstrict` production (one per argument position the
//!   attribute names, and per context alias it uses) or a `context` sentence, attributed to that
//!   sentence and position ([`heating_item`]). An item's status is named for the
//!   predicate it tests ([`FIRED`], [`MATCHED`], [`UNMATCHED`]), read from the records as the
//!   result cache keeps them, or from the front end's reading where it reads a sentence's match
//!   at its own level (`krs.status`); a rule is covered when it is `fired`. A heating rule fires
//!   where a run put a term that is not a result at its position, the one situation the
//!   attribute governs; its cooling rule follows wherever that term's evaluation reaches a
//!   result, and is shown with the item, not counted. The family's counts give the heating items
//!   apart (`counts.heating`). Simplification,
//!   `symbolic` and ceil equations are [`OUT_OF_SCOPE`]: they state facts of the definition's
//!   functions that the definition means the same without, so no program's run of one tests
//!   anything a step computes. A claim helper ([`CLAIM_HELPER`]) serves the claims, which a
//!   proof checks, an invariant-only equation ([`INVARIANT`]) is read off a run's states by an
//!   waived item's checks and applied by no step, and a rule k-rust's coverage cannot name
//!   ([`NO_COVERAGE_SIGNAL`]) cannot be shown matched; none is an obligation. These four
//!   exclusions are the scope every family shares ([`scope`]), read from the definition, the
//!   front end's marks and the manifest's invariants alone, so a claim helper or an
//!   invariant-only function a typed input applied is still no obligation. The measure is fired / (fired +
//!   matched + unmatched).
//! - `requirements`: for each guarded rule of the rules universe whose condition has an
//!   authored conjunct, each distinct (node, truth) pair of the condition's root and of each
//!   authored operand node with outcomes of its own (an atom, or an exclusive connective;
//!   [`crate::guards::own_outcomes`]): the root `held` and `refuted`, a node `true` and `false`.
//!   A node's truth is covered when some comparable program reached the node with that truth, a
//!   node being reached, in written order, only where the operands before it decide nothing yet
//!   (a conjunction's earlier operands `true`, a disjunction's `false`); so the reached truths
//!   per node encode the short-circuit outcome classes of every connective, and one unit serves
//!   them all. A function equation's condition is reached at every application its left-hand
//!   side matches whose deciding priority group is its own, whether or not the run tried it
//!   there (k-rust's untried entries), so its requirements do not depend on the order in which
//!   the backend tries the equations of a group; an untried entry the evaluation left open is
//!   undecided (cause `untried`), never covered. Where the root's truth is reached exactly where
//!   a node is reached with a truth (a root that is itself an atom, a conjunction's `held` and
//!   its last conjunct `true`, a condition's only conjunct), the two are one obligation, listed
//!   once as the root's, with the node (`node`, `node_truth`) and the programs of both.
//!   Undefined and undecided outcomes, the tests a front end inserted and a pattern's templates
//!   are shown apart and never counted.
//!   Where a front end grouped a guard by its own constructs (`guard.krs`), its authored operands
//!   and its reading of the author's condition are read; a condition with no authored conjunct
//!   states no requirement. The nodes are read from the definition's skeleton of the condition
//!   ([`crate::guards::row_guard`]), so the universe does not depend on which programs entered
//!   it; a condition whose skeleton cannot be read shows no node and says why
//!   (`guard.operands_reason`), its requirements being its root's alone.
//! - `syntax` (depth 1): each production of an authored sort, reached or unreached. The
//!   authored sorts are a front end's where it gives them (`FlowManifest::syntax`), else every
//!   sort the specification's own sentences declare and no library sentence does; a production
//!   is an obligation when it builds a term with a constructor of the compiled definition (no
//!   function, token, bracket, subsort, macro or cell does), so the universe is a function of the
//!   definition and the front end's selection. A production is reached when a fired instance of
//!   an authored rule of the rules universe, in some comparable program's run, touched it (a
//!   heating step touches its own production by construction, which its rules item already
//!   states, so it does not count here): the
//!   production is at a non-variable position of the sentence's left-hand side (inspected), it
//!   is the head, through injections, of a value the instance bound to a left-hand-side variable
//!   that the sentence reads elsewhere (an operand), or it is at a non-variable position of the
//!   right-hand side (built). A production elsewhere in a state was carried, not touched, and so
//!   was the value of a variable the sentence binds and never reads (`_` in a cell it
//!   overwrites): the step is the same whatever it holds. The initial state holds the whole
//!   program, so "anywhere in a reached state" would read every production of a branch no run
//!   took as reached, and "at the head of `<k>`" would miss the values a step passes to a
//!   function or keeps in a cell. Only the head of a bound value counts, so a continuation,
//!   whose head is the sequence's, never counts the rest of a program. Inspected and built are
//!   static per axiom alternative (kink-native `syntax_facts`), joined with the run's fired
//!   sentences, and, for an axiom with several alternatives (a disjunctive left-hand side, a
//!   function equation's readings, a rewrite rule's disjunctive right-hand side), with the
//!   alternatives its fired instances took; the operand heads and those alternatives are
//!   recorded by the backend at the fired instance (the result record's `bindings`). The measure is reached / obligations, productions and field values counted
//!   together and each apart. kink-flow's K front end has no notion of a `k::bits!` template, so
//!   it selects no template binder and builds no field-value item: a front end that has
//!   templates selects their binders (`SyntaxSelection::binders`), whose values the records keep
//!   and the family lists (`binders`), and adds an item of kind [`FIELD_VALUE`] per field value
//!   of its universe, with its status, its target's text, and the binder it reads with the
//!   binder's values at which the field has the value (`binder = {axiom, variable, encodings}`,
//!   the encodings hexadecimal points and runs `0xA-0xB`), before [`derive`].
//! - `rule_windows` (depth `d` above 1, `[coverage] depth` or `--depth`; `null` at depth 1): each
//!   window of length `2..=d` of the may-follow graph of the rules family's authored rewrite
//!   rules, covered or open. A window is a sequence of rewrite rules some path takes as
//!   consecutive committed steps; its windows of length 1 are the rules family's fired rules, so
//!   the family starts at 2. Equations take no step, so none is in a window. Rule `B` may follow
//!   rule `A` when `A`'s right-hand side unifies with `B`'s left-hand side, every function
//!   application, builtin-domain value and collection read as a fresh variable, conditions
//!   ignored (kink-native `coverage::may_follow`): the successor of a step of `A` keeps every
//!   free constructor of `A`'s right-hand side, so a rule that can take the next step has a
//!   left-hand side that unifies with it, and the universe over-approximates what can be taken.
//!   A window that no run can take is waived (`[[waiver]] check = "obligation"`); a window
//!   containing a part that is waived while open (a rule, or a shorter window) is `waived` by it
//!   (`waived_by`),
//!   since a path that takes the window takes the part. The universe is a function of the
//!   definition and the family's scope (a window is in it when its first rule is,
//!   `[coverage.rule_windows] scope`); it is counted before any program runs, by length
//!   (`obligations_by_length`), and never enumerated, so no depth is refused for its size. The
//!   family lists the covered windows, the frontier and the windows a waiver or a cite names,
//!   bounded by the corpus and the manifest, not by the universe; `max_obligations` bounds that
//!   listing ([`truncate`]: the frontier windows past it are counted, still open targets, with a
//!   `warning`). The waived windows are counted over the whole universe as well (a part's
//!   automaton walked over the graph, [`exact_waived`]), so no count depends on the listing.
//!   A window is covered when a comparable program's record holds it (the record's
//!   `coverage.windows`, which k-rust collects exactly, a state-set run's merged arrivals
//!   included). The measure is covered / obligations over every length (`counts.by_length` per
//!   length). A record collected at depth `D` lists every window up to `D`, so it answers every
//!   depth up to `D`; a command of a greater depth runs the program again and replaces the
//!   record (`crate::results::record_answers`). A window of authored rules that a comparable
//!   record holds and the graph lacks would be a failure of the over-approximation; it is listed
//!   as `outside_universe` and not counted.
//! - `equation_windows` (depth 2, `null` at depth 1; [`equations`]): each edge `(A, B)` of the
//!   may-call graph of the rules family's function equations in scope, from a root its scope
//!   selects, covered when a comparable record holds k-rust's equation edge `(A, B)`: an
//!   application of `B` while the run evaluated the `requires` or the right-hand side of an
//!   instance of `A`. `A` may call `B` when a symbol `A`'s right-hand side, `requires` or
//!   `ensures` writes is the symbol `B` is indexed at. k-rust's edges can be missed (a memo's
//!   serve, a ground term marked evaluated) and are never invented, so a covered window was
//!   applied there and an open one may have been unreported. The chain stops at two equations:
//!   each pair is reported once per run without the applications it joins, so two pairs do not
//!   show one nested chain. Listed, bounded, waived and targeted as the rule windows are; an
//!   observed edge the graph lacks is `outside_universe`, not counted.
//! - `syntax_paths` (depth `d` above 1; `null` at depth 1): each path of length `2..=d` of the
//!   grammar graph of the syntax family's productions, reached or unreached. A path `(P1, i1,
//!   P2, ..., Pn)` is a sequence of productions along consecutive argument positions, `P(j+1)`
//!   at argument `ij` (0-based) of `Pj`. It is reached when a fired instance of a sentence of the
//!   rules universe (so in the shared scope: a claim helper's instance reaches none), in some
//!   comparable program's run, touched it: it starts at a position the
//!   syntax family counts as touched (a non-variable position of the left-hand or right-hand
//!   side, or the root of a value bound to a variable the sentence reads) and descends through
//!   argument positions of the left-hand side or the right-hand side under the instance's
//!   substitution (k-rust's `bindings.paths`, which the record's `coverage.bindings.paths`
//!   keeps). So the paths of length 1 are the syntax family's reached productions, and a path
//!   lies within `d - 1` positions below a touched one: a value is walked no further than the
//!   paths it can start or continue need, and nothing below its root starts a path, since the
//!   step touched the root only. A function application, a cell, a `K` sequence, a collection
//!   or a builtin value breaks a path: its elements are items of their own at depth 1, where the
//!   sentence writes them. Every length is read the same way at every depth, so a record
//!   collected at `D` answers every depth up to `D`, as for the rule windows. `Q` may stand at
//!   argument `i` of `P` when `Q`'s sort is at or below the sort of `P`'s argument `i` (kink-native
//!   `coverage::grammar_graph`): a well-sorted term holds `Q` there directly or below a subsort
//!   injection, so every path a run records is a walk of the graph, which over-approximates what
//!   a run can touch; a path a comparable record holds and the graph lacks would be a failure of
//!   that argument, listed as `outside_universe` and not counted. The universe is a function of
//!   the definition, the front end's selection and the family's scope (a path is in it when its
//!   outermost production is, `[coverage.syntax_paths] scope`); it is counted before any program
//!   runs and listed as the rule windows' is, the reached paths, the frontier and the named
//!   paths, under `max_obligations`. A path is on the
//!   frontier when it is unreached and its prefix of length `n - 1` is reached (a production of
//!   the syntax family for `n = 2`); only those have targets. A path whose first production, or
//!   one of whose prefixes, is waived while open is waived by it (`waived_by`): an instance
//!   records only paths that start at a position it touched, and with a path each of its
//!   prefixes. A later production of a path is no such part, since it lies below a touched
//!   position without being touched. A front end with templates adds, at depth 2 and above, the
//!   joint values of each template's fields as items of kind [`FIELD_VALUES`] (the paths of
//!   length 2 through the template: its fields are its arguments), each with its frontier, its
//!   target's text and the field values it joins (`krs.parts`), a waived one of which waives it.
//!   The measure is reached / obligations over every length (`counts.by_length`), the paths and
//!   the joint field values also apart (`counts.paths`, `counts.field_values`).
//! - `flips` (tier 2, condition flips; [`crate::flips`]): each flip a front end derives from the
//!   definition's source ([`crate::cli::FrontEnd::derived`]) is an obligation if it changes a
//!   sentence in scope. Flips whose edits are all outside the scope are listed under
//!   `not_generated`. Tier 1 uses these obligations for its count and waiver checks.
//!   Tier 2 reports each judged obligation as `distinguished`
//!   where the kill search kills its mutant (with its `killer`), `undistinguished` where it runs
//!   on every comparable program without a kill, `unreached` where no comparable program reached
//!   an occurrence of the flipped atom (deduced from the guard rows and the front end's match,
//!   with no mutant run), `unknown` without a verdict (with each executed program's cause),
//!   `refused` by a judge, and `equivalent`
//!   where kink proves no program distinguishes it. The measure is distinguished over the
//!   obligations less the refused and equivalent ones, which no program can meet. The family runs
//!   under tier 2 (the default) where the front end derives the flips; otherwise, and under
//!   `--tier 1`, it has `run: false`, the reason, and under `--tier 1` its number of obligations,
//!   with no status.
//!
//! The measure is per family. No weighted total is given, since nothing weighs a rule against an
//! operand's truth; `summary.open`, the count of open targets, is the one scalar, and zero
//! means done (an open rule window off the frontier has no target of its own: it extends an open
//! rule or window, whose target comes first, and so does an open syntax path off the frontier).
//! Every item has a stable `id`: `rule:<name>`, `requirement:<name>:<detail>`,
//! `syntax:<production>`, `window:<rule>,<rule>,...` (each rule by its name),
//! `equation-window:<equation>,<equation>` (each equation by its rule name) and
//! `path:<production>/<position>/<production>...` (each production by the name its syntax id
//! gives it, a front end's joint field values by the front end's name), the rule's name being its
//! KRS item where the front end named it, else
//! its label, else its `file:line` (with `:<label>` added where two rules share a name), a
//! heating rule's its production's (`<production>:heat:<position>`) or its context's
//! (`<context>:heat`, [`rule_name`]), the
//! detail `held`, `refuted`, or the node's text (with `@<path>` added where two nodes of one
//! condition share a text) and its truth, and the production its front end's name, else its K
//! label (with `@<sort>` added where two share one).
//!
//! # Targets
//!
//! One per open obligation, in tier, family, then sentence order: `{family, item, text, file,
//! line, programs, pattern, fuzz}`, a syntax target also with the `rules` that inspect or build
//! its production. An `unmatched` rule asks for a case whose run reaches a state
//! the rule matches; a `matched` one for a case that enters it with its condition holding,
//! naming the requirement that is open; a requirement for a case that enters the rule with the
//! valuation that reaches the node with the missing truth, read from the condition's structure,
//! each step an author's node and its truth (a negation restated as its operand with the other
//! truth, so an `else` reads as the condition before it `false`);
//! an unreached production for a case in which a step takes it as an operand, or inspects or
//! builds it, naming the rules that inspect or build it, each a concrete thing to make fire.
//! An open heating rule asks for a case whose run brings the production to the front of the
//! computation with a term that is not a result at its position (for a context, reaches a
//! state the context matches with such a term in its hole).
//! `programs` are the comparable programs that entered the rule, the templates of a fuzz job;
//! `fuzz` spells the fuzz job that looks for a program: for a rewrite rule `--matched` or
//! `--fired` with the rule, for a requirement, a production, a field value whose item names its
//! binder, a heating rule and a function equation `--cover` with the obligation's id
//! (`crate::fuzz_goal`), and `null` where none applies (a unique-cause requirement, which a pair
//! of entries covers, and a field value without a binder). A flip's target follows in tier 2: an
//! `undistinguished` flip asks for a case whose result changes when the atom is negated (a bit
//! toggled) in its sentences, naming the values of the atom the corpus reached, the programs that
//! reached it, and `fuzz --kill`; an `unreached` one asks for a case that reaches it and names
//! the open tier-1 obligations that explain it (`waits_on`); an `unknown` one asks for a
//! comparable run of its mutant, with kink's reason, else its status, and each executed
//! program's cause. `pattern` is, for an `unmatched` rewrite rule, its
//! left-hand side as a `PATTERNS.toml` pattern ([`rule_pattern`]), which `query` and
//! `fuzz --pattern` take; `null` for every other target, and where the rule's text cannot be
//! read or a front end matched the sentence through templates.
//!
//! A rule window's target is listed only on the frontier: an open window whose window of its
//! first rules is covered (for a window of two rules, whose first rule fired), so that a target
//! extends what the corpus already does; the measure counts every window. It asks for a case whose
//! run takes a step of the window's last rule right after its other rules, names the programs that
//! took those (the templates), and carries as `pattern` the unifier of the right-hand side of its
//! last rule but one with the left-hand side of its last rule, printed as K: the configurations a
//! step of the one leaves that the other can match. Its `fuzz` is `null`: no fuzz job's facts
//! name a window.
//!
//! A syntax path's target is likewise listed only on the frontier: it asks for a case in which a
//! fired step touches the path's first production holding the next at its argument, and so on,
//! names the programs that reached its prefix (the templates), and is placed at its first
//! production's declaration. A front end's joint field values state their target's text. Its
//! `pattern` and its `fuzz` are `null`: no fuzz job's facts name a path.
//!
//! # Waived obligations
//!
//! A `[[waiver]]` of `check = "obligation"` names an obligation by id (`item`), with what it
//! rests on (`cites`) and a reason that stands in for the program no one can write (`reason`;
//! `FlowManifest::coverage`). A waived open obligation has status [`WAIVED`]: it stays in its
//! family's obligations, so the measure (covered / obligations) does not move, since a waiver is
//! no program and the measure states what the programs cover; it is neither covered nor open, so
//! it has no target, and `summary.open` counts only what is left to cover or waive. The item
//! carries the waiver as `waiver` (`{cites, reason, ticket}`, as a waived expectation or view carries
//! its own), and keeps the status it had as `unwaived_status`. The verdicts rendering lists the waived ids, so adding or removing a
//! waiver moves the coverage lock. A waiver no family lists is refused before any mutant runs
//! (reason `waiver-stale`, [`stale_waivers`]). A waiver whose item a program covers, or that is
//! no obligation, has lapsed, a finding (`waiver_lapsed`, listed in `summary.lapsed_waivers`;
//! [`waive`]): kept, it would turn the item's next regression into `waived` instead of `open`,
//! hiding the gap the family exists to show.
//!
//! Under `[citations] form = "kk"`, each cite of an obligation waiver is the id of an obligation
//! of the definition: an item of a family of the derived document that is an obligation, or a
//! flip of the front end's derived list ([`citation_failures`]). A waiver one of whose cites is
//! none fails its citation: the item carries `waiver_failed` (`{check: "citation", detail}`, the
//! detail naming each such cite) and the summary lists it in `failed_waivers`, as a refuted
//! invariant below; a failed connection or evidence is named first. Without the form a cite is
//! any nonblank text and is not checked.
//!
//! A waiver's reason can rest on an invariant (`[[coverage.invariant]]`, named by the waiver's
//! `invariant`): a Bool function of cells claimed of every state the baseline definition reaches.
//! Every waived item states what its reason rests on (`waiver_check`) and its standing:
//! [`STANDING_TEXT`] without an invariant, else the outcome of the invariant's checks. A rewrite
//! rule's left-hand side is a whole configuration, so an invariant reads its cells there and
//! supports a `rule:` item of a rewrite rule or a held, refuted or node requirement of one; on any
//! other item it is refused before any mutant runs ([`unsupported_kind`]), and so is an invariant
//! no waiver names ([`invariant_refusal`]). The front end then resolves each invariant's function
//! and cells to the definition's KORE symbol and cell paths ([`InvariantResolver`]), refusing one
//! it cannot resolve (`invariant-unresolved`, with the front end's message), one whose function's
//! result is not Bool (`invariant-not-bool`), and every invariant where it resolves none
//! (`invariant-unsupported-front-end`). Each waived item under an invariant is checked by its
//! connection (`invariants`, "The connection"): whether the invariant excludes, at the left-hand
//! side of each axiom of the item's rule, the valuation of each fact of a run's records that
//! would cover the item. A connection that holds shows only that the invariant excludes the item,
//! not that it holds of any state (an invariant false everywhere excludes everything), so the
//! item is also checked by its evidence on the corpus's runs (`evidence`): the invariant read at
//! the initial state, before every step of a rule that can step where the item's rule matches,
//! and at every end of each comparable program's run. Where both hold, the standing is
//! [`STANDING_CHECKED_ON_RUNS`]; where the connection holds and no run reached such a step, the
//! evidence is vacuous and the standing [`STANDING_CONNECTED`]; otherwise (a connection
//! undecided, an evidence incomplete) [`STANDING_UNCHECKED`] with the cause, and the command
//! exits 3, since nothing confirmed the claim it is done by. Both checks evaluate the invariant
//! with the backend's choice of matching, so both presuppose that it is a function
//! (`invariants`, "The function"): where the baseline's critical-pair check has a finding no
//! `[spec] assume_joined` name assumes at an equation the invariant reaches, or is incomplete,
//! every item naming it is [`STANDING_UNCHECKED`] with that reason, and no check refutes it; an
//! assumed finding keeps the standing, which `waiver_check.function` and the coverage lock's
//! `waived` entry record as its premise. A connection that fails refutes the
//! waiver: a state the rule matches satisfies the invariant and has the item's valuation; so
//! does an evidence that fails, a state of a run where the invariant is false, which is then no
//! invariant. Either way the waiver stands in for nothing: the item goes back to its status,
//! with its target, carries `waiver_failed` (`{check, detail}`, the check [`CHECK_CONNECTION`]
//! or [`CHECK_EVIDENCE`]), and the summary lists it in `failed_waivers`; the command exits 1.
//! The verdicts rendering gives each waived item's standing, so a standing that moves moves the
//! coverage lock.
//!
//! # Unique-cause MC/DC
//!
//! `[coverage] mcdc` selects guarded rules by name (`true` selects every one), and each selected
//! rule whose condition states requirements gains a deeper level of them (`level` `mcdc`, id
//! `requirement:<name>:<operand>:mcdc`): one per authored atom of its condition. The obligation
//! of an atom `a` is a unique-cause pair: two valuation combinations the comparable programs'
//! runs recorded ([`crate::guards`], `guard.combinations`), one where the condition held and one
//! where it was refuted, in which `a` has the two truths and every other atom of the condition,
//! the tests a front end inserted and the conjuncts the compile added included, has one decided
//! truth. Such a pair shows `a` deciding the condition by itself: the condition with `a`
//! replaced by either constant differs from the condition on one of the pair's entries, so a
//! corpus that has the pair tells the condition from both conditions in which `a` decides
//! nothing. A pair in
//! which another atom also changes does not: in `A andThenBool B`, (true, true) held and (false,
//! false) refuted do not tell the condition from `B`. That is why every other atom is fixed, and
//! not only masked as the short-circuit reading would let it be: the outcome classes of the
//! default level already state what masking pairs would, and the deeper level states what they
//! cannot. A combination's atoms carry the strict reading's truths, also of an atom the
//! short-circuit reading did not reach, so the pair is read from the records with no run; an
//! `undecided` atom has no known truth, so it fixes nothing.
//!
//! An atom with a pair is `covered` by the programs of the pair (`pair`: each side's valuation,
//! outcome and programs, the first pair in the rows' order). Those programs discharge it
//! together, not each alone, and other rows may give other pairs: `prune` reads every pair of
//! the rows ([`crate::prune`], "Pair obligations"). One without is `open`, or [`UNDECIDED`]
//! where a comparable program's record of the condition left a combination out
//! (`truncated_by`): a record keeps the least combinations up to a bound, so the pair may be
//! among those it left out. An undecided
//! requirement is neither covered nor open (`counts.undecided`); it keeps its target, so
//! `summary.open`, what is left to settle, counts it. Its target and an open one's name the
//! valuation needed (`needed`): a recorded combination with the atom's truth negated, where the
//! condition, evaluated on the definition's skeleton of it, then takes the other outcome,
//! against the combination it pairs with. Where the atom is a function of the other atoms
//! (`X >Int 0` beside `X >Int 10`), no valuation can pair, and the obligation is waived
//! (`[[waiver]] check = "obligation"`). The requirements family gains `mcdc` (`rules`, the rule ids
//! selected, and the level's `obligations` and `covered`) and its counts `undecided`; a selected
//! rule's guard keeps its combinations and every other guard drops them, so without a selection
//! the document is what it was. A name that selects no rule whose condition states requirements
//! is refused before any mutant runs ([`stale_mcdc_derived`]).
//!
//! The derived part of the document (every family but the rules' items, the targets and the
//! summary) is a function of the rules' items as the front end annotated them ([`derive`]), so a
//! front end that names rules and groups guards at its own level has its names in every id,
//! target and count.

use crate::{
    cli::{CommandSpelling, FrontEnd, Verb, shell_word},
    digest::ExecutionDigest,
    evidence::EndReader,
    flips::{Derived, DerivedList, FLIPS_TIER_ONE, Judged},
    lock::{Lock, LockKind, Settle},
    manifest::{CitationForm, DeepKind, FlowManifest},
    progress::{Line, say},
    results::{
        BaselineRunner, ProgramRow, RESULT_SCHEMA_VERSION, ResultClass, StoredRuns,
        cache_directory, data_marked, result_cache_value, runner_refusal, sentence_value,
        update_results_with,
    },
};
use k_rust::{
    definition::{AttributeKey, Sentence},
    kast::Term,
};
use kink_corpus::admission::{AdmissionRecord, AdmissionRefusal};
use kink_native::execution::SolverProfile;
use kink_patch::{SentenceRef, Sha256Digest};
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    num::NonZeroU64,
    path::{Path, PathBuf},
};

mod equations;
mod evidence;
mod invariants;
mod paths;
pub(crate) mod scope;
pub use evidence::{EVIDENCE_FAILS, EVIDENCE_HOLDS, EVIDENCE_INCOMPLETE, EVIDENCE_VACUOUS};
pub use invariants::{
    CONNECTION_FAILS, CONNECTION_HOLDS, CONNECTION_UNDECIDED, FUNCTION_ASSUMED, FUNCTION_NOT_SHOWN,
    FUNCTION_SHOWN, InvariantRefusal, InvariantResolver, KInvariants, ResolvedInvariant,
};
pub use paths::{FIELD_VALUES, PATH};
mod windows;

/// The `schema` of the coverage document.
pub const COVERAGE_SCHEMA: &str = "kink-flow-coverage";

/// The status of a rule some comparable program fired.
pub const FIRED: &str = "fired";
/// The status of a rule some comparable program matched and none fired.
pub const MATCHED: &str = "matched";
/// The status of a rule no comparable program matched.
pub const UNMATCHED: &str = "unmatched";
/// The status of a simplification, `symbolic` or ceil equation: no obligation.
pub const OUT_OF_SCOPE: &str = "out-of-scope";
/// The status of a claim helper, an equation of a function only claims apply, whatever the
/// programs did: no obligation of any family ([`scope`]).
pub const CLAIM_HELPER: &str = "claim-helper";
/// The status of an equation of a function only the manifest's `[[coverage.invariant]]`
/// functions reach, whatever the programs did: no obligation of any family ([`scope`]).
pub const INVARIANT: &str = "invariant";
/// The status of an equation of a function only the definition's declared ends reach, whatever
/// the programs did: no obligation of any family ([`scope`]; `crate::evidence`, "Declared ends").
pub const DECLARED_END: &str = "declared-end";
/// The status of a rule, context, or strict/seqstrict heating item whose owning package or module
/// is delegated via `[coverage] delegate_packages` or `[coverage] delegate_modules`: no obligation
/// of this corpus ([`scope`]).
pub const DELEGATED_DEPENDENCY: &str = "delegated-dependency";
/// The status of a rule none of whose compiled ids k-rust's run coverage can name: no
/// obligation.
pub const NO_COVERAGE_SIGNAL: &str = "no-coverage-signal";
/// The status of an obligation of any family that no program covers and a `[[waiver]]` of
/// `check = "obligation"` waives: counted in its family's obligations, neither covered nor open,
/// and no target.
pub const WAIVED: &str = "waived";
/// The status of a unique-cause requirement no recorded pair covers while some program's record
/// of the condition left a valuation combination out: the record cannot say whether it is
/// covered. Not covered, not open; it keeps its target.
pub const UNDECIDED: &str = "undecided";
/// The standing of a waived item whose reason is its text alone: no invariant is named, so
/// nothing is checked (`waiver_check.standing`; module documentation, "Waived obligations").
pub const STANDING_TEXT: &str = "text";
/// The standing of a waived item whose connection holds and whose evidence is vacuous.
pub const STANDING_CONNECTED: &str = "connected";
/// The standing of a waived item whose connection holds and whose evidence holds.
pub const STANDING_CHECKED_ON_RUNS: &str = "checked-on-runs";
/// The standing of a waived item whose invariant also has a valid proof.
pub const STANDING_PROVED: &str = "proved";
/// The standing of a waived item that names an invariant whose checks did not decide: a
/// connection not run or undecided, or an evidence not run or incomplete.
pub const STANDING_UNCHECKED: &str = "unchecked";
/// Every standing, in the order the summary's `waived_by_standing` lists them.
pub const STANDINGS: [&str; 5] = [
    STANDING_TEXT,
    STANDING_CONNECTED,
    STANDING_CHECKED_ON_RUNS,
    STANDING_PROVED,
    STANDING_UNCHECKED,
];
/// The status of a check of a waived item's invariant that this build does not run.
pub const CHECK_NOT_RUN: &str = "not-run";
/// The document member that holds, by waived item id, the connection of the item's invariant
/// (`{invariant, connection}`), which [`derive`] reads into each item's `waiver_check`.
pub const WAIVER_CHECKS: &str = "waiver_checks";
/// The document member that holds, by waived item id, why the waiver's citation fails under
/// `[citations] form = "kk"`: each cite that is no obligation of the definition, in words
/// ([`citation_failures`]), which [`derive`] reads into the item's `waiver_failed`.
pub const WAIVER_CITATIONS: &str = "waiver_citations";
/// The check of a waived item whose failure `waiver_failed` names: the connection.
pub const CHECK_CONNECTION: &str = "connection";
/// The check of a waived item whose failure `waiver_failed` names: the evidence on runs.
pub const CHECK_EVIDENCE: &str = "evidence";
/// The check of a waived item whose failure `waiver_failed` names: the citation, under
/// `[citations] form = "kk"`.
pub const CHECK_CITATION: &str = "citation";
/// The document member that holds the evidence runs of the command's invariants, `{run,
/// cached}`, which [`derive`] reads into the summary's `invariant_runs`.
pub const INVARIANT_RUNS: &str = "invariant_runs";

/// Why a waiver of an obligation has lapsed (`waiver_lapsed`): a program covers its item.
pub const NEEDLESS_COVERED: &str = "covered";
/// Why a waiver of an obligation has lapsed: the item is listed but is no obligation.
pub const NEEDLESS_NOT_OBLIGATION: &str = "not-an-obligation";

/// The `kind` of a `[token]` production item in `families.parser_productions`.
pub const TOKEN: &str = "token";

/// The families of the document, in target order.
pub const FAMILIES: [&str; 8] = [
    "rules",
    "requirements",
    "syntax",
    "parser_productions",
    "rule_windows",
    "syntax_paths",
    "equation_windows",
    "flips",
];

/// The tiers a `coverage` command asks for. A document states only the tiers it computed
/// (`settings.tiers`): tier 2's one family, condition flips, is computed only where the front end
/// derives the flips ([`crate::flips`]).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Tier {
    /// `--tier 1`: the families read from the baseline runs alone; no mutant runs.
    One,
    /// `--tier 2` (the default): tier 1, and the condition flips run by the kill search.
    #[default]
    Two,
}

/// Options of the `coverage` command.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CoverageOptions {
    /// Re-run every program that has a current record and compare (README 5.3).
    pub verify: bool,
    /// The cache directory; default `<directory of FLOW.toml>/.kink-flow`.
    pub cache: Option<PathBuf>,
    /// The tiers asked for.
    pub tier: Tier,
    /// `--depth N`: the depth asked for instead of `[coverage] depth`, for exploration.
    pub depth: Option<NonZeroU64>,
    /// `--parser-productions`: compute the Tier-1 `parser_productions` family even when
    /// `[coverage] parser_productions` is false (the lock is left unwritten).
    pub parser_productions: bool,
    /// `--lock FILE`: the coverage lock ([`crate::lock`], [`LockKind::Coverage`]), read for each
    /// flip's recorded killer and rewritten after a run with the manifest's own settings
    /// ([`command`]).
    pub lock: Option<PathBuf>,
    /// `--locked`: compare the run with its lock, and leave the lock unwritten.
    pub locked: bool,
    /// How many threads compile flip mutants ahead of their turn (`--compile-workers`; `None`:
    /// [`crate::search::DEFAULT_COMPILE_WORKERS`]). 1 compiles each mutant in its own campaign
    /// call, on the calling thread. Every document, record and lock is the same for every value.
    pub compile_workers: Option<usize>,
    /// `--jobs N`: up to N jobs at once, each on a worker thread, as the host's memory admits
    /// them ([`crate::jobs`]; `None` or 1: the serial run, exactly). Every live baseline result
    /// run and every live flip resolution and mutant run is such a job. Every coverage document
    /// (but its wall-clock members and `admitted_on_reserve`), outcome record, result record and
    /// lock is the same for every N.
    pub jobs: Option<std::num::NonZeroUsize>,
    /// `--memory-reserve GIB`, in KiB: the memory `--jobs` keeps free when admitting a job
    /// (`None`: a tenth of the host's total).
    pub memory_reserve_kib: Option<u64>,
    /// `--only ID`: run only these derived condition flips (repeatable; leaves the lock unwritten).
    pub only: Vec<String>,
    /// `--try SPEC`: try a program first on a condition flip without hand-editing `kink.lock`
    /// (repeatable): `PROG` (with a single `--only ID`) or `FLIP=PROG`.
    pub try_killers: Vec<crate::search::TryKiller>,
    /// `--deny-assumed`: fail with a finding (exit 1) when the definition has any reachable
    /// `assumed` totality; ignores `underspecified` functions and is not recorded in `kink.lock`.
    pub deny_assumed: bool,
}

/// Why `--only` or `--try` cannot be used with `options`, or `None`.
#[must_use]
pub fn coverage_options_conflict(options: &CoverageOptions) -> Option<String> {
    if !options.only.is_empty() {
        if options.tier == Tier::One {
            return Some(
                "--only selects condition flips, and --tier 1 runs none: drop --only or --tier 1"
                    .to_owned(),
            );
        }
        if options.locked {
            return Some(
                "--locked compares a run of every flip with its lock, and --only selects a \
                 subset: drop one of them"
                    .to_owned(),
            );
        }
    }
    if options.try_killers.is_empty() {
        return None;
    }
    if options.tier == Tier::One {
        return Some(
            "--try names a killer hint for a condition flip, and --tier 1 runs none".to_owned(),
        );
    }
    if options.verify {
        return Some(
            "--verify re-proves the records of a run without ad-hoc killer hints: drop --try"
                .to_owned(),
        );
    }
    if options.locked {
        return Some(
            "--locked compares the run with its lock without ad-hoc killer hints: drop --locked \
             or --try"
                .to_owned(),
        );
    }
    let mut seen = BTreeSet::new();
    for hint in &options.try_killers {
        let flip_id = match &hint.mutation {
            Some(id) => id.as_str(),
            None if options.only.len() == 1 => options.only[0].as_str(),
            None => {
                return Some(format!(
                    "--try {} without `FLIP=` requires exactly one `--only ID` (or use `--try \
                     FLIP={}`)",
                    hint.program, hint.program
                ));
            }
        };
        if !seen.insert(flip_id.to_owned()) {
            return Some(format!("--try names flip `{flip_id}` more than once"));
        }
    }
    None
}

impl CoverageOptions {
    /// The depth the command computes: `--depth`, else `[coverage] depth`.
    #[must_use]
    pub fn depth(&self, manifest: &FlowManifest) -> NonZeroU64 {
        self.depth.unwrap_or(manifest.coverage.depth)
    }

    /// Whether the command computes `families.parser_productions`: `--parser-productions` or
    /// `[coverage] parser_productions = true`.
    #[must_use]
    pub fn parser_productions(&self, manifest: &FlowManifest) -> bool {
        self.parser_productions || manifest.coverage.parser_productions
    }
}

/// `kink-flow coverage`: the coverage document and whether the command found no corpus or
/// infrastructure error; the exit status joins it with the status the document gives
/// (`crate::cli::coverage_status`). The derived part ([`derive`]) is left for the caller to add
/// once a front end has annotated the rules, `spelling` saying how its fuzz jobs are spelled.
/// kink-flow's own front end derives no flips, so the flips family does not run
/// ([`coverage_front`]). No lock is read or written: `options.lock` is the command's
/// ([`command`]).
pub fn coverage(manifest: &FlowManifest, options: &CoverageOptions) -> (Value, bool) {
    coverage_front(manifest, options, &FrontEnd::default(), None)
}

/// The command `coverage` for a front end: [`coverage_front`] with the lock `options.lock`
/// names, annotated and derived, and the lock settled ([`settle_lock`]). A lock that does not
/// decode refuses the command before the specification is admitted, with no family and no
/// program ([`lock_refused`]).
pub fn command(
    manifest: &FlowManifest,
    options: &CoverageOptions,
    front: &FrontEnd<'_>,
) -> (Value, bool) {
    // A lock that does not decode refuses the command, with or without `--locked`
    // ([`Lock::read_for`]).
    let read = |path: &Path| {
        Lock::read_for(path, LockKind::Coverage, manifest.definition.as_deref()).map(|lock| {
            lock.with_assumed_totals(&manifest.assumed_totals)
                .with_underspecified(&manifest.underspecified_functions)
                .with_hook_modules(&manifest.hook_modules)
        })
    };
    let lock = match options.lock.as_deref().map(read).transpose() {
        Ok(lock) => lock,
        Err(detail) => {
            let path = options.lock.as_deref().unwrap_or_else(|| Path::new(""));
            return (front.annotated(lock_refused(path, &detail)), false);
        }
    };
    // The derived part reads the rules as the front end named them, so it follows the
    // annotation; `derive` and the annotation are idempotent.
    let (document, mut ok) = coverage_front(manifest, options, front, lock.as_ref());
    let mut document = front.annotated(document);
    derive(&mut document, front.spelling);
    if let Some(lock) = &lock {
        ok &= settle_lock(&mut document, lock, manifest, options);
    }
    (document, ok)
}

/// Settle the coverage lock of a command whose document is `document` (annotated and derived,
/// since the rendering names rules as the front end does): set the document's `lock` and return
/// whether no write failed. The lock is compared and written only after a run with the
/// manifest's own settings, which judged every flip: under `--tier 1` (no flip runs) it is left
/// as it is with reason `tier-1`, under a `--depth` other than `[coverage] depth` or a deep
/// family's own depth with reason `depth`, and after a search a corpus error stopped with reason `stopped`; otherwise as
/// [`Lock::settle`] settles a run's (`--locked` compares, `--verify` writes nothing).
pub fn settle_lock(
    document: &mut Value,
    lock: &Lock,
    manifest: &FlowManifest,
    options: &CoverageOptions,
) -> bool {
    let partial = if document["spec"]["outcome"] == "refused" {
        None
    } else if options.tier == Tier::One {
        Some("tier-1")
    } else if options.depth.is_some_and(|asked| {
        let section = &manifest.coverage;
        asked != section.depth
            || [
                DeepKind::RuleWindows,
                DeepKind::SyntaxPaths,
                DeepKind::EquationWindows,
            ]
            .into_iter()
            .any(|kind| section.depth_of(kind, None) != asked)
    }) {
        Some("depth")
    } else if options.parser_productions {
        Some("parser-productions")
    } else if !options.only.is_empty() {
        Some("only")
    } else {
        None
    };
    if let Some(reason) = partial {
        document["lock"] = lock.not_written(reason);
        return true;
    }
    let store = kink_corpus::Store::new(cache_directory(manifest, options.cache.as_deref()));
    let stopped = !document["families"]["flips"]["search"]["stopped"].is_null();
    let (value, written) = lock.settle(
        &store,
        document,
        Settle {
            locked: options.locked,
            verify: options.verify,
            only: &[],
            stopped,
        },
    );
    document["lock"] = value;
    written
}

/// The coverage document of a command whose lock at `path` does not decode: it names the refused
/// lock (`lock: {path, outcome: "refused", detail}`), and has no specification, no program and
/// no family, since the lock is read before admission. Under the Z3 profile it names the Z3 build
/// (`z3`, [`crate::with_z3_build`]), as every coverage document does.
#[must_use]
pub fn lock_refused(path: &Path, detail: &str) -> Value {
    crate::with_z3_build(json!({
        "schema": COVERAGE_SCHEMA,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "lock": crate::lock::refused_value(path, detail),
    }))
}

/// [`coverage`] for a front end: under tier 2, the flips it derives
/// ([`FrontEnd::derived`]) are deduced unreached or run by the kill search
/// ([`crate::flips`]), reading the rules' items as the front end annotates them, each flip's
/// recorded killer read from `lock` (tried first while it kills); the document is returned
/// annotated, with no `lock` settled ([`command`] settles it).
pub fn coverage_front(
    manifest: &FlowManifest,
    options: &CoverageOptions,
    front: &FrontEnd<'_>,
    lock: Option<&Lock>,
) -> (Value, bool) {
    let original_manifest = manifest;
    let all_compare_only = manifest.has_compare_only_programs()
        && manifest
            .programs
            .iter()
            .all(|program| program.scope.is_compare_only());
    let verification;
    let manifest = if manifest.has_compare_only_programs() {
        verification = manifest.verification_manifest();
        &verification
    } else {
        manifest
    };
    // `--jobs` above one ([`crate::jobs`]); `None`: the serial run.
    let jobs = crate::jobs::Jobs::of(
        options.jobs,
        options.memory_reserve_kib,
        manifest.budget.memory_mb,
    );
    let on_reserve = jobs.as_ref().is_some_and(crate::jobs::Jobs::on_reserve);
    // Every document names the stop, a refused specification's too, as `check` and `run` do.
    let stopped = |mut document: Value| {
        if let Some(stop) = manifest.stop_value() {
            document["stop"] = stop;
        }
        if let Some(observe) = manifest.observe_value() {
            document["observe"] = observe;
        }
        if let Some(projections) = manifest.projections_value() {
            document["projections"] = projections;
        }
        if on_reserve {
            document[crate::compare::ADMITTED_ON_RESERVE] = json!(true);
        }
        document
    };
    // Tier 2 is computed only where it runs: the front end derives the flips and tier 1 alone
    // was not asked for.
    let tier_two = matches!(front.derived, Derived::Flips(_) | Derived::Planned { .. })
        && options.tier == Tier::Two;
    // The depth every baseline run of the command collects at: the deepest family's.
    let depth = manifest.coverage.collection_depth(options.depth);
    let parser_productions_on = options.parser_productions(manifest);
    let settings = settings(manifest, options.depth, parser_productions_on, tier_two);
    let refused = |record: &AdmissionRecord| {
        stopped(document(
            record,
            None,
            settings.clone(),
            Vec::new(),
            None,
            Vec::new(),
            Value::Null,
        ))
    };
    let refuse_options = |reason: &str, detail: String| {
        let mut record = AdmissionRecord::new(&original_manifest.spec.main_module);
        record.refusal = Some(AdmissionRefusal {
            stage: "coverage".into(),
            reason: reason.into(),
            detail,
        });
        (refused(&record), false)
    };
    if let Some(detail) = coverage_options_conflict(options) {
        return refuse_options("invalid-options", detail);
    }
    for hint in &options.try_killers {
        match original_manifest
            .programs
            .iter()
            .find(|program| program.id == hint.program)
        {
            None => {
                return refuse_options(
                    "unknown-program",
                    format!("--try: no program of the corpus has id `{}`", hint.program),
                );
            }
            Some(program) if program.scope.is_compare_only() => {
                return refuse_options(
                    "invalid-options",
                    format!(
                        "--try: program `{}` has `scope = \"compare\"` and does not participate \
                         in `coverage`",
                        hint.program
                    ),
                );
            }
            Some(_) => {}
        }
    }
    say(
        front.progress,
        Line::CoverageStarts {
            tier_two,
            programs: manifest.programs.len(),
        },
    );
    say(front.progress, Line::AdmittingSpecification);
    let cache = cache_directory(manifest, options.cache.as_deref());
    let mut admission_mismatches = Vec::new();
    let (mut record, admitted) = crate::admit::admit_spec_cached(
        manifest,
        Some(crate::admit::AdmissionCache {
            cache: &cache,
            read_only: false,
            verify: options.verify,
        }),
        crate::memo::MemoUse::On,
        &mut admission_mismatches,
    );
    let Some((spec, mut inputs)) = admitted else {
        let mut doc = refused(&record);
        if !admission_mismatches.is_empty() {
            doc["mismatches"] = json!(admission_mismatches);
        }
        return (doc, false);
    };
    // The one scope of every family; a front end's flip that changes a sentence outside it is
    // moved to the list's `not_generated` before anything reads the list.
    let scope = scope::Scope::of(&spec, manifest, front.invariants);
    let scoped;
    let unjudged;
    let derived = match front.derived {
        Derived::Flips(list) => {
            scoped = crate::flips::scoped(list, &spec, &scope);
            Derived::Flips(&scoped)
        }
        Derived::Unjudged(list)
        | Derived::Planned {
            obligations: list, ..
        } => {
            unjudged = crate::flips::scoped(list, &spec, &scope);
            Derived::Unjudged(&unjudged)
        }
        none => none,
    };
    if let Some(refusal) = stale_pending(manifest, derived) {
        record.refusal = Some(refusal);
        return (refused(&record), false);
    }
    let mut try_killers = BTreeMap::new();
    if !options.only.is_empty() || !options.try_killers.is_empty() {
        if let Some(reason) = derived.none_reason() {
            record.refusal = Some(AdmissionRefusal {
                stage: "coverage".into(),
                reason: "invalid-options".into(),
                detail: format!("--only / --try require condition flips ({reason})"),
            });
            return (refused(&record), false);
        }
        let known_flips: BTreeSet<&str> = derived.ids().collect();
        for id in &options.only {
            if !known_flips.contains(id.as_str()) {
                record.refusal = Some(AdmissionRefusal {
                    stage: "coverage".into(),
                    reason: "unknown-flip".into(),
                    detail: format!(
                        "--only {id}: no derived condition flip has this id ({} flips derived)",
                        known_flips.len()
                    ),
                });
                return (refused(&record), false);
            }
        }
        for hint in &options.try_killers {
            let flip_id = hint
                .mutation
                .as_deref()
                .unwrap_or_else(|| options.only[0].as_str());
            if !known_flips.contains(flip_id) {
                record.refusal = Some(AdmissionRefusal {
                    stage: "coverage".into(),
                    reason: "unknown-flip".into(),
                    detail: format!(
                        "--try: no derived condition flip has id `{flip_id}` ({} flips derived)",
                        known_flips.len()
                    ),
                });
                return (refused(&record), false);
            }
            try_killers.insert(flip_id.to_owned(), hint.program.clone());
        }
    }
    let prepared = match (front.derived, derived) {
        (Derived::Planned { prepare, .. }, Derived::Unjudged(obligations)) if tier_two => {
            let filtered;
            let to_prepare = if options.only.is_empty() {
                obligations
            } else {
                let mut list = obligations.clone();
                list.entries
                    .retain(|entry| options.only.iter().any(|id| id == &entry.id));
                filtered = list;
                &filtered
            };
            say(
                front.progress,
                Line::CoveragePreparingFlips {
                    obligations: to_prepare.entries.len(),
                },
            );
            let mut list = prepare(manifest, to_prepare);
            list.not_generated.clone_from(&obligations.not_generated);
            for entry in &mut list.entries {
                crate::flips::retain_in_scope(entry, &spec, &scope);
            }
            Some(list)
        }
        _ => None,
    };
    // Above depth 1, each deep family's universe, from the definition alone and counted, never
    // enumerated, so no universe is too large to measure; its `max_obligations` bounds what the
    // family lists, not what it counts.
    let section = &manifest.coverage;
    let deep = |kind: DeepKind| {
        let depth = section.depth_of(kind, options.depth);
        (
            usize::try_from(depth.get()).unwrap_or(usize::MAX),
            section.max_obligations_of(kind).get(),
            section.family(kind),
        )
    };
    let (window_depth, window_max, window_family) = deep(DeepKind::RuleWindows);
    let (path_depth, path_max, path_family) = deep(DeepKind::SyntaxPaths);
    let equation_depth = section.computed_depth_of(DeepKind::EquationWindows, options.depth);
    let equation_max = section.max_obligations_of(DeepKind::EquationWindows).get();
    let equation_family = section.family(DeepKind::EquationWindows);
    let universe = (window_depth > 1).then(|| {
        windows::Universe::of(&spec, &scope, window_depth, |at, sentence| {
            window_family.selects(&at.module, None, &labels_of(at, sentence))
        })
    });
    let equation_universe = (equation_depth.get() > 1).then(|| {
        equations::Universe::of(&spec, &scope, |at, sentence| {
            equation_family.selects(&at.module, None, &labels_of(at, sentence))
        })
    });
    let path_universe = (path_depth > 1).then(|| {
        paths::Universe::of(&spec, manifest, path_depth, |production| {
            path_family.selects(
                &production.at.module,
                Some(&production.sort),
                &[production.label.as_str()],
            )
        })
    });
    // A scope that selects no root leaves its family empty: no refusal, since the manifest may
    // mean it while the definition grows, but a warning, on stderr and in the document.
    let mut warnings = Vec::new();
    for (name, family, roots) in [
        (
            "rule_windows",
            window_family,
            universe
                .as_ref()
                .and_then(|universe| universe.as_ref().ok())
                .map(windows::Universe::roots),
        ),
        (
            "syntax_paths",
            path_family,
            path_universe
                .as_ref()
                .and_then(|universe| universe.as_ref().ok())
                .map(paths::Universe::roots),
        ),
        (
            "equation_windows",
            equation_family,
            equation_universe
                .as_ref()
                .and_then(|universe| universe.as_ref().ok())
                .map(equations::Universe::roots),
        ),
    ] {
        if roots == Some(0) && !family.scope.is_empty() {
            let scope = family
                .scope
                .iter()
                .map(crate::manifest::ScopePattern::text)
                .collect::<Vec<_>>()
                .join(", ");
            let detail = format!(
                "[coverage.{name}] scope ({scope}) selects no root of the definition, so the \
                 family's universe is empty"
            );
            eprintln!("kink-flow: warning: {detail}");
            warnings.push(
                json!({"family": name, "warning": "scope-selects-nothing", "detail": detail}),
            );
        }
    }
    let mut inputs = inputs.session(&spec);
    say(front.progress, Line::PreparingBaselineRunner);
    let runner = match BaselineRunner::with_depth(&spec, manifest, depth) {
        Ok(runner) => runner,
        Err(e) => {
            record.refusal = Some(runner_refusal(e));
            return (refused(&record), false);
        }
    };
    let update = update_results_with(
        &spec,
        manifest,
        &mut inputs,
        &runner,
        &cache,
        options.verify,
        front.progress,
        jobs.as_ref(),
        StoredRuns::Kept,
    );
    let mut mismatches = admission_mismatches;
    mismatches.extend(update.mismatches.iter().cloned());
    let mut ok = update.ok() && mismatches.is_empty();
    let items = rule_items(&spec, manifest, &scope, &update.rows);
    let syntax = syntax_family(&spec, manifest, &update.rows, &items);
    let parser_productions =
        parser_productions_on.then(|| parser_productions_family(&spec, manifest, &update.rows));
    let execution: ExecutionDigest = update.execution;
    let programs = data_marked(
        update.rows.iter().map(|row| row.row.clone()).collect(),
        &spec.data,
    );
    let mut document = stopped(document(
        &record,
        Some(update.spec_digest),
        settings.clone(),
        programs,
        Some((items, syntax, parser_productions)),
        mismatches,
        runner.baseline_runs(),
    ));
    document["spec"]["execution_digest"] = execution.value();
    document["result_cache"] = result_cache_value(manifest.budget.backend_options());
    document["data"] = spec.data.value();
    document["result"] = spec.result.value();
    document["spec"]["exclusion"] = runner.definition_exclusion();
    document["spec"]["short_circuit"] = runner.short_circuit();
    if !manifest.assumed_totals.is_empty() || !manifest.underspecified_functions.is_empty() {
        let entries = |list: &[(String, String)]| {
            list.iter()
                .map(|(label, reason)| json!({"label": label, "reason": reason}))
                .collect::<Vec<_>>()
        };
        let mut assumptions = json!({
            "counts": {
                "assumed_totals": manifest.assumed_totals.len(),
                "underspecified": manifest.underspecified_functions.len(),
            },
            "assumed_totals": entries(&manifest.assumed_totals),
            "underspecified": entries(&manifest.underspecified_functions),
        });
        if options.deny_assumed && !manifest.assumed_totals.is_empty() {
            assumptions["denied"] = json!(true);
        }
        document["assumptions"] = assumptions;
    }
    if !warnings.is_empty() {
        document["warnings"] = json!(warnings);
    }
    // The deep items a waiver or one of its cites names are listed whatever their status, so
    // that a waiver finds its item and a cite its obligation: each id is read by the names the
    // derived document gives the rules and the productions, from a probe derived before any deep
    // family exists, and only where a deep family is computed and some waiver is written. A
    // waiver's item is also a part that can waive the deep items containing it (`Parts`).
    let named_ids = section
        .argued
        .iter()
        .flat_map(|waiver| std::iter::once(&waiver.item).chain(&waiver.cites))
        .filter(|id| {
            id.starts_with("window:")
                || id.starts_with("path:")
                || id.starts_with(equations::PREFIX)
        })
        .cloned()
        .collect::<Vec<_>>();
    let deep_on = universe.is_some() || path_universe.is_some() || equation_universe.is_some();
    let names = (deep_on && !section.argued.is_empty()).then(|| {
        let mut probe = front.annotated(document.clone());
        derive(&mut probe, front.spelling);
        deep_names(&probe)
    });
    // The syntax paths read the productions kink-flow reached, before a front end adds its
    // joint field values to the family.
    if let Some(universe) = &path_universe {
        document["families"]["syntax_paths"] = match universe {
            Ok(universe) => {
                let named = names
                    .as_ref()
                    .map_or_else(BTreeSet::new, |(_, productions)| {
                        named_ids
                            .iter()
                            .filter_map(|id| universe.resolve(id, productions, path_depth))
                            .collect()
                    });
                let mut parts = windows::Parts::default();
                if let Some((_, productions)) = &names {
                    for waiver in &section.argued {
                        let id = &waiver.item;
                        if let Some(name) = id.strip_prefix("syntax:") {
                            parts.productions.extend(
                                productions
                                    .iter()
                                    .filter(|(_, named)| named.as_str() == name)
                                    .map(|(symbol, _)| (id.clone(), symbol.clone())),
                            );
                        } else if let Some(path) = universe.resolve(id, productions, path_depth) {
                            parts.paths.push((id.clone(), path));
                        }
                    }
                }
                paths::family(
                    universe,
                    path_depth,
                    &update.rows,
                    &manifest.programs,
                    document["families"]["rules"]["items"]
                        .as_array()
                        .map_or(&[][..], Vec::as_slice),
                    document["families"]["syntax"]["items"]
                        .as_array()
                        .map_or(&[][..], Vec::as_slice),
                    &named,
                    &parts,
                    path_max,
                )
            }
            Err(reason) => paths::unread(path_depth, reason),
        };
    }
    let mut document = front.annotated(document);
    // The rule windows read the rules as the front end annotated them: which single rules fired.
    if let Some(universe) = &universe {
        document["families"]["rule_windows"] = match universe {
            Ok(universe) => {
                let named = names.as_ref().map_or_else(BTreeSet::new, |(rules, _)| {
                    named_ids
                        .iter()
                        .filter_map(|id| universe.resolve(id, rules, window_depth))
                        .collect()
                });
                let mut parts = windows::Parts::default();
                if let Some((rules, _)) = &names {
                    for waiver in &section.argued {
                        let id = &waiver.item;
                        if let Some(name) = id.strip_prefix("rule:") {
                            parts.rules.extend(
                                rules
                                    .iter()
                                    .filter(|(_, named)| named.as_str() == name)
                                    .map(|(at, _)| (id.clone(), at.clone())),
                            );
                        } else if let Some(window) = universe.resolve(id, rules, window_depth) {
                            parts.windows.push((id.clone(), window));
                        }
                    }
                }
                windows::family(
                    universe,
                    window_depth,
                    &update.rows,
                    &manifest.programs,
                    document["families"]["rules"]["items"]
                        .as_array()
                        .map_or(&[][..], Vec::as_slice),
                    &runner,
                    &named,
                    &parts,
                    window_max,
                )
            }
            Err(reason) => windows::unread(window_depth, reason),
        };
    }
    // The equation windows read the rules as the front end annotated them: which equations
    // fired.
    if let Some(universe) = &equation_universe {
        document["families"]["equation_windows"] = match universe {
            Ok(universe) => {
                let named = names.as_ref().map_or_else(BTreeSet::new, |(rules, _)| {
                    named_ids
                        .iter()
                        .filter_map(|id| universe.resolve(id, rules))
                        .collect()
                });
                let mut parts = windows::Parts::default();
                if let Some((rules, _)) = &names {
                    for waiver in &section.argued {
                        let id = &waiver.item;
                        if let Some(name) = id.strip_prefix("rule:") {
                            parts.rules.extend(
                                rules
                                    .iter()
                                    .filter(|(_, named)| named.as_str() == name)
                                    .map(|(at, _)| (id.clone(), at.clone())),
                            );
                        } else if let Some(window) = universe.resolve(id, rules) {
                            parts.windows.push((id.clone(), window));
                        }
                    }
                }
                equations::family(
                    universe,
                    &update.rows,
                    &manifest.programs,
                    document["families"]["rules"]["items"]
                        .as_array()
                        .map_or(&[][..], Vec::as_slice),
                    &named,
                    &parts,
                    equation_max,
                )
            }
            Err(reason) => equations::unread(reason),
        };
    }
    // The ids the obligation waivers, invariants, and `[coverage] mcdc` name are the derived
    // document's: derive in place once without deep-cloning the JSON DOM, run every pre-mutant
    // check, then `unwaive` before running flips (the final `derive` after `run_flips` is
    // idempotent).
    let section = &manifest.coverage;
    let mcdc_named = matches!(&section.mcdc, crate::manifest::Mcdc::Rules(names) if !names.is_empty());
    let needs_probe = !section.argued.is_empty() || !section.invariants.is_empty() || mcdc_named;
    if needs_probe {
        derive_with(&mut document, front.spelling, true);
        if let Some(refusal) = stale_waivers(&document, manifest, derived)
            .or_else(|| invariant_refusal(&document, manifest))
            .or_else(|| stale_mcdc_derived(&document, manifest))
        {
            record.refusal = Some(refusal);
            return (refused(&record), false);
        }
        // Under `[citations] form = "kk"`, each cite of an obligation waiver is an obligation of
        // the definition, or the waiver fails (module documentation, "Waived obligations").
        if section.citations == CitationForm::Kk && !section.argued.is_empty() {
            let citations = citation_failures(&document, manifest, derived);
            document[WAIVER_CITATIONS] = citations;
        }
        // Each invariant resolved by the front end, and each waived item's connection to its own,
        // before any mutant runs (module documentation, "Waived obligations").
        if !section.invariants.is_empty() {
            let resolved = match invariants::resolve(manifest, &spec, front.invariants, &execution)
            {
                Ok(resolved) => resolved,
                Err(refusal) => {
                    record.refusal = Some(refusal);
                    return (refused(&record), false);
                }
            };
            for (index, invariant) in section.invariants.iter().enumerate() {
                if let Some((_, identity)) = resolved.get(&invariant.name) {
                    document["settings"]["invariants"][index]["identity"] = identity.clone();
                }
            }
            let connections = match invariants::connections(
                &document,
                &spec,
                manifest,
                &resolved,
                inputs.backend(),
                &execution,
                &cache,
                options.verify,
            ) {
                Ok(connections) => connections,
                Err(refusal) => {
                    record.refusal = Some(refusal);
                    return (refused(&record), false);
                }
            };
            let mut checks = connections.checks;
            // Whether each item's checks rest on functions, which both checks presuppose
            // (`invariants`, "The function"), before the evidence: an item they do not is
            // credited and refuted by nothing, so its evidence is not read.
            for (id, check) in checks
                .as_object_mut()
                .into_iter()
                .flat_map(|checks| checks.iter_mut())
            {
                let Some((invariant, _)) = check["invariant"]
                    .as_str()
                    .and_then(|name| resolved.get(name))
                else {
                    continue;
                };
                let seeds = connections
                    .symbols
                    .get(id)
                    .cloned()
                    .unwrap_or_else(|| BTreeSet::from([invariant.symbol.clone()]));
                check["function"] = invariants::function_check(
                    &invariant.symbol,
                    &seeds,
                    |seeds| scope.closure_of(seeds),
                    &spec.data,
                );
            }
            // The evidence of each invariant on the corpus's runs (`evidence`).
            let found = evidence::evidence(
                &document,
                &resolved,
                &checks,
                &mut evidence::Context {
                    spec: &spec,
                    manifest,
                    update: &update,
                    inputs: &mut inputs,
                    depth,
                    execution: &execution,
                    cache: &cache,
                    verify: options.verify,
                },
            );
            for (id, value) in found.items {
                checks[id.as_str()]["evidence"] = value;
            }
            document[WAIVER_CHECKS] = checks;
            document[INVARIANT_RUNS] = found.runs;
        }
        unwaive(&mut document);
    }
    let filtered_flips;
    let flips_to_run = match prepared.as_ref().map_or(derived, Derived::Flips) {
        Derived::Flips(list) if !options.only.is_empty() && prepared.is_none() => {
            let mut selected = list.clone();
            selected
                .entries
                .retain(|entry| options.only.iter().any(|id| id == &entry.id));
            filtered_flips = selected;
            Derived::Flips(&filtered_flips)
        }
        other => other,
    };
    document["families"]["flips"] = match flips_to_run {
        Derived::Flips(list) if tier_two && all_compare_only => flips_not_run(
            Some(list.entries.len()),
            "every program of the flow has `scope = \"compare\"`, leaving none for tier-2 flips",
        ),
        Derived::Flips(list) if tier_two => {
            let (mut family, searched) = run_flips(
                &mut document,
                list,
                crate::search::DerivedContext {
                    spec: &spec,
                    manifest,
                    inputs: &mut inputs,
                    runner: &runner,
                    update: &update,
                    cache: &cache,
                    mode: if options.verify {
                        crate::search::RunMode::Verify
                    } else {
                        crate::search::RunMode::Search
                    },
                    recorded: lock.map(Lock::killers).unwrap_or_default(),
                    try_killers,
                    spelling: front.spelling,
                    vocabulary: front.implementations,
                    jobs,
                    compile_workers: options.compile_workers,
                    progress: front.progress,
                },
            );
            if !options.only.is_empty() {
                family["only"] = json!(options.only);
            }
            ok &= searched;
            family
        }
        Derived::None(reason) => flips_not_run(None, reason),
        Derived::Unjudged(_) if options.tier == Tier::Two => flips_not_run(
            Some(derived.ids().count()),
            "the front end supplied flip obligations without mutation judgements",
        ),
        derived => flips_not_run(Some(derived.ids().count()), FLIPS_TIER_ONE),
    };
    (document, ok)
}

/// The tier-1 obligations of the admitted specification `spec` (`record` its admission) under
/// `manifest`'s syntax selection, as no program covers any: the coverage document of a corpus
/// with no program and the default `[coverage]` section, annotated by `front` and derived with
/// its spelling, so that every item has the id `coverage` gives it. A family's universe is a
/// function of the definition and the front end's selection, so this lists every obligation of
/// the families tier 1 reads (`fuzz --cover` resolves an id in it, `crate::fuzz_goal`), each open;
/// nothing runs and no cache is read.
pub(crate) fn universe(
    spec: &crate::admit::AdmittedSpec,
    record: &AdmissionRecord,
    manifest: &FlowManifest,
    front: &FrontEnd<'_>,
) -> Value {
    let mut empty = manifest.clone();
    empty.programs = Vec::new();
    empty.coverage = crate::manifest::CoverageSection::default();
    // The scope is the manifest's: its claim helpers are `empty`'s, and its invariants set aside
    // the sentences only they reach, as `coverage` does.
    let items = rule_items(
        spec,
        &empty,
        &scope::Scope::of(spec, manifest, front.invariants),
        &[],
    );
    let syntax = syntax_family(spec, &empty, &[], &items);
    let mut document = document(
        record,
        None,
        settings(&empty, None, false, false),
        Vec::new(),
        Some((items, syntax, None)),
        Vec::new(),
        Value::Null,
    );
    document["families"]["flips"] = flips_not_run(None, FLIPS_TIER_ONE);
    let mut document = front.annotated(document);
    derive(&mut document, front.spelling);
    document
}

/// The flips family of a document whose flips do not run: how many obligations it has, where
/// the front end derived them, and why it does not run. No status is shown: a rendering must not
/// depend on what the cache holds.
fn flips_not_run(obligations: Option<usize>, reason: &str) -> Value {
    json!({
        "tier": 2,
        "run": false,
        "obligations": obligations,
        "reason": reason,
        "items": [],
    })
}

/// The flips family of `list` ([`crate::flips`]), its items before [`derive`] names their
/// sentences and counts them, and whether the search found no corpus error and no failure.
/// Each admitted flip is resolved against the specification first (resolution only loads): one
/// that does not resolve is `refused` by kink-flow; one whose occurrences no comparable program
/// reached is `unreached` with no run; every other one runs, in the list's order, through the
/// kill search ([`crate::search::search_derived`]). `--verify`'s mismatches join the document's.
fn run_flips(
    document: &mut Value,
    list: &DerivedList,
    context: crate::search::DerivedContext<'_, '_>,
) -> (Value, bool) {
    // The rules' items as the front end annotated them, by sentence.
    let rules = document["families"]["rules"]["items"]
        .as_array()
        .map_or(&[][..], Vec::as_slice)
        .iter()
        .filter_map(|item| {
            Some((
                (item["module"].as_str()?.to_owned(), item["index"].as_u64()?),
                item,
            ))
        })
        .collect::<BTreeMap<_, _>>();
    // A comparable program whose recorded coverage is not complete covers only what its run
    // explored before it stopped, so it may have reached every occurrence.
    let incomplete = context
        .manifest
        .programs
        .iter()
        .zip(&context.update.rows)
        .filter(|(_, row)| row.covers())
        .filter(|(_, row)| {
            row.record
                .as_ref()
                .is_none_or(|record| record["coverage"]["complete"] != true)
        })
        .map(|(program, _)| program.id.clone())
        .collect::<Vec<_>>();
    let admitted = list
        .entries
        .iter()
        .enumerate()
        .filter(|(_, entry)| matches!(entry.judged, Judged::Admitted { .. }))
        .map(|(index, entry)| {
            (
                index,
                entry.mutation().expect("an admitted flip has its edits"),
            )
        })
        .collect::<Vec<_>>();
    let mut resolved_admitted = {
        say(
            context.progress,
            Line::CoverageFlipsResolving {
                count: admitted.len(),
            },
        );
        let mutations = admitted
            .iter()
            .map(|(_, mutation)| mutation)
            .collect::<Vec<_>>();
        let resolutions = context.jobs.map(|jobs| {
            crate::jobs::Admission::new(
                jobs.for_resolutions(context.manifest.budget.resolve_memory_mb),
            )
        });
        crate::search::resolve_live(
            context.manifest,
            &context.spec.loaded,
            &mutations,
            resolutions.as_ref(),
            context.progress,
        )
        .into_iter()
        .zip(admitted)
        .map(|(resolution, (index, mutation))| {
            let resolution =
                resolution.and_then(|resolved| resolved.run_refusal().map_or(Ok(resolved), Err));
            (index, (mutation, resolution))
        })
        .collect::<BTreeMap<_, _>>()
    };
    let mut items = Vec::new();
    let mut runs = Vec::new();
    let mut unreached_count = 0usize;
    let mut refused_count = 0usize;
    for (entry_index, entry) in list.entries.iter().enumerate() {
        let occurrences = entry
            .occurrences
            .iter()
            .map(|occurrence| {
                let key = (
                    occurrence.sentence.module.clone(),
                    u64::from(occurrence.sentence.index),
                );
                crate::flips::occurrence_value(occurrence, rules.get(&key).copied(), &incomplete)
            })
            .collect::<Vec<_>>();
        let unreached = crate::flips::unreached(&occurrences);
        let mut item = crate::flips::item_value(entry, occurrences);
        match &entry.judged {
            Judged::Refused {
                reason,
                next,
                detail,
            } => {
                item["status"] = json!(crate::flips::REFUSED);
                item["judge"] = json!("front-end");
                item["reason"] = json!(reason);
                item["next"] = json!(next);
                item["detail"] = json!(detail);
                refused_count += 1;
            }
            Judged::Admitted { .. } => {
                let (mutation, resolution) = resolved_admitted
                    .remove(&entry_index)
                    .expect("every admitted flip was resolved");
                match &resolution {
                    Err(invalid) => {
                        item["status"] = json!(crate::flips::REFUSED);
                        item["kink_status"] = json!(invalid.reason.status());
                        item["judge"] = json!("kink-flow");
                        item["reason"] = json!(invalid.reason.as_str());
                        item["detail"] = json!(invalid.detail);
                        refused_count += 1;
                    }
                    Ok(resolved) => {
                        item["digest"] = json!(resolved.digest.to_string());
                        if unreached {
                            item["status"] = json!(crate::flips::UNREACHED);
                            unreached_count += 1;
                        } else {
                            runs.push((items.len(), mutation, resolution));
                        }
                    }
                }
            }
        }
        items.push(item);
    }
    say(
        context.progress,
        Line::CoverageFlipsStart {
            to_run: runs.len(),
            unreached: unreached_count,
            refused: refused_count,
        },
    );
    // A flip decided before any run (refused or unreached) keeps no killer: its recorded one,
    // if any, was not run (`killer_change` `not-run`, as a run's row decided before any run).
    for item in &mut items {
        if let Some(killer) = item["id"].as_str().and_then(|id| context.recorded.get(id)) {
            item["recorded_killer"] = json!(killer);
            item["killer_change"] = json!("not-run");
        }
    }
    let selected = runs
        .iter()
        .map(|(_, mutation, resolution)| (mutation, resolution))
        .collect::<Vec<_>>();
    let searched = crate::search::search_derived(context, &selected);
    let mut rows = searched.rows.iter();
    for (index, mutation, _) in &runs {
        let item = &mut items[*index];
        match rows.next() {
            Some(row) => crate::flips::fill_from_row(item, row),
            None => {
                item["status"] = json!(crate::flips::UNKNOWN);
                item["reason"] = json!("not-run");
                item["detail"] = json!(format!(
                    "the search stopped at a corpus error before `{}` ran",
                    mutation.id
                ));
            }
        }
    }
    if let Some(mismatches) = document["mismatches"].as_array_mut() {
        mismatches.extend(searched.mismatches.iter().cloned());
    }
    let live_runs = items
        .iter()
        .filter_map(|item| item["live_runs"].as_u64())
        .sum::<u64>();
    let family = json!({
        "tier": 2,
        "run": true,
        "obligations": list.entries.len(),
        "reason": null,
        "none": list.none,
        "items": items,
        "not_generated": list.not_generated,
        "search": {
            "outcome_cache": searched.outcome_cache,
            "live_runs": live_runs,
            "stopped": searched.stopped,
        },
    });
    (family, searched.ok)
}

/// The spellings of a rule's label a deep family's `label:` scope reads: as written, and without
/// the `<module>.` the compile puts before it; none where it has no label.
fn labels_of<'s>(at: &SentenceRef, sentence: &'s Sentence) -> Vec<&'s str> {
    let label = sentence.attributes().string(AttributeKey::Label);
    label
        .into_iter()
        .chain(label.and_then(|label| {
            label
                .strip_prefix(at.module.as_str())
                .and_then(|rest| rest.strip_prefix('.'))
        }))
        .collect()
}

/// The names a derived coverage document gives its rules by sentence and its productions by
/// symbol, as a deep item's id spells them (`window:<rule>,...`, `path:<production>/...`): a
/// rule's id without `rule:`, a production's without `syntax:` (an equation window's equations
/// are named as rules: `equation-window:<equation>,<equation>`).
fn deep_names(document: &Value) -> (BTreeMap<SentenceRef, String>, BTreeMap<String, String>) {
    let items = |family: &str| {
        document["families"][family]["items"]
            .as_array()
            .map_or(&[][..], Vec::as_slice)
    };
    let rules = items("rules")
        .iter()
        .filter(|rule| rule["kind"] == RULE)
        .filter_map(|rule| {
            let id = rule["id"].as_str()?;
            Some((
                at_of(rule)?,
                id.strip_prefix("rule:").unwrap_or(id).to_owned(),
            ))
        })
        .collect();
    let productions = items("syntax")
        .iter()
        .filter(|item| item["kind"] == PRODUCTION)
        .filter_map(|item| {
            let id = item["id"].as_str()?;
            Some((
                item["symbol"].as_str()?.to_owned(),
                id.strip_prefix("syntax:").unwrap_or(id).to_owned(),
            ))
        })
        .collect();
    (rules, productions)
}

/// The document's `settings`: the tiers computed (tier 2 where the flips run), the depth
/// computed (`--depth`, else `[coverage] depth`), `[coverage]`'s other values, and whether the
/// manifest declared them (`source`). An invariant's `identity`, what its checks are about once
/// resolved (the definition, the symbol and the cell paths), is null here: [`coverage_front`]
/// sets it once the front end resolved the invariant.
fn settings(
    manifest: &FlowManifest,
    asked: Option<NonZeroU64>,
    parser_productions: bool,
    flips: bool,
) -> Value {
    let section = &manifest.coverage;
    let depth = asked.unwrap_or(section.depth);
    let mut settings = json!({
        "tiers": if flips { json!([1, 2]) } else { json!([1]) },
        "depth": depth.get(),
        // FB45-KINK: the work budget of the flips' mutant runs, which the lock names.
        "work_factor": manifest.budget.work_factor,
        "mcdc": section.mcdc.value(),
        "max_obligations": section.max_obligations.get(),
        "invariants": section
            .invariants
            .iter()
            .map(|invariant| {
                json!({
                    "name": invariant.name,
                    "function": invariant.function,
                    "cells": invariant.cells,
                    "identity": null,
                })
            })
            .collect::<Vec<_>>(),
        "waivers": section
            .argued
            .iter()
            .map(|waiver| {
                json!({
                    "check": "obligation",
                    "item": waiver.item,
                    "cites": waiver.cites,
                    "reason": waiver.argument,
                    "ticket": waiver.ticket,
                    "invariant": waiver.invariant,
                })
            })
            .collect::<Vec<_>>(),
        "source": if section.declared { "manifest" } else { "default" },
    });
    if parser_productions {
        settings["parser_productions"] = json!(true);
    }
    if !section.delegate_packages.is_empty() {
        settings["delegate_packages"] = json!(section.delegate_packages);
    }
    if !section.delegate_modules.is_empty() {
        settings["delegate_modules"] = json!(section.delegate_modules);
    }
    if !section.pending.is_empty() {
        settings["pending"] = json!(
            section
                .pending
                .iter()
                .map(|pending| {
                    json!({
                        "flip": pending.flip,
                        "ticket": pending.ticket,
                        "reason": pending.reason,
                    })
                })
                .collect::<Vec<_>>()
        );
    }
    // Each deep family's own depth, bound and scope, where the manifest sets one apart: without
    // a `[coverage.<family>]` section every deep family is computed at `depth` under
    // `max_obligations`, which say it already.
    // The equation windows are computed at most at depth 2, so a greater `depth` does not say
    // theirs: the families are stated then too.
    let kinds = [
        ("rule_windows", DeepKind::RuleWindows),
        ("syntax_paths", DeepKind::SyntaxPaths),
        ("equation_windows", DeepKind::EquationWindows),
    ];
    if kinds.iter().any(|(_, kind)| {
        section.family(*kind).declared
            || section.computed_depth_of(*kind, asked) != section.depth_of(*kind, asked)
    }) {
        let mut families = Map::new();
        for (name, kind) in kinds {
            families.insert(
                name.into(),
                section.family(kind).value(
                    section.computed_depth_of(kind, asked),
                    section.max_obligations_of(kind),
                ),
            );
        }
        settings["families"] = Value::Object(families);
    }
    settings
}

/// The refusal of `[[waiver]] check = "obligation"` entries that name no item, or `None`.
/// `probe` is the coverage document as the front end annotated it, before the flips run, as
/// [`derive`] derives it, so that the ids are those [`derive`] gives it, and a flip's are the
/// front end's derived list's (`derived`), whatever the tier, so that a manifest valid under
/// tier 2 is valid under tier 1. A waiver no family lists
/// waives nothing: it is a misspelling, or an item the definition no longer has, and either way
/// the reason it carries is about no obligation the document counts. It is refused before any
/// mutant runs (stage `coverage`, reason `waiver-stale`), naming every such waiver.
fn stale_waivers(
    probe: &Value,
    manifest: &FlowManifest,
    derived: Derived<'_>,
) -> Option<AdmissionRefusal> {
    let argued = &manifest.coverage.argued;
    if argued.is_empty() {
        return None;
    }
    let mut listed = BTreeSet::new();
    for family in [
        "rules",
        "requirements",
        "syntax",
        "parser_productions",
        "rule_windows",
        "syntax_paths",
        "equation_windows",
    ] {
        for item in probe["families"][family]["items"]
            .as_array()
            .into_iter()
            .flatten()
        {
            if let Some(id) = item["id"].as_str() {
                listed.insert(id.to_owned());
            }
        }
    }
    listed.extend(derived.ids().map(str::to_owned));
    let no_flips = derived.none_reason();
    let stale = argued
        .iter()
        .filter(|argued| !listed.contains(&argued.item))
        .map(|argued| {
            let mut detail = format!("`{}`: no family lists it", argued.item);
            if let Some(reason) = no_flips.filter(|_| argued.item.starts_with("flip")) {
                detail.push_str(&format!(" ({reason})"));
            }
            detail
        })
        .collect::<Vec<_>>();
    if stale.is_empty() {
        return None;
    }
    Some(AdmissionRefusal {
        stage: "coverage".into(),
        reason: "waiver-stale".into(),
        detail: format!(
            "[[waiver]] check = \"obligation\" names {} that no family lists: {}; a waived item \
             is named by its `id` in the coverage document, so correct the id or remove the \
             waiver",
            if stale.len() == 1 { "an item" } else { "items" },
            stale.join("; ")
        ),
    })
}

/// The refusal of `[[coverage.pending]]` entries that name no derived flip, or `None`. Checked
/// against the front end's derived flip ids (`derived`), whatever the tier, so that a manifest
/// valid under tier 2 is valid under tier 1 and a stale or misspelt flip id is refused before any
/// mutant runs (stage `coverage`, reason `pending-stale`).
fn stale_pending(manifest: &FlowManifest, derived: Derived<'_>) -> Option<AdmissionRefusal> {
    let pending = &manifest.coverage.pending;
    if pending.is_empty() {
        return None;
    }
    let listed: BTreeSet<&str> = derived.ids().collect();
    let no_flips = derived.none_reason();
    let stale = pending
        .iter()
        .filter(|entry| !listed.contains(entry.flip.as_str()))
        .map(|entry| {
            let mut detail = format!("`{}`: no derived flip has this id", entry.flip);
            if let Some(reason) = no_flips {
                detail.push_str(&format!(" ({reason})"));
            }
            detail
        })
        .collect::<Vec<_>>();
    if stale.is_empty() {
        return None;
    }
    Some(AdmissionRefusal {
        stage: "coverage".into(),
        reason: "pending-stale".into(),
        detail: format!(
            "[[coverage.pending]] names {} that the definition does not derive: {}; a pending \
             flip is named by its `id` in the coverage document, so correct the id or remove \
             the [[coverage.pending]] entry",
            if stale.len() == 1 { "a flip" } else { "flips" },
            stale.join("; ")
        ),
    })
}

/// Why each obligation waiver whose citation fails under `[citations] form = "kk"` fails, by its
/// item's id: the cites that are no obligation of the definition, each named. An obligation
/// waiver reasons from the specification's own structure, so what it cites is the obligations its
/// reason rests on: an item of a family of the derived document `probe` that is an obligation
/// (`obligation` not false), or a flip of the front end's derived list (`derived`), whatever the
/// tier, as [`stale_waivers`] reads the ids. A waiver none of whose cites fails is absent.
fn citation_failures(probe: &Value, manifest: &FlowManifest, derived: Derived<'_>) -> Value {
    let mut obligations = BTreeSet::new();
    for family in [
        "rules",
        "requirements",
        "syntax",
        "parser_productions",
        "rule_windows",
        "syntax_paths",
        "equation_windows",
    ] {
        for item in probe["families"][family]["items"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|item| item["obligation"] != false)
        {
            if let Some(id) = item["id"].as_str() {
                obligations.insert(id.to_owned());
            }
        }
    }
    obligations.extend(derived.ids().map(str::to_owned));
    let no_flips = derived.none_reason();
    manifest
        .coverage
        .argued
        .iter()
        .filter_map(|waiver| {
            let failing = waiver
                .cites
                .iter()
                .filter(|cite| !obligations.contains(*cite))
                .map(|cite| match no_flips.filter(|_| cite.starts_with("flip")) {
                    Some(reason) => {
                        format!("`{cite}` is no obligation of the definition ({reason})")
                    }
                    None => format!("`{cite}` is no obligation of the definition"),
                })
                .collect::<Vec<_>>();
            (!failing.is_empty()).then(|| (waiver.item.clone(), json!(failing.join("; "))))
        })
        .collect::<Map<_, _>>()
        .into()
}

/// The refusal of `[[coverage.invariant]]` tables and of the entries that name them, or `None`,
/// once every waiver names an item ([`stale_waivers`]); `probe` is the derived document
/// [`stale_waivers`] reads. It is refused before any mutant runs, at stage `coverage`:
///
/// - Where an entry names an invariant on an item the connection cannot be stated for (reason
///   `waiver-invariant-unsupported`, naming each such entry with what its item is,
///   [`unsupported_kind`]).
/// - Where a table no entry names, apart from those entries, would be checked on no item's
///   behalf (reason `invariant-unused`, naming each such table): it is a misspelt name or a
///   leftover. Under the first reason these tables are named too, since the first refusal's
///   remedy, removing each such entry's `invariant`, leaves them unused: one run names both.
fn invariant_refusal(probe: &Value, manifest: &FlowManifest) -> Option<AdmissionRefusal> {
    let section = &manifest.coverage;
    if section.invariants.is_empty() {
        return None;
    }
    let unsupported = section
        .argued
        .iter()
        .filter(|argued| argued.invariant.is_some())
        .filter_map(|argued| {
            unsupported_kind(probe, &argued.item)
                .map(|kind| (argued, format!("`{}` ({kind})", argued.item)))
        })
        .collect::<Vec<_>>();
    let unused = section
        .invariants
        .iter()
        .filter(|invariant| {
            !section.argued.iter().any(|argued| {
                argued.invariant.as_ref() == Some(&invariant.name)
                    && !unsupported
                        .iter()
                        .any(|(entry, _)| std::ptr::eq(*entry, argued))
            })
        })
        .map(|invariant| format!("`{}`", invariant.name))
        .collect::<Vec<_>>();
    let unused_text = |what: &str| {
        format!(
            "[[coverage.invariant]] declares {} no{what} [[waiver]] check = \"obligation\" \
             names: {}; name it in the `invariant` of the waivers whose reason rests on it, or \
             remove the table",
            if unused.len() == 1 {
                "an invariant"
            } else {
                "invariants"
            },
            unused.join(", ")
        )
    };
    let (reason, detail) = if !unsupported.is_empty() {
        let mut detail = format!(
            "[[waiver]] check = \"obligation\" names an invariant for {}: {}; an invariant is \
             read at a rewrite rule's left-hand side, so it supports only the `rule:` items and \
             the held, refuted and node requirements of rewrite rules: remove the waiver's \
             `invariant`",
            if unsupported.len() == 1 {
                "an item it cannot support"
            } else {
                "items it cannot support"
            },
            unsupported
                .iter()
                .map(|(_, named)| named.as_str())
                .collect::<Vec<_>>()
                .join("; ")
        );
        if !unused.is_empty() {
            detail.push_str("; then ");
            detail.push_str(&unused_text(" other"));
        }
        ("waiver-invariant-unsupported", detail)
    } else if !unused.is_empty() {
        ("invariant-unused", unused_text(""))
    } else {
        return None;
    };
    Some(AdmissionRefusal {
        stage: "coverage".into(),
        reason: reason.into(),
        detail,
    })
}

/// What the item `id` of the derived document `probe` is, where an invariant cannot support it,
/// or `None` where it can (module documentation, "Waived obligations"). An invariant is a property
/// of states, and a waiver's reason rests on it through a rewrite rule's left-hand side, a whole
/// configuration whose cells the invariant reads, with the valuation that defines the item: the
/// rule's whole condition, its negation, a node's truth with the truths that reach it, or the
/// left-hand side alone. So it supports a `rule:` item of a rewrite rule and a requirement of one
/// that is held, refuted or a node's truth. It cannot support:
///
/// - a function equation's items (`equation`), whose left-hand side binds the function's
///   arguments, not cells;
/// - a rule that is no obligation of the family (its status: `out-of-scope`, `claim-helper`,
///   `invariant`, `no-coverage-signal`), and a requirement of one;
/// - a unique-cause requirement (`mcdc`), whose obligation is a pair of runs showing one operand's
///   independent effect, not a valuation at one left-hand side;
/// - a syntax item, a rule window, a syntax path or an equation window (its family: `syntax`,
///   `rule_windows`, `syntax_paths`, `equation_windows`), none of which is one left-hand side with a valuation;
/// - a flip (`flip`), which changes the definition, of whose runs an invariant of the baseline
///   says nothing. A listed id no tier-1 family has is a flip's ([`stale_waivers`]).
fn unsupported_kind(probe: &Value, id: &str) -> Option<&'static str> {
    let items = |family: &str| {
        probe["families"][family]["items"]
            .as_array()
            .map_or(&[][..], Vec::as_slice)
    };
    let find = |family: &str, id: &str| items(family).iter().find(|item| item["id"] == id);
    let rule_kind = |rule: &Value| match rule["status"].as_str() {
        Some(OUT_OF_SCOPE) => Some(OUT_OF_SCOPE),
        Some(CLAIM_HELPER) => Some(CLAIM_HELPER),
        Some(INVARIANT) => Some(INVARIANT),
        Some(DECLARED_END) => Some(DECLARED_END),
        Some(DELEGATED_DEPENDENCY) => Some(DELEGATED_DEPENDENCY),
        Some(NO_COVERAGE_SIGNAL) => Some(NO_COVERAGE_SIGNAL),
        _ if rule["rewrite"] == true => None,
        _ => Some("equation"),
    };
    if let Some(rule) = find("rules", id) {
        return rule_kind(rule);
    }
    if let Some(requirement) = find("requirements", id) {
        if requirement["level"] == MCDC {
            return Some(MCDC);
        }
        return match requirement["rule"]
            .as_str()
            .and_then(|rule| find("rules", rule))
        {
            Some(rule) => rule_kind(rule),
            None => Some("requirements"),
        };
    }
    for family in [
        "syntax",
        "parser_productions",
        "rule_windows",
        "syntax_paths",
        "equation_windows",
    ] {
        if find(family, id).is_some() {
            return Some(family);
        }
    }
    Some("flip")
}

/// The refusal of `[coverage] mcdc` names that select no rule, or `None`. A name selects a rule
/// when it is the name the document's ids give a rule whose condition states requirements
/// ([`derive`]): a name that is a misspelling, a rule the definition no longer has, or a rule
/// with no authored condition asks for obligations no condition has, and a document that
/// silently left them out would read as if the author's selection had none open. It is refused
/// before any mutant runs (stage `coverage`, reason `mcdc-stale`), naming every such name.
fn stale_mcdc_derived(probe: &Value, manifest: &FlowManifest) -> Option<AdmissionRefusal> {
    let crate::manifest::Mcdc::Rules(names) = &manifest.coverage.mcdc else {
        return None;
    };
    if names.is_empty() {
        return None;
    }
    let selected = probe["families"]["requirements"]["mcdc"]["rules"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect::<BTreeSet<_>>();
    let stale = names
        .iter()
        .filter(|name| !selected.contains(format!("rule:{name}").as_str()))
        .map(|name| format!("`{name}`"))
        .collect::<Vec<_>>();
    if stale.is_empty() {
        return None;
    }
    Some(AdmissionRefusal {
        stage: "coverage".into(),
        reason: "mcdc-stale".into(),
        detail: format!(
            "[coverage] mcdc names {} that no rule whose condition states requirements has: {}; \
             a rule is named as its id `rule:<name>` in the coverage document spells it, so \
             correct the name or remove it",
            if stale.len() == 1 { "a rule" } else { "rules" },
            listed(&stale)
        ),
    })
}

/// The left-hand side of a rule as K text, a pattern `query` and `fuzz --pattern` take
/// (README, "PATTERNS.toml"): the text of its body as written, each rewrite replaced by the text
/// of its left side, without its `requires`, and each variable written without a sort given the
/// sort the rule's parse inferred for it. A pattern denotes the configurations its left side
/// matches and refuses a variable that occurs only on a rewrite's right side, so the right sides
/// are left out; the sorts keep what the right side and the condition told the parse about the
/// variables, so the pattern matches what the rule's left-hand side matches. `text` is the
/// rule's text in its file's K view, starting at byte `start` of that view, which the spans of
/// the rule's terms index. `None` where a term the text needs has no span inside the rule's text.
fn left_side_text(sentence: &Sentence, text: &str, start: usize) -> Option<String> {
    use k_rust::kast::TermSpan;
    use std::ops::Range;
    type Edits = Vec<(Range<usize>, String)>;
    let slice = |range: Range<usize>| -> Option<&str> {
        text.get(range.start.checked_sub(start)?..range.end.checked_sub(start)?)
    };
    // A term's span: its annotation's, or, for a cast the parse inserted (which has none), its
    // variable's.
    fn span(term: &Term) -> Option<TermSpan> {
        match term {
            Term::Annotated { term, metadata } => metadata.span.or_else(|| span(term)),
            Term::Apply { label, arguments } if label.semantic_cast_sort().is_some() => {
                match arguments.as_slice() {
                    [argument] => span(argument),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    // `range` of the text with `edits` (sorted, disjoint, inside it) applied.
    let apply = |range: Range<usize>, mut edits: Edits| -> Option<String> {
        edits.sort_by_key(|(at, _)| at.start);
        let mut out = String::new();
        let mut at = range.start;
        for (edited, replacement) in edits {
            if edited.start < at || edited.end > range.end {
                return None;
            }
            out.push_str(slice(at..edited.start)?);
            out.push_str(&replacement);
            at = edited.end;
        }
        out.push_str(slice(at..range.end)?);
        Some(out)
    };
    // The edits of `term`, `around` the span of the annotation directly around it.
    fn edits<'t>(
        term: &Term,
        around: Option<TermSpan>,
        apply: &dyn Fn(Range<usize>, Edits) -> Option<String>,
        slice: &dyn Fn(Range<usize>) -> Option<&'t str>,
        found: &mut Edits,
    ) -> Option<()> {
        match term {
            Term::Annotated { term, metadata } => {
                edits(term, metadata.span.or(around), apply, slice, found)
            }
            Term::Rewrite { left, .. } => {
                // A span ends after the layout that follows it: the rewrite's is kept, after the
                // left side's text.
                let whole = around?;
                let left_span = span(left)?;
                let mut inner = Vec::new();
                edits(left, None, apply, slice, &mut inner)?;
                let rendered = apply(left_span.start..left_span.end, inner)?;
                let written = slice(whole.start..whole.end)?;
                let layout = &written[written.trim_end().len()..];
                found.push((
                    whole.start..whole.end,
                    format!("{}{layout}", rendered.trim_end()),
                ));
                Some(())
            }
            Term::Variable {
                name,
                sort: Some(sort),
            } => {
                if let Some(at) = around {
                    let written = slice(at.start..at.end)?;
                    if written.trim_end() == name {
                        let end = at.start + written.trim_end().len();
                        found.push((end..end, format!(":{sort}")));
                    }
                }
                Some(())
            }
            // The parse states a variable's inferred sort as a cast around it.
            Term::Apply { label, arguments }
                if label.semantic_cast_sort().is_some()
                    && matches!(
                        arguments.as_slice(),
                        [argument] if matches!(argument.unannotated(), Term::Variable { .. })
                    ) =>
            {
                let (Some(sort), [argument]) = (label.semantic_cast_sort(), arguments.as_slice())
                else {
                    return Some(());
                };
                // A cast the parse inserted has no span of its own; its variable has.
                let Some(at) = around.or_else(|| span(argument)) else {
                    return Some(());
                };
                let Term::Variable { name, .. } = argument.unannotated() else {
                    return Some(());
                };
                let written = slice(at.start..at.end)?;
                if written.trim_end() == name {
                    let end = at.start + written.trim_end().len();
                    found.push((end..end, format!(":{sort}")));
                }
                Some(())
            }
            Term::As { pattern, alias } => {
                edits(pattern, None, apply, slice, found)?;
                edits(alias, None, apply, slice, found)
            }
            Term::Apply { arguments, .. } | Term::Sequence(arguments) => arguments
                .iter()
                .try_for_each(|argument| edits(argument, None, apply, slice, found)),
            Term::InjectedLabel(_) | Term::Variable { .. } | Term::Token { .. } => Some(()),
        }
    }
    let Sentence::Rule { body, .. } = sentence else {
        return None;
    };
    let whole = span(body)?;
    let mut found = Vec::new();
    edits(body, None, &apply, &slice, &mut found)?;
    let pattern = apply(whole.start..whole.end, found)?;
    let pattern = pattern.trim();
    (!pattern.is_empty()).then(|| pattern.to_owned())
}

/// The cells of a definition's configuration, as far as a rule's left-hand side as a pattern
/// needs them ([`rule_pattern`]): every cell's label, and the main cell's tokens.
struct Cells {
    labels: BTreeSet<String>,
    /// The main cell's opening and closing tokens, where the configuration has exactly one.
    main: Option<(String, String)>,
}

impl Cells {
    fn of(definition: &k_rust::definition::Definition) -> Self {
        use k_rust::definition::ProductionItem;
        let mut labels = BTreeSet::new();
        let mut mains = BTreeSet::new();
        for module in &definition.modules {
            for sentence in &module.local_sentences {
                let Sentence::Production {
                    label: Some(label),
                    items,
                    attributes,
                    ..
                } = &**sentence
                else {
                    continue;
                };
                if !attributes.has(AttributeKey::Cell) {
                    continue;
                }
                labels.insert(label.name.clone());
                if attributes.has(AttributeKey::Maincell) {
                    let terminals = items
                        .iter()
                        .filter_map(|item| match item {
                            ProductionItem::Terminal(token) => Some(token.clone()),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    if let [open, close] = terminals.as_slice() {
                        mains.insert((open.clone(), close.clone()));
                    }
                }
            }
        }
        let main = (mains.len() == 1)
            .then(|| mains.into_iter().next())
            .flatten();
        Self { labels, main }
    }

    /// The items of a body as the configuration's cells read it: the operands of the internal
    /// joins of cells, else the body.
    fn items(term: &Term) -> Vec<&Term> {
        match term.unannotated() {
            Term::Apply { label, arguments } if label.is(k_rust::kast::InternalLabel::Cells) => {
                arguments.iter().flat_map(Self::items).collect()
            }
            _ => vec![term],
        }
    }

    fn cell(&self, term: &Term) -> bool {
        matches!(term.unannotated(), Term::Apply { label, .. } if self.labels.contains(&label.name))
    }

    /// Whether the compile places the body of `sentence`, a rewrite rule, in the main cell: a
    /// rule that is not macro-like, `anywhere` or a simplification, whose body is one item that
    /// is not a cell and, for a rewrite, whose sides hold no cell. Its left-hand side then
    /// matches at the head of the main cell's contents.
    fn wrapped(&self, sentence: &Sentence) -> bool {
        let Sentence::Rule {
            body, attributes, ..
        } = sentence
        else {
            return false;
        };
        if attributes.has_any(&AttributeKey::MACRO_LIKE)
            || attributes.has(AttributeKey::Anywhere)
            || attributes.has(AttributeKey::Simplification)
        {
            return false;
        }
        match Self::items(body).as_slice() {
            [item] if !self.cell(item) => match item.unannotated() {
                Term::Rewrite { left, right } => Self::items(left)
                    .into_iter()
                    .chain(Self::items(right))
                    .all(|term| !self.cell(term)),
                _ => true,
            },
            _ => false,
        }
    }
}

/// A rewrite rule's left-hand side as a pattern ([`left_side_text`]), placed at the head of the
/// main cell where the compile places the rule there ([`Cells::wrapped`]), since a pattern's cells
/// are completed but a pattern with none is not placed in one. `None` where the text cannot be
/// read, or the rule is placed in a main cell the configuration does not single out.
fn rule_pattern(sentence: &Sentence, text: &str, start: usize, cells: &Cells) -> Option<String> {
    let left = left_side_text(sentence, text, start)?;
    if cells.wrapped(sentence) {
        let (open, close) = cells.main.as_ref()?;
        Some(format!("{open} {left} ...{close}"))
    } else {
        Some(left)
    }
}

/// Every authored rule of the specification, in sentence order, as the rules family's items
/// before [`derive`]: its position ([`sentence_value`]), its status, the comparable programs
/// whose coverage matches it (`matched_by`: k-rust `matched`, and the programs whose run entered
/// its condition, [`crate::guards::entered_sentences`], so that a function equation is matched
/// wherever an application's arguments matched its left-hand side and its group decided,
/// whatever the order in which the equations of the group were tried) and fires it (`fired_by`:
/// for a rewrite rule k-rust `committed`, some path of the run takes the rule's step; for an
/// equation k-rust `applied`, an instance gave a result), whether it compiles to a rewrite rule
/// (`rewrite`), the programs that are not comparable and match or fire it (`uncounted`), the
/// outcomes of its guard ([`crate::guards::row_guard`]), and, for an `unmatched` rewrite rule,
/// its left-hand side as a pattern (`pattern`, [`left_side_text`]; `null` otherwise).
///
/// The statuses partition the rules with the precedence [`OUT_OF_SCOPE`],
/// [`NO_COVERAGE_SIGNAL`], [`CLAIM_HELPER`], [`INVARIANT`], [`FIRED`], [`MATCHED`],
/// [`UNMATCHED`]; firing implies matching. The first four are the scope every family shares
/// ([`scope::Scope`]), so they are read from the definition, the front end's marks and the
/// manifest's `[[coverage.invariant]]` tables alone: a claim helper
/// (`FlowManifest::claim_helpers`), an equation of a function only claims apply, and an
/// equation of a function only the invariants reach, are no obligations whatever the programs
/// did, and one a typed input applied keeps the programs that matched and fired it as
/// information. No program text reaches a function nothing applies either, but such a sentence
/// stays `unmatched`, since neither a run, a claim nor an invariant accounts for it.
///
/// Each such item has `kind` [`RULE`]; each `strict` or `seqstrict` production and each
/// `context` gives its heating items ([`HEATING`], [`heating_item`]) at its own place in that
/// order.
fn rule_items(
    spec: &crate::admit::AdmittedSpec,
    manifest: &FlowManifest,
    scope: &scope::Scope<'_>,
    rows: &[ProgramRow],
) -> Vec<Value> {
    type Lists<'p> = BTreeMap<(String, u64), Vec<&'p str>>;
    let mut lists: [Lists<'_>; 4] = Default::default();
    let mut comparable = Vec::new();
    let mut others = Vec::new();
    for (program, row) in manifest.programs.iter().zip(rows) {
        let Some(record) = &row.record else {
            continue;
        };
        let counted = row.covers();
        if counted {
            comparable.push((program.id.as_str(), record));
        } else {
            others.push((program.id.as_str(), record));
        }
        let offset = if counted { 0 } else { 2 };
        for (key, slot) in [("sentences", offset), ("fired_sentences", offset + 1)] {
            for sentence in record["coverage"][key].as_array().into_iter().flatten() {
                if let (Some(module), Some(index)) =
                    (sentence["module"].as_str(), sentence["index"].as_u64())
                {
                    lists[slot]
                        .entry((module.to_owned(), index))
                        .or_default()
                        .push(&program.id);
                }
            }
        }
        // A sentence whose condition the run entered was matched, also where the run did not
        // try it (`guards::entered_sentences`).
        for (module, index) in crate::guards::entered_sentences(record) {
            let programs = lists[offset].entry((module.to_owned(), index)).or_default();
            if !programs.contains(&program.id.as_str()) {
                programs.push(&program.id);
            }
        }
    }
    let [matched, fired, others_matched, others_fired] = lists;
    // The heating and cooling rules each program matched and fired, by id.
    let mut by_id: [BTreeMap<&str, Vec<&str>>; 4] = Default::default();
    for (program, row) in manifest.programs.iter().zip(rows) {
        let Some(record) = &row.record else {
            continue;
        };
        let offset = if row.covers() { 0 } else { 2 };
        for (key, slot) in [("matched", offset), ("fired", offset + 1)] {
            for id in record["coverage"]["strictness"][key]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
            {
                by_id[slot].entry(id).or_default().push(&program.id);
            }
        }
    }
    let guards = crate::guards::SentenceGuards::of(comparable.iter().copied());
    let other_guards = crate::guards::SentenceGuards::of(others.iter().copied());
    let printer = EndReader::of(&spec.compiled);
    let rewrites = crate::fuzz::rewrite_ids(&spec.compiled);
    let authors = kink_native::coverage::RuleAuthors::of(&spec.compiled);
    let mut strictness = BTreeMap::<SentenceRef, Vec<kink_native::coverage::StrictnessRule>>::new();
    for rule in kink_native::coverage::strictness_rules(&spec.compiled, &authors) {
        strictness
            .entry(rule.source.at().clone())
            .or_default()
            .push(rule);
    }
    let texts = crate::mutation::rule_texts(manifest, &spec.loaded)
        .into_iter()
        .filter_map(|rule| Some(((rule.at.module, rule.at.index), (rule.text?, rule.start?))))
        .collect::<BTreeMap<_, _>>();
    let cells = Cells::of(spec.loaded.baseline.definition());
    let mut items = Vec::new();
    for (at, sentence) in spec.loaded.baseline.authored_sentences() {
        let Sentence::Rule { requires, .. } = sentence else {
            for rule in strictness.get(&at).into_iter().flatten() {
                items.push(heating_item(spec, scope, sentence, rule, &by_id));
            }
            continue;
        };
        let mut value = sentence_value(spec, &at);
        value["kind"] = json!(RULE);
        let key = (at.module.clone(), u64::from(at.index));
        let list = |lists: &Lists<'_>| -> Vec<String> {
            lists
                .get(&key)
                .into_iter()
                .flatten()
                .map(|program| (*program).to_owned())
                .collect()
        };
        let (programs, firing) = (list(&matched), list(&fired));
        let excluded = scope.excludes(&at, sentence);
        let status = if let Some(excluded) = excluded {
            excluded.status()
        } else if !firing.is_empty() {
            FIRED
        } else if !programs.is_empty() {
            MATCHED
        } else {
            UNMATCHED
        };
        value["status"] = json!(status);
        value["matched_by"] = json!(programs);
        value["fired_by"] = json!(firing);
        let rewrite = authors.ids_of(&at).any(|id| rewrites.contains(id));
        value["rewrite"] = json!(rewrite);
        value["pattern"] = json!(
            (rewrite && status == UNMATCHED)
                .then(|| texts.get(&(at.module.clone(), at.index)))
                .flatten()
                .and_then(|(text, start)| rule_pattern(sentence, text, *start, &cells))
        );
        value["uncounted"] = json!({
            "matched_by": list(&others_matched),
            "fired_by": list(&others_fired),
        });
        if !crate::guards::unconditional(requires) && matches!(status, FIRED | MATCHED | UNMATCHED)
        {
            let at_ref = SentenceRef {
                module: at.module.clone(),
                index: at.index,
            };
            let skeletons = match &spec.guard_skeletons {
                Ok(skeletons) => match skeletons.unreadable.get(&at_ref) {
                    Some(reason) => Err(reason.as_str()),
                    None => Ok(skeletons
                        .by_sentence
                        .get(&at_ref)
                        .map(|skeletons| crate::guards::skeleton_values(skeletons))
                        .unwrap_or_default()),
                },
                Err(reason) => Err(reason.as_str()),
            };
            value["guard"] = crate::guards::row_guard(
                guards.get(&key),
                other_guards.get(&key),
                skeletons.as_deref().map_err(|reason| *reason),
                &printer,
                !manifest.coverage.mcdc.is_off(),
            );
        }
        if let Some(excluded) = excluded {
            value["reason"] = json!(excluded.reason());
        }
        items.push(value);
    }
    items
}

/// The `kind` of a rules item that is an authored rewrite rule or function equation.
pub const RULE: &str = "rule";
/// The `kind` of a rules item that is a heating rule the compile generated from a `strict` or
/// `seqstrict` production or a `context` ([`heating_item`]).
pub const HEATING: &str = "heating";

/// The rules item of one heating rule (kind [`HEATING`]) the compile generated from the
/// authored `sentence`, a `strict` or `seqstrict` production or a `context`
/// (kink-native `strictness_rules`), its programs read from `by_id`, the programs that matched
/// and fired each heating or cooling rule by id (comparable, then not).
///
/// A context, one per argument position a production's attribute names (and per context alias it
/// uses), or a `context` sentence, says: evaluate the subterm at the hole before the construct
/// around it. The compile states it as two steps: heating moves the subterm to the front of the
/// computation while it is not a result, and cooling plugs the result back. The obligation is the
/// heating rule: it fires exactly where a run put a term that is not a result at the position,
/// the one situation the attribute governs, so a corpus whose runs never heat a position cannot
/// tell the definition from one without that position's strictness, while one that heats it
/// evaluates the position as the attribute says. Cooling follows from heating wherever the
/// subterm's evaluation reaches a result; where it does not, the step after it (the authored rule
/// that reads the result) is an open item of its own, so the cooling rule is shown with its
/// programs (`heating.cool`) and is not counted. The status is the heating rule's, as an authored
/// rule's is its own: [`FIRED`] where some comparable program's run took the step, [`MATCHED`]
/// where some matched its left-hand side with a result at the position (the condition, which is
/// that the subterm is no result, and for `seqstrict` that the positions before it are results,
/// never held), [`UNMATCHED`] otherwise, and [`NO_COVERAGE_SIGNAL`] where k-rust's coverage
/// cannot name it.
///
/// The item stands at the authored sentence (its `module`, `index`, `label`, `file` and lines),
/// with `heating = {attribute, production, position, alias, heat: {axiom, label}, cool: {axiom,
/// label, matched_by, fired_by, uncounted}}`: `attribute` is `strict`, `seqstrict` or `context`,
/// `production` the production's K label and `position` the 1-based argument position (both
/// `null` for a `context`, and `position` `null` where the compile's label does not name one),
/// `alias` the context alias sentence (`null` for the default one), and `cool` `null` where no
/// cooling rule pairs with the heating rule.
fn heating_item(
    spec: &crate::admit::AdmittedSpec,
    scope: &scope::Scope<'_>,
    sentence: &Sentence,
    rule: &kink_native::coverage::StrictnessRule,
    by_id: &[BTreeMap<&str, Vec<&str>>; 4],
) -> Value {
    use kink_native::coverage::StrictnessSource;
    let list = |slot: usize, id: &str| -> Vec<String> {
        by_id[slot]
            .get(id)
            .into_iter()
            .flatten()
            .map(|program| (*program).to_owned())
            .collect()
    };
    let at = rule.source.at();
    let mut value = sentence_value(spec, at);
    let (attribute, production, position, alias) = match &rule.source {
        StrictnessSource::Production {
            sequential,
            position,
            alias,
            ..
        } => (
            if *sequential { "seqstrict" } else { "strict" },
            match sentence {
                Sentence::Production {
                    label: Some(label), ..
                } => json!(label.name),
                _ => Value::Null,
            },
            json!(position),
            alias
                .as_ref()
                .map_or(Value::Null, |alias| sentence_value(spec, alias)),
        ),
        StrictnessSource::Context { .. } => ("context", Value::Null, Value::Null, Value::Null),
    };
    let (programs, firing) = (list(0, &rule.heat), list(1, &rule.heat));
    let excluded = if !rule.signal {
        None
    } else {
        scope.excludes(at, sentence)
    };
    let status = if !rule.signal {
        NO_COVERAGE_SIGNAL
    } else if let Some(excluded) = excluded {
        excluded.status()
    } else if !firing.is_empty() {
        FIRED
    } else if !programs.is_empty() {
        MATCHED
    } else {
        UNMATCHED
    };
    value["kind"] = json!(HEATING);
    value["heating"] = json!({
        "attribute": attribute,
        "production": production,
        "position": position,
        "alias": alias,
        "heat": {"axiom": rule.heat, "label": rule.heat_label},
        "cool": rule.cool.as_ref().map(|cool| json!({
            "axiom": cool,
            "label": rule.cool_label,
            "matched_by": list(0, cool),
            "fired_by": list(1, cool),
            "uncounted": {"matched_by": list(2, cool), "fired_by": list(3, cool)},
        })),
    });
    value["status"] = json!(status);
    value["matched_by"] = json!(programs);
    value["fired_by"] = json!(firing);
    value["rewrite"] = json!(true);
    value["pattern"] = Value::Null;
    value["uncounted"] = json!({
        "matched_by": list(2, &rule.heat),
        "fired_by": list(3, &rule.heat),
    });
    if status == NO_COVERAGE_SIGNAL {
        value["reason"] = json!(
            "the heating rule is an smt-lemma or non-executable axiom, which k-rust's run \
             coverage has no recording site for"
        );
    } else if let Some(excluded) = excluded {
        value["reason"] = json!(excluded.reason());
    }
    value
}

/// The status of a production some comparable program's fired instance touched.
pub const REACHED: &str = "reached";
/// The status of a production no comparable program's fired instance touched.
pub const UNREACHED: &str = "unreached";
/// The `kind` of a syntax item kink-flow builds: a production of an authored sort.
pub const PRODUCTION: &str = "production";
/// The `kind` of a syntax item a front end adds ([`derive`]): a value of a template's field.
pub const FIELD_VALUE: &str = "field-value";

/// The ways a fired instance touches a production, in the order the items list them: at a
/// non-variable position of its left-hand side, as the head of a value one of its left-hand
/// side's variables bound, and at a non-variable position of its right-hand side.
const TOUCHES: [&str; 3] = ["inspected_by", "operand_of", "built_by"];

/// One production of the syntax family's universe ([`productions`]).
struct UniverseProduction {
    at: SentenceRef,
    sort: String,
    /// The production's K label.
    label: String,
    /// The symbol a term built by it applies, by KORE name.
    symbol: String,
    /// The production as K writes it: `Sort ::= items`.
    text: String,
}

/// The sorts the specification itself declares (kink-flow's reading, without a front end's
/// [`crate::manifest::SyntaxSelection`]): every sort a syntax sentence with a source position
/// declares or gives a production, except those a library sentence (one whose source is the
/// compiler's builtin catalogue) declares or gives one. A library sort's meaning is the library's;
/// a production an author adds to it extends a sort the author did not define.
fn own_sorts(spec: &crate::admit::AdmittedSpec) -> BTreeSet<String> {
    let prefixes = &spec.compiled.compile_options().builtin_source_prefixes;
    let mut own = BTreeSet::new();
    let mut library = BTreeSet::new();
    for module in &spec.loaded.baseline.definition().modules {
        for sentence in &module.local_sentences {
            let (Sentence::SyntaxSort { sort, .. } | Sentence::Production { sort, .. }) =
                &**sentence
            else {
                continue;
            };
            let attributes = sentence.attributes();
            if attributes
                .source()
                .is_some_and(|source| prefixes.iter().any(|prefix| source.starts_with(prefix)))
            {
                library.insert(sort.name.clone());
            } else if attributes.location().is_some() {
                own.insert(sort.name.clone());
            }
        }
    }
    own.retain(|sort| !library.contains(sort));
    own
}

/// The syntax family's universe, a function of the definition and the front end's selection:
/// each production of an authored sort (the front end's [`crate::manifest::SyntaxSelection`]
/// sorts, else [`own_sorts`]) that builds a term with a constructor of the compiled definition
/// (`facts.constructors`), in sentence order. A function, a token, a bracket, a subsort, a macro
/// and a cell build no constructor application of their own sort, so none is an obligation:
/// a function's application is evaluated away, a token is a domain value, a bracket and a
/// subsort are erased, and a cell is the configuration's, not the author's syntax. Two
/// declarations of one label (a production two modules both declare) build terms of one
/// symbol, so they are one production, listed at its first declaration.
fn productions(
    spec: &crate::admit::AdmittedSpec,
    manifest: &FlowManifest,
    facts: &kink_native::coverage::SyntaxFacts,
) -> Vec<UniverseProduction> {
    use k_rust::definition::ProductionItem;
    let sorts = manifest
        .syntax
        .as_ref()
        .map_or_else(|| own_sorts(spec), |selection| selection.sorts.clone());
    let mut universe = Vec::new();
    for module in &spec.loaded.baseline.definition().modules {
        if manifest.is_delegated_module(&module.name) {
            continue;
        }
        for (index, sentence) in module.local_sentences.iter().enumerate() {
            let Sentence::Production {
                label: Some(label),
                sort,
                items,
                attributes,
                ..
            } = &**sentence
            else {
                continue;
            };
            if !sorts.contains(&sort.name)
                || attributes.has(AttributeKey::Cell)
                || manifest
                    .syntax
                    .as_ref()
                    .is_some_and(|selection| selection.excluded_productions.contains(&label.name))
            {
                continue;
            }
            let symbol = k_rust::kast::identifier::encode_label(&label.name);
            if !facts.constructors.contains(&symbol)
                || universe
                    .iter()
                    .any(|production: &UniverseProduction| production.symbol == symbol)
            {
                continue;
            }
            let Ok(index) = u32::try_from(index) else {
                continue;
            };
            let written = items
                .iter()
                .map(|item| match item {
                    ProductionItem::Terminal(token) => format!("{token:?}"),
                    ProductionItem::NonTerminal { sort, .. } => sort.to_string(),
                    ProductionItem::RegexTerminal { regex } => format!("r{regex:?}"),
                })
                .collect::<Vec<_>>();
            universe.push(UniverseProduction {
                at: SentenceRef::new(module.name.clone(), index),
                sort: sort.name.clone(),
                label: label.name.clone(),
                symbol,
                text: format!("{sort} ::= {}", written.join(" ")),
            });
        }
    }
    universe
}

/// The bindings every baseline run of the command records (kink-native
/// `ResultRun::bindings`): the symbols of the syntax family's productions ([`productions`]),
/// recorded where one is the head of an operand of a fired instance, and the front end's template
/// binders. kink-flow's own reading selects no binder: a K sentence has no notion of a template's
/// field, so the field values of the syntax family are a front end's to add ([`derive`]). The
/// collection names no depth: the run's tables carry the command's (kink-native
/// `DefinitionTables::with_depth`), which a run at a depth above 1 sends with it, so that the
/// bindings also record the syntax paths through these symbols.
#[must_use]
pub fn binding_collection(
    spec: &crate::admit::AdmittedSpec,
    manifest: &FlowManifest,
) -> kink_native::execution::BindingCollection {
    let symbols = spec
        .syntax
        .as_ref()
        .map(|facts| {
            productions(spec, manifest, facts)
                .into_iter()
                .map(|production| production.symbol)
                .collect::<BTreeSet<_>>()
        })
        .unwrap_or_default();
    kink_native::execution::BindingCollection {
        symbols: symbols.into_iter().collect(),
        binders: manifest
            .syntax
            .iter()
            .flat_map(|selection| &selection.binders)
            .map(
                |(axiom, variable, cap)| kink_native::execution::BinderSelection {
                    axiom: axiom.clone(),
                    variable: variable.clone(),
                    cap: *cap,
                },
            )
            .collect(),
        depth: None,
    }
}

/// A sentence position of a record or a document, `{module, index}`.
fn at_of(value: &Value) -> Option<SentenceRef> {
    Some(SentenceRef::new(
        value["module"].as_str()?.to_owned(),
        u32::try_from(value["index"].as_u64()?).ok()?,
    ))
}

/// The syntax family before [`derive`] (module documentation, "Syntax"): its production items in
/// sentence order and the values the front end's template binders took.
///
/// A production is reached when a fired instance of an authored rule of the rules universe
/// (kind [`RULE`], status [`FIRED`], [`MATCHED`] or [`UNMATCHED`]) in some comparable program's
/// baseline run touched it:
/// the production is at a non-variable position of the sentence's left-hand side
/// (`inspected_by`), it is the head of a value the instance bound to a left-hand-side variable
/// that the sentence reads elsewhere (`operand_of`, k-rust's bindings as the record keeps them),
/// or it is at a non-variable position of the right-hand side (`built_by`). The first and the
/// last are static per axiom alternative (kink-native `syntax_facts`): an axiom with one
/// alternative of each side is joined with the record's `fired_sentences`, and an alternative
/// of an axiom with several with the record's `bindings.alternatives`, the ones its fired
/// instances took; the second is the record's. `inspecting` and `building` list the sentences of the rules universe that inspect
/// and build the production, a function of the definition: the sentences to make fire. The
/// programs that are not comparable and touch it are listed under `uncounted`.
fn syntax_family(
    spec: &crate::admit::AdmittedSpec,
    manifest: &FlowManifest,
    rows: &[ProgramRow],
    rules: &[Value],
) -> Value {
    let facts = match &spec.syntax {
        Ok(facts) => facts,
        Err(reason) => {
            return json!({"tier": 1, "items": [], "binders": [], "reason": reason});
        }
    };
    let universe = productions(spec, manifest, facts);
    let symbols = universe
        .iter()
        .map(|production| production.symbol.as_str())
        .collect::<BTreeSet<_>>();
    // The authored rules only: a heating item's sentence is the production (or `context`) whose
    // strictness it states, and its step touches that production by construction, which the
    // heating item already states; what the syntax family adds is whether the definition's
    // rules took a step with the production.
    let counted = rules
        .iter()
        .filter(|rule| rule["kind"] != HEATING)
        .filter(|rule| {
            matches!(
                rule["status"].as_str(),
                Some(FIRED | MATCHED | UNMATCHED | DELEGATED_DEPENDENCY)
            )
        })
        .filter_map(at_of)
        .collect::<BTreeSet<_>>();
    // Per symbol, the programs that touched it each way ([`TOUCHES`]), comparable then not.
    type Touches<'p> = BTreeMap<&'p str, [Vec<&'p str>; 3]>;
    let mut touches: [Touches<'_>; 2] = Default::default();
    // Per binder, its sentences and, comparable then not, the programs behind each value and
    // those that bound a value the cap left out or a value that is no literal.
    #[derive(Default)]
    struct Binder<'p> {
        sentences: Vec<Value>,
        values: [BTreeMap<String, Vec<&'p str>>; 2],
        truncated: [Vec<&'p str>; 2],
        nonliteral: [Vec<&'p str>; 2],
    }
    let mut binders = BTreeMap::<(String, String), Binder<'_>>::new();
    for (program, row) in manifest.programs.iter().zip(rows) {
        let Some(record) = &row.record else {
            continue;
        };
        let slot = usize::from(!row.covers());
        let coverage = &record["coverage"];
        let mut seen: [BTreeSet<&str>; 3] = Default::default();
        for at in coverage["fired_sentences"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(at_of)
            .filter(|at| counted.contains(at))
        {
            if let Some(sentence) = facts.single.get(&at) {
                seen[0].extend(sentence.inspected.iter().map(String::as_str));
                seen[2].extend(sentence.built.iter().map(String::as_str));
            }
        }
        // An axiom with several alternatives touched what the alternatives its fired instances
        // took inspect and build, which the record's bindings name.
        for alternative in coverage["bindings"]["alternatives"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let counted_sentence = alternative["sentences"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(at_of)
                .any(|at| counted.contains(&at));
            let index = |side: &str| {
                alternative[side]
                    .as_u64()
                    .and_then(|index| usize::try_from(index).ok())
            };
            let Some(axiom) = alternative["axiom"].as_str().filter(|_| counted_sentence) else {
                continue;
            };
            let key = kink_native::coverage::AlternativeKey {
                axiom: axiom.to_owned(),
                lhs: index("lhs"),
                rhs: index("rhs"),
            };
            if let Some(symbols) = facts.by_alternative.get(&key) {
                seen[0].extend(symbols.inspected.iter().map(String::as_str));
                seen[2].extend(symbols.built.iter().map(String::as_str));
            }
        }
        for operand in coverage["bindings"]["operands"]
            .as_array()
            .into_iter()
            .flatten()
        {
            if at_of(operand).is_some_and(|at| counted.contains(&at)) {
                seen[1].extend(
                    operand["symbols"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter_map(Value::as_str),
                );
            }
        }
        for (way, symbols_seen) in seen.iter().enumerate() {
            for symbol in symbols_seen {
                if let Some(symbol) = symbols.get(symbol) {
                    touches[slot].entry(symbol).or_default()[way].push(&program.id);
                }
            }
        }
        for binder in coverage["bindings"]["binders"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let (Some(axiom), Some(variable)) =
                (binder["axiom"].as_str(), binder["variable"].as_str())
            else {
                continue;
            };
            let entry = binders
                .entry((axiom.to_owned(), variable.to_owned()))
                .or_default();
            if entry.sentences.is_empty() {
                entry.sentences = binder["sentences"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(at_of)
                    .map(|at| sentence_value(spec, &at))
                    .collect();
            }
            for value in binder["values"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
            {
                entry.values[slot]
                    .entry(value.to_owned())
                    .or_default()
                    .push(&program.id);
            }
            if binder["truncated"] == true {
                entry.truncated[slot].push(&program.id);
            }
            if binder["nonliteral"] == true {
                entry.nonliteral[slot].push(&program.id);
            }
        }
    }
    // The sentences of the rules universe that inspect and build each symbol.
    let mut statics = BTreeMap::<&str, [Vec<Value>; 2]>::new();
    for (at, sentence) in &facts.by_sentence {
        if !counted.contains(at) {
            continue;
        }
        for (way, set) in [&sentence.inspected, &sentence.built]
            .into_iter()
            .enumerate()
        {
            for symbol in set {
                if let Some(symbol) = symbols.get(symbol.as_str()) {
                    statics.entry(symbol).or_default()[way]
                        .push(json!({"module": at.module, "index": at.index}));
                }
            }
        }
    }
    let lists = |touched: Option<&[Vec<&str>; 3]>| {
        let mut value = Map::new();
        for (way, name) in TOUCHES.iter().enumerate() {
            value.insert(
                (*name).to_owned(),
                json!(touched.map(|lists| lists[way].clone()).unwrap_or_default()),
            );
        }
        Value::Object(value)
    };
    let items = universe
        .iter()
        .map(|production| {
            let symbol = production.symbol.as_str();
            let counted_touches = touches[0].get(symbol);
            let mut reached_by = Vec::<&str>::new();
            for list in counted_touches.into_iter().flatten() {
                for program in list {
                    if !reached_by.contains(program) {
                        reached_by.push(program);
                    }
                }
            }
            // In manifest order.
            reached_by
                .sort_by_key(|program| manifest.programs.iter().position(|p| p.id == *program));
            let mut value = sentence_value(spec, &production.at);
            value["kind"] = json!(PRODUCTION);
            value["sort"] = json!(production.sort);
            value["production"] = json!(production.label);
            value["symbol"] = json!(production.symbol);
            value["text"] = json!(production.text);
            value["status"] = json!(if reached_by.is_empty() {
                UNREACHED
            } else {
                REACHED
            });
            value["reached_by"] = json!(reached_by);
            if let (Value::Object(item), Value::Object(lists)) =
                (&mut value, lists(counted_touches))
            {
                item.extend(lists);
            }
            value["uncounted"] = lists(touches[1].get(symbol));
            let [inspecting, building] = statics.remove(symbol).unwrap_or_default();
            value["inspecting"] = json!(inspecting);
            value["building"] = json!(building);
            value
        })
        .collect::<Vec<_>>();
    let binder_values = |values: &BTreeMap<String, Vec<&str>>| {
        let mut values = values.iter().collect::<Vec<_>>();
        // In the order of the integers.
        values.sort_by(|(left, _), (right, _)| integer_order(left, right));
        values
            .into_iter()
            .map(|(value, programs)| json!({"value": value, "programs": programs}))
            .collect::<Vec<_>>()
    };
    let binders = binders
        .into_iter()
        .map(|((axiom, variable), binder)| {
            json!({
                "axiom": axiom,
                "variable": variable,
                "sentences": binder.sentences,
                "values": binder_values(&binder.values[0]),
                "truncated_by": binder.truncated[0],
                "nonliteral_by": binder.nonliteral[0],
                "uncounted": {
                    "values": binder_values(&binder.values[1]),
                    "truncated_by": binder.truncated[1],
                    "nonliteral_by": binder.nonliteral[1],
                },
            })
        })
        .collect::<Vec<_>>();
    json!({"tier": 1, "items": items, "binders": binders})
}

/// One authored grammar production in the `parser_productions` family's universe.
struct ParserUniverseProduction {
    at: SentenceRef,
    sort: String,
    label: Option<String>,
    identity: String,
    kind: &'static str,
    text: String,
}

/// Whether an imported module exports `sentence` (matching `k-rust` `resolve.rs::exported`):
/// in a `[private]` module only `[public]` sentences are exported; otherwise every sentence
/// without `[private]`.
fn sentence_exported(module_is_private: bool, sentence: &Sentence) -> bool {
    if module_is_private {
        sentence.attributes().has(AttributeKey::Public)
    } else {
        !sentence.attributes().has(AttributeKey::Private)
    }
}

/// Modules visible from any root parser module in `roots`, following `k-rust`
/// `ResolvedDefinition::sentences` visibility rules: each root's own local sentences are visible
/// in full (`true`), direct imports of a root (public or private) and transitive `public` imports
/// are visible through exported sentences only (`false` unless also a root).
fn visible_parser_modules(
    definition: &k_rust::definition::Definition,
    roots: &BTreeSet<String>,
) -> BTreeMap<String, bool> {
    let by_name = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect::<BTreeMap<_, _>>();
    let mut visible = BTreeMap::<String, bool>::new();
    let mut pending = std::collections::VecDeque::new();
    for root in roots {
        visible.insert(root.clone(), true);
        if let Some(module) = by_name.get(root.as_str()) {
            for import in &module.imports {
                pending.push_back(import.name.clone());
            }
        }
    }
    let mut expanded = BTreeSet::new();
    while let Some(name) = pending.pop_front() {
        visible.entry(name.clone()).or_insert(false);
        if !expanded.insert(name.clone()) {
            continue;
        }
        if let Some(module) = by_name.get(name.as_str()) {
            for import in &module.imports {
                if import.public && !expanded.contains(&import.name) {
                    pending.push_back(import.name.clone());
                }
            }
        }
    }
    visible
}

/// Authored grammar productions visible in the parser modules (`syntax_module` and any cell
/// `[parser(...)]` modules) reachable from the definition's text-parsed start sorts (and any
/// non-rejected per-program `start_sort` overrides in `manifest`), in module and sentence order.
///
/// Includes labeled non-bracket non-cell productions (constructors, user-list cons and
/// terminators, macros/aliases, syntax functions) and authored `[token]` productions; respects
/// K module/sentence visibility (`import.public`, `[private]`/`[public]`); excludes erased
/// `[bracket]` productions and unlabeled subsorts (which leave no `TermMetadata.production` in
/// `ParsedProgram`), deduplicated by content-addressed `ProductionIdentity`.
fn parser_production_universe(
    spec: &crate::admit::AdmittedSpec,
    manifest: &FlowManifest,
) -> Vec<ParserUniverseProduction> {
    use k_rust::definition::{ProductionItem, ResolvedDefinition};
    use k_rust::kast::Sort as KastSort;
    use k_rust::names::BuiltinSort;

    let definition = spec.loaded.baseline.definition();
    let syntax_module = spec.loaded.syntax_module();
    let cell_parsers = ResolvedDefinition::resolve(definition)
        .ok()
        .and_then(|resolved| {
            k_rust::kompile::initial_configuration::parser_modules(
                &resolved,
                &definition.main_module,
            )
            .ok()
        })
        .unwrap_or_default();
    let mut parser_roots = BTreeSet::from([syntax_module.to_owned()]);
    for module in cell_parsers.values() {
        parser_roots.insert(module.clone());
    }
    let visible = visible_parser_modules(definition, &parser_roots);
    let prefixes = &spec.compiled.compile_options().builtin_source_prefixes;
    let authored_sorts = manifest
        .syntax
        .as_ref()
        .map_or_else(|| own_sorts(spec), |selection| selection.sorts.clone());

    let mut syntax_sorts = BTreeSet::new();
    let mut user_list_sorts = BTreeSet::new();
    let mut edges = BTreeMap::<String, BTreeSet<String>>::new();
    for module in &definition.modules {
        let Some(&include_private) = visible.get(&module.name) else {
            continue;
        };
        let module_is_private = module.attributes.has(AttributeKey::Private);
        for sentence in &module.local_sentences {
            if !include_private && !sentence_exported(module_is_private, sentence) {
                continue;
            }
            match &**sentence {
                Sentence::SyntaxSort { sort, .. } => {
                    syntax_sorts.insert(sort.name.clone());
                }
                Sentence::SortSynonym {
                    new_sort, old_sort, ..
                } => {
                    syntax_sorts.insert(new_sort.name.clone());
                    syntax_sorts.insert(old_sort.name.clone());
                    edges
                        .entry(new_sort.name.clone())
                        .or_default()
                        .insert(old_sort.name.clone());
                }
                Sentence::Production {
                    sort,
                    items,
                    attributes,
                    ..
                } => {
                    if attributes.has(AttributeKey::Cell)
                        || attributes.has(AttributeKey::GeneratedRuleSyntax)
                    {
                        continue;
                    }
                    syntax_sorts.insert(sort.name.clone());
                    if attributes.has(AttributeKey::UserList) {
                        user_list_sorts.insert(sort.name.clone());
                    }
                    if sort.name.starts_with('#') {
                        continue;
                    }
                    let entry = edges.entry(sort.name.clone()).or_default();
                    for item in items {
                        if let ProductionItem::NonTerminal { sort: child, .. } = item {
                            entry.insert(child.name.clone());
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut reachable = BTreeSet::new();
    let config_vars = &spec.compiled.artifacts().configuration_variables;
    if let Some(pgm_sort) = config_vars.get("PGM") {
        reachable.insert(k_rust::kompile::program_start_position(pgm_sort).name.clone());
    }
    for (name, sort) in config_vars {
        if name == "PGM" {
            continue;
        }
        if cell_parsers.contains_key(name) {
            reachable.insert(k_rust::kompile::program_start_position(sort).name.clone());
            continue;
        }
        if matches!(name.as_str(), "IO" | "STDIN") && sort.is_builtin(BuiltinSort::String) {
            continue;
        }
        if sort.is_builtin(BuiltinSort::K)
            || sort.is_builtin(BuiltinSort::KItem)
            || syntax_sorts.contains(&sort.name)
        {
            reachable.insert(k_rust::kompile::program_start_position(sort).name.clone());
        }
    }
    for program in manifest
        .programs
        .iter()
        .filter(|program| program.rejected.is_none())
    {
        if let Some(start) = &program.start_sort {
            reachable.insert(
                k_rust::kompile::program_start_position(&KastSort::new(start))
                    .name
                    .clone(),
            );
        }
    }
    let mut kitem_expanded = false;
    let mut queue = reachable.iter().cloned().collect::<std::collections::VecDeque<_>>();
    while let Some(sort) = queue.pop_front() {
        if sort == "K" && reachable.insert("KItem".to_owned()) {
            queue.push_back("KItem".to_owned());
        }
        if sort == "KItem" && !kitem_expanded {
            kitem_expanded = true;
            for candidate in &syntax_sorts {
                if !candidate.starts_with('#')
                    && !user_list_sorts.contains(candidate)
                    && reachable.insert(candidate.clone())
                {
                    queue.push_back(candidate.clone());
                }
            }
        }
        if let Some(children) = edges.get(&sort) {
            for child in children {
                if reachable.insert(child.clone()) {
                    queue.push_back(child.clone());
                }
            }
        }
    }

    let mut seen = BTreeSet::new();
    let mut universe = Vec::new();
    for module in &definition.modules {
        if manifest.is_delegated_module(&module.name) {
            continue;
        }
        let Some(&include_private) = visible.get(&module.name) else {
            continue;
        };
        let module_is_private = module.attributes.has(AttributeKey::Private);
        for (index, sentence) in module.local_sentences.iter().enumerate() {
            if !include_private && !sentence_exported(module_is_private, sentence) {
                continue;
            }
            let Sentence::Production {
                label,
                sort,
                items,
                attributes,
                ..
            } = &**sentence
            else {
                continue;
            };
            if !reachable.contains(&sort.name)
                || !authored_sorts.contains(&sort.name)
                || sort.name.starts_with('#')
                || attributes.has(AttributeKey::Cell)
                || attributes.has(AttributeKey::Bracket)
                || attributes.has(AttributeKey::GeneratedRuleSyntax)
                || attributes.location().is_none()
                || attributes
                    .source()
                    .is_some_and(|source| prefixes.iter().any(|prefix| source.starts_with(prefix)))
            {
                continue;
            }
            let is_token = attributes.has(AttributeKey::Token);
            if label.is_none() && !is_token {
                continue;
            }
            if let Some(selection) = &manifest.syntax {
                if let Some(label) = label {
                    if selection.excluded_productions.contains(&label.name) {
                        continue;
                    }
                } else if is_token && selection.excluded_token_sorts.contains(&sort.name) {
                    continue;
                }
            }
            let Some(identity) = k_rust::definition::production_identity(sentence) else {
                continue;
            };
            let identity = identity.to_hex();
            if !seen.insert(identity.clone()) {
                continue;
            }
            let Ok(index) = u32::try_from(index) else {
                continue;
            };
            let written = items
                .iter()
                .map(|item| match item {
                    ProductionItem::Terminal(token) => format!("{token:?}"),
                    ProductionItem::NonTerminal { sort, .. } => sort.to_string(),
                    ProductionItem::RegexTerminal { regex } => format!("r{regex:?}"),
                })
                .collect::<Vec<_>>();
            universe.push(ParserUniverseProduction {
                at: SentenceRef::new(module.name.clone(), index),
                sort: sort.name.clone(),
                label: label.as_ref().map(|label| label.name.clone()),
                identity,
                kind: if is_token { TOKEN } else { PRODUCTION },
                text: format!("{sort} ::= {}", written.join(" ")),
            });
        }
    }
    universe
}

/// The tier-1 `parser_productions` family: every authored grammar production in the syntax
/// module's import closure reachable from text-parsed start sorts, with the comparable programs
/// whose accepted parse used it (`reached_by`) and non-comparable accepted parses (`uncounted`).
fn parser_productions_family(
    spec: &crate::admit::AdmittedSpec,
    manifest: &FlowManifest,
    rows: &[ProgramRow],
) -> Value {
    let universe = parser_production_universe(spec, manifest);
    let mut reached: [BTreeMap<&str, Vec<&str>>; 2] = [BTreeMap::new(), BTreeMap::new()];
    for (program, row) in manifest.programs.iter().zip(rows) {
        let Some(parsed) = row
            .record
            .as_ref()
            .and_then(|record| record["parsed_productions"].as_array())
        else {
            continue;
        };
        let slot = usize::from(!row.covers());
        for identity in parsed.iter().filter_map(Value::as_str) {
            let list = reached[slot].entry(identity).or_default();
            if !list.contains(&program.id.as_str()) {
                list.push(program.id.as_str());
            }
        }
    }
    let items = universe
        .into_iter()
        .map(|production| {
            let reached_by = reached[0]
                .get(production.identity.as_str())
                .cloned()
                .unwrap_or_default();
            let uncounted = reached[1]
                .get(production.identity.as_str())
                .cloned()
                .unwrap_or_default();
            let mut value = sentence_value(spec, &production.at);
            value["kind"] = json!(production.kind);
            value["sort"] = json!(production.sort);
            value["production"] = json!(production.label);
            value["identity"] = json!(production.identity);
            value["text"] = json!(production.text);
            value["status"] = json!(if reached_by.is_empty() {
                UNREACHED
            } else {
                REACHED
            });
            value["reached_by"] = json!(reached_by);
            value["uncounted"] = json!(uncounted);
            value
        })
        .collect::<Vec<_>>();
    json!({"tier": 1, "items": items})
}

/// What the coverage document's `item` of the family `family` states of each program, as an
/// obligation of the corpus ([`crate::prune`]), `binders` being the syntax family's binders (the
/// values every comparable record kept of each template binder) and `rules` the rules family's
/// items.
///
/// - A flip (tier 2) that kink's verdict makes an obligation (`distinguished`, `undistinguished`,
///   `unreached`, `unknown`, or `waived` while one of these) is one: its discharger is its
///   `killer`, the one program the kill search established (the first-kill search: the flip's
///   other programs' cells are not asked, so the killer is its only decided discharger); its
///   unknown cells are the programs a cause left undecided (`causes`) and those whose run on the
///   mutant the clock stopped (`timed_out`). A `refused` or `equivalent` flip is none: no
///   program can distinguish it.
/// - An item of every other family is an obligation where the family counts it (`obligation`
///   not false, `covered` a truth): its dischargers are the comparable programs its covering
///   list names (`covered_by`, `reached_by` or `fired_by`) when it is covered; its unknown cells
///   are the programs whose record left its outcome undecided (a requirement's `undecided_by`), or
///   left out a value it may hold (a field value's binder's `truncated_by`). A covered item
///   whose list names no program is `unnamed`: some fact covers it that names no case. Each such
///   item is discharged by one program: its covering list names each program whose own run or
///   record covers it (a rule's firing, an outcome class of a condition or an operand, a
///   production or field value touched, a window one path took as consecutive steps, a syntax
///   path one fired instance touched).
/// - A unique-cause requirement (`level` [`MCDC`]) that is an obligation is none of these: a pair
///   of combinations covers it, which two programs' records may give, so it is read as a pair
///   obligation over every pair its rule's combinations give ([`crate::prune::Reading::Pairs`],
///   [`unique_cause_cells`]).
#[must_use]
pub fn cover_cells(
    family: &str,
    item: &Value,
    binders: &[Value],
    rules: &[Value],
) -> crate::prune::Reading {
    use crate::flips::{DISTINGUISHED, UNDISTINGUISHED, UNKNOWN, UNREACHED};
    use crate::prune::{Cells, Reading};
    let mut unknown = Vec::new();
    let add = |programs: Vec<String>, into: &mut Vec<String>| {
        for program in programs {
            if !into.contains(&program) {
                into.push(program);
            }
        }
    };
    if family == "flips" {
        let status = if item["status"] == WAIVED {
            &item["unwaived_status"]
        } else {
            &item["status"]
        };
        let status = status.as_str().unwrap_or_default();
        if ![DISTINGUISHED, UNDISTINGUISHED, UNREACHED, UNKNOWN].contains(&status) {
            return Reading::None;
        }
        let dischargers = if status == DISTINGUISHED {
            item["killer"]
                .as_str()
                .map(str::to_owned)
                .into_iter()
                .collect()
        } else {
            Vec::new()
        };
        add(ids(&item["causes"]), &mut unknown);
        add(ids(&item["timed_out"]), &mut unknown);
        unknown.retain(|program| !dischargers.contains(program));
        return Reading::Obligation(Cells {
            unnamed: status == DISTINGUISHED && dischargers.is_empty(),
            dischargers,
            unknown,
        });
    }
    if item["obligation"] == false || !item["covered"].is_boolean() {
        return Reading::None;
    }
    if item["level"] == MCDC {
        return unique_cause_cells(item, rules);
    }
    let covered = item["covered"] == true;
    let mut dischargers = Vec::new();
    if covered {
        for key in ["covered_by", "reached_by", "fired_by"] {
            add(ids(&item[key]), &mut dischargers);
        }
    }
    add(ids(&item["undecided_by"]), &mut unknown);
    add(ids(&item["truncated_by"]), &mut unknown);
    if item["kind"] == FIELD_VALUE {
        let binder = &item["binder"];
        for kept in binders.iter().filter(|kept| {
            binder.is_object()
                && kept["axiom"] == binder["axiom"]
                && kept["variable"] == binder["variable"]
        }) {
            add(ids(&kept["truncated_by"]), &mut unknown);
        }
    }
    unknown.retain(|program| !dischargers.contains(program));
    Reading::Obligation(Cells {
        unnamed: covered && dischargers.is_empty(),
        dischargers,
        unknown,
    })
}

/// What a waived `item`'s invariant evidence states of each program ([`crate::prune`]): an
/// evidence that `holds` is non-vacuous by any one of the programs whose run read a step of the
/// item's rules (`stepped_by`), so it is an existential over the corpus, whose dischargers those
/// programs are (removing a program removes only what its run read: no failure and no reason
/// that makes the evidence incomplete can appear); an evidence that `fails` refutes the
/// waiver by the program whose run gave the failing state, a finding it is evidence of; every
/// other evidence states none.
#[must_use]
pub fn waiver_cells(item: &Value) -> crate::prune::Reading {
    use crate::prune::{Cells, Reading};
    let evidence = &item["waiver_check"]["evidence"];
    match evidence["status"].as_str() {
        Some(EVIDENCE_HOLDS) => {
            let dischargers = ids(&evidence["stepped_by"]);
            Reading::Obligation(Cells {
                unnamed: dischargers.is_empty(),
                dischargers,
                unknown: Vec::new(),
            })
        }
        Some(EVIDENCE_FAILS) => Reading::Refuted(
            evidence["failure"]["program"]
                .as_str()
                .map(str::to_owned)
                .into_iter()
                .collect(),
        ),
        _ => Reading::None,
    }
}

/// The order of two integers k-rust writes in decimal (an optional `-`, no leading zero).
fn integer_order(left: &str, right: &str) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    let key = |text: &'_ str| {
        let digits = text.trim_start_matches('-');
        (text.starts_with('-'), digits.len(), digits.to_owned())
    };
    let ((left_negative, left_len, left_digits), (right_negative, right_len, right_digits)) =
        (key(left), key(right));
    match (left_negative, right_negative) {
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => (left_len, left_digits).cmp(&(right_len, right_digits)),
        (true, true) => (right_len, right_digits).cmp(&(left_len, left_digits)),
    }
}

/// The coverage document before [`derive`]: `families` are the rules family's items and the
/// syntax family ([`syntax_family`]), `None` for a refused specification (every family is then
/// `null`).
fn document(
    record: &AdmissionRecord,
    digest: Option<Sha256Digest>,
    settings: Value,
    programs: Vec<Value>,
    families: Option<(Vec<Value>, Value, Option<Value>)>,
    mismatches: Vec<Value>,
    baseline_runs: Value,
) -> Value {
    let refusal = record.refusal.as_ref();
    let families = families.map_or(Value::Null, |(rules, syntax, parser_productions)| {
        json!({
            "rules": {"tier": 1, "items": rules},
            "syntax": syntax,
            "parser_productions": parser_productions,
        })
    });
    // Under the Z3 profile `z3`, the Z3 build the classes were decided on
    // (`crate::with_z3_build`), which the verdicts rendering names.
    crate::with_z3_build(json!({
        "schema": COVERAGE_SCHEMA,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "result_schema_version": RESULT_SCHEMA_VERSION,
        "spec": {
            "outcome": if refusal.is_some() { "refused" } else { "admitted" },
            "stage": refusal.map(|r| &r.stage),
            "reason": refusal.map(|r| &r.reason),
            "detail": refusal.map(|r| &r.detail),
            "digest": digest.map(|d| d.to_string()),
            "files": record
                .files
                .iter()
                .map(|f| json!({"name": f.name, "sha256": f.sha256.to_string()}))
                .collect::<Vec<_>>(),
            // The definition exclusion and the rules the short-circuit analysis flags
            // (`crate::exclusion`), set once the specification is admitted.
            "exclusion": null,
            "short_circuit": null,
        },
        "settings": settings,
        "programs": programs,
        "families": families,
        "targets": [],
        "summary": null,
        "mismatches": mismatches,
        "baseline_runs": baseline_runs,
        "data": null,
        "result": null,
        "lock": null,
    }))
}

/// A rule item's name: its KRS item where a front end named it (`krs.item`), its label, or its
/// `file:line` (`module#index` without a file). A heating item ([`HEATING`]) is named by what
/// it states: the production (its KRS item, else its K label) or the `context` (as a rule is),
/// then `heat`, then the position (the front end's field name `krs.field`, else the 1-based
/// argument position) and the context alias it uses where it uses one (its label, else its
/// `module#index`): `add:heat:1`, `crate::Exp::Add:heat:lhs`.
#[must_use]
pub fn rule_name(rule: &Value) -> String {
    if rule["kind"] == HEATING {
        let heating = &rule["heating"];
        let base = match (rule["krs"]["item"].as_str(), heating["production"].as_str()) {
            (Some(item), _) => item.to_owned(),
            (None, Some(production)) => production.to_owned(),
            (None, None) => authored_name(rule),
        };
        let mut name = format!("{base}:heat");
        if let Some(field) = rule["krs"]["field"].as_str() {
            name.push_str(&format!(":{field}"));
        } else if let Some(position) = heating["position"].as_u64() {
            name.push_str(&format!(":{position}"));
        }
        if heating["alias"].is_object() {
            name.push_str(&format!(":{}", authored_name(&heating["alias"])));
        }
        return name;
    }
    authored_name(rule)
}

/// The name of an authored sentence: its KRS item, its label, or its `file:line`
/// (`module#index` without a file).
fn authored_name(rule: &Value) -> String {
    if let Some(item) = rule["krs"]["item"].as_str() {
        return item.to_owned();
    }
    if let Some(label) = rule["label"].as_str() {
        return label.to_owned();
    }
    match (rule["file"].as_str(), rule["start_line"].as_u64()) {
        (Some(file), Some(line)) => format!("{file}:{line}"),
        _ => format!(
            "{}#{}",
            rule["module"].as_str().unwrap_or_default(),
            rule["index"]
        ),
    }
}

/// A rule item's status: the front end's (`krs.status`, which reads a sentence's match at its own
/// level) where it gave one, else kink-flow's.
#[must_use]
pub fn rule_status(rule: &Value) -> Option<&str> {
    rule["krs"]["status"]
        .as_str()
        .or_else(|| rule["status"].as_str())
}

/// The program ids of a JSON list, each a string or a `{program}` object.
fn ids(value: &Value) -> Vec<String> {
    value
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|entry| entry.as_str().or_else(|| entry["program"].as_str()))
        .map(str::to_owned)
        .collect()
}

/// `programs` without the ones `covered` already lists, in their order, each once.
fn without(programs: Vec<String>, covered: &[String]) -> Vec<String> {
    let mut kept = Vec::new();
    for program in programs {
        if !covered.contains(&program) && !kept.contains(&program) {
            kept.push(program);
        }
    }
    kept
}

/// Where a target or a requirement points: the KRS position where a front end named the rule,
/// else the K one.
fn position(rule: &Value) -> (Value, Value) {
    let krs = &rule["krs"];
    if krs["file"].is_string() {
        (krs["file"].clone(), krs["line"].clone())
    } else {
        (rule["file"].clone(), rule["start_line"].clone())
    }
}

/// What [`truncate`] leaves of a deep family's targets, and the number of open frontier items
/// the listing leaves out, those of earlier derivations included.
struct Truncated {
    targets: Vec<Value>,
    unlisted: usize,
    /// What earlier derivations left out, which the items no longer hold.
    prior: usize,
}

/// A deep family's waived items over its whole universe: the windows or paths its waived parts
/// waive (`waived_by_length`, counted by [`windows::family`] and [`paths::family`] from the
/// graph, explicitly waived ones included) and the front end's waived joint field values, which
/// it lists. `None` where the family has no such count, or where a part's waiver does not stand
/// (its check failed, so `waived` lacks it): the count assumed it stood, and the family then
/// counts the listed waived items alone, beside a failed waiver, which is a finding.
fn exact_waived(family: &Value, waived: &BTreeMap<String, Value>) -> Option<usize> {
    let parts = family["waived_parts"].as_array()?;
    if !parts
        .iter()
        .all(|id| id.as_str().is_some_and(|id| waived.contains_key(id)))
    {
        return None;
    }
    let counted = family["waived_by_length"]
        .as_object()?
        .values()
        .filter_map(Value::as_u64)
        .fold(0_u64, u64::saturating_add);
    let field_values = family["items"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|item| item["kind"] == FIELD_VALUES && item["status"] == WAIVED)
        .count();
    Some(
        usize::try_from(counted)
            .unwrap_or(usize::MAX)
            .saturating_add(field_values),
    )
}

/// Every id the obligation waivers of a document's settings name, as their item or a cite,
/// whether or not a check fails them: what a deep family's listing keeps whatever its bound
/// ([`truncate`]), so that a failed waiver and a cite find their item.
fn named_ids(document: &Value) -> BTreeSet<String> {
    document["settings"]["waivers"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|waiver| {
            std::iter::once(&waiver["item"]).chain(waiver["cites"].as_array().into_iter().flatten())
        })
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect()
}

/// Bound the listing of a deep family (rule windows, syntax paths) by its `listing.max` (the
/// family's `max_obligations`): where `items` holds more, the open frontier items that come last
/// in item order (each one with a target in `targets` that no id in `named` names, [`named_ids`])
/// leave the listing and their targets go with them, until it fits or none is left. The covered
/// items and those a waiver or a cite names stay whatever their number: the measure, the lock
/// and `prune` read the covered ones, a waiver must find its item (and a failed one report it),
/// and a cite its obligation. A front end's item (a joint field value) stays
/// too, since its front end lists it. The items left out are counted (`listing.unlisted_frontier`,
/// added to what an earlier derivation of the document left out, so deriving twice gives what
/// deriving once does), and stay open targets of the summary: leaving them out of the listing
/// decides nothing about them.
fn truncate(
    items: &mut Vec<Value>,
    mut targets: Vec<Value>,
    named: &BTreeSet<String>,
    listing: &Value,
) -> Truncated {
    let prior = listing["unlisted_frontier"]
        .as_u64()
        .map_or(0, |n| usize::try_from(n).unwrap_or(usize::MAX));
    let max = listing["max"]
        .as_u64()
        .map_or(usize::MAX, |n| usize::try_from(n).unwrap_or(usize::MAX));
    let excess = items.len().saturating_sub(max);
    if excess == 0 {
        return Truncated {
            targets,
            unlisted: prior,
            prior,
        };
    }
    let droppable = items
        .iter()
        .filter(|item| {
            item["kind"] == windows::WINDOW
                || item["kind"] == PATH
                || item["kind"] == equations::EQUATION_WINDOW
        })
        .filter_map(|item| item["id"].as_str())
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    let dropped = targets
        .iter()
        .rev()
        .filter_map(|target| target["item"].as_str())
        .filter(|id| droppable.contains(*id) && !named.contains(*id))
        .take(excess)
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    let kept = |id: Option<&str>| id.is_none_or(|id| !dropped.contains(id));
    items.retain(|item| kept(item["id"].as_str()));
    targets.retain(|target| kept(target["item"].as_str()));
    Truncated {
        targets,
        unlisted: prior.saturating_add(dropped.len()),
        prior,
    }
}

/// A deep family's universe size by length, from its `obligations_by_length` (`{"2": n, ...}`).
fn universe_lengths(counts: &Value) -> BTreeMap<u64, usize> {
    counts
        .as_object()
        .into_iter()
        .flatten()
        .filter_map(|(length, count)| {
            Some((
                length.parse().ok()?,
                usize::try_from(count.as_u64()?).unwrap_or(usize::MAX),
            ))
        })
        .collect()
}

/// Set or clear a deep family's `warning`: what its listing bound, `listing.max` (the family's
/// `max_obligations`), left out or could not hold. `name` is the family's name in words, `noun`
/// its item's.
fn listing_warning(family: &mut Value, name: &str, noun: &str) {
    let listing = &family["listing"];
    let (Some(max), Some(listed)) = (listing["max"].as_u64(), listing["listed"].as_u64()) else {
        return;
    };
    let unlisted = listing["unlisted_frontier"].as_u64().unwrap_or(0);
    if unlisted == 0 && listed <= max {
        if let Some(object) = family.as_object_mut() {
            object.remove("warning");
        }
        return;
    }
    let left_out = if unlisted == 0 {
        String::new()
    } else {
        format!(
            ", leaving out {unlisted} open frontier {noun}{}, counted in the universe and \
             in the summary's open targets",
            if unlisted == 1 { "" } else { "s" }
        )
    };
    family["warning"] = json!(format!(
        "max_obligations = {max} bounds the {name} family's listing, not its universe: it lists \
         {listed} items (every covered {noun} and every one a waiver names, then the frontier up \
         to the bound){left_out}; raise max_obligations to list more"
    ));
}

/// A family's measure: covered / obligations, `null` without obligations.
fn measure(covered: usize, obligations: usize) -> Value {
    if obligations == 0 {
        Value::Null
    } else {
        let ratio = covered as f64 / obligations as f64;
        json!(ratio)
    }
}

/// Whether `text` reads as one operand after a prefix operator: an identifier or a path of them
/// (`halted`, `self.halted`, `crate::m::x`), optionally followed by one parenthesized argument
/// list that closes at its end (`ready(x, y)`). Anything else (`x<0`, `a + b`, `x[0]`) is read
/// as one operand only in parentheses, whatever its spacing.
fn one_operand(text: &str) -> bool {
    let path = text
        .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | ':')))
        .unwrap_or(text.len());
    if !text
        .chars()
        .next()
        .is_some_and(|c| c.is_alphanumeric() || c == '_')
    {
        return false;
    }
    let arguments = &text[path..];
    if arguments.is_empty() {
        return true;
    }
    if !arguments.starts_with('(') {
        return false;
    }
    let mut depth = 0_usize;
    for (at, c) in arguments.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return at + 1 == arguments.len();
                }
            }
            _ => {}
        }
    }
    false
}

/// The display tree of a guard (`guard.operands`), by path.
struct Tree<'g> {
    operands: BTreeMap<&'g str, &'g Value>,
}

impl<'g> Tree<'g> {
    fn of(guard: &'g Value) -> Self {
        Self {
            operands: guard["operands"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|operand| Some((operand["path"].as_str()?, operand)))
                .collect(),
        }
    }

    fn parent(path: &str) -> Option<&str> {
        path.rsplit_once('.').map(|(parent, _)| parent)
    }

    /// Whether the node at `path` is a front end's insertion or a template's conjunct, not the
    /// author's (`krs.origin` other than `authored`).
    fn generated(&self, path: &str) -> bool {
        self.operands.get(path).is_some_and(|operand| {
            operand["krs"]["origin"]
                .as_str()
                .is_some_and(|origin| origin != "authored")
        })
    }

    /// The text of the node at `path` as an author reads it: an atom's own text (`krs.text`,
    /// else its K text), a connective's operands joined by its token, a negation its operator
    /// before its operand, leaving out what a front end inserted; `None` for a node with nothing
    /// of the author's. A front end's negation is written `!`, whatever token produced it (an
    /// `else` negates the condition before it), and a K negation its connective and a space
    /// (`notBool X`); the operand is parenthesized unless it is one operand as written: a
    /// negation, or a text that is an identifier, a path or a call ([`one_operand`]).
    fn text(&self, path: &str) -> Option<String> {
        let operand = self.operands.get(path)?;
        if self.generated(path) && operand["kind"] == "atom" {
            return None;
        }
        let own = operand["krs"]["text"]
            .as_str()
            .or_else(|| operand["text"].as_str());
        let children = operand["operands"].as_array();
        let Some(children) = children.filter(|_| operand["kind"] != "atom") else {
            return own.map(str::to_owned);
        };
        if operand["kind"] == "negation"
            && let [child] = children.as_slice()
        {
            let child = child.as_str()?;
            let inner = self.text(child)?;
            let negation = self
                .operands
                .get(child)
                .is_some_and(|c| c["kind"] == "negation");
            let inner = if negation || one_operand(&inner) {
                inner
            } else {
                format!("({inner})")
            };
            return Some(if operand["krs"]["text"].is_string() {
                format!("!{inner}")
            } else {
                let connective = operand["connective"].as_str().unwrap_or("notBool");
                format!("{connective} {inner}")
            });
        }
        let token = operand["krs"]["text"]
            .as_str()
            .or_else(|| operand["connective"].as_str())
            .unwrap_or_default();
        let parts = children
            .iter()
            .filter_map(Value::as_str)
            .filter_map(|child| {
                let text = self.text(child)?;
                // A negation's text is its own operator before a delimited operand.
                let nested = self
                    .operands
                    .get(child)
                    .is_some_and(|c| c["kind"] != "atom" && c["kind"] != "negation");
                Some(if nested { format!("({text})") } else { text })
            })
            .collect::<Vec<_>>();
        match parts.as_slice() {
            [] => None,
            [one] => Some(one.clone()),
            _ => Some(parts.join(&format!(" {token} "))),
        }
    }

    /// The node at `path` with `truth` restated through negations: a negation with `truth` is
    /// its operand with the other truth, recursively, so that the node is an author's operand
    /// (a negated negation is its operand with the same truth).
    fn through_negations<'p>(&'p self, mut path: &'p str, mut truth: bool) -> (&'p str, bool) {
        while let Some(operand) = self.operands.get(path)
            && operand["kind"] == "negation"
            && let Some([child]) = operand["operands"].as_array().map(Vec::as_slice)
            && let Some(child) = child.as_str()
        {
            path = child;
            truth = !truth;
        }
        (path, truth)
    }

    /// The truths of the author's nodes that reach the node at `path`, from the root down: a
    /// conjunction's earlier operands `true`, a disjunction's `false`, an implication's left
    /// operand `true` for its right one (the reached rule of guard outcomes). Each step is
    /// restated through negations ([`Self::through_negations`]): a negation `true` is its operand
    /// `false`, which is how the author of an `else` reads the condition before it.
    fn reaching(&self, path: &str) -> Vec<(String, bool)> {
        let mut chain = Vec::new();
        let mut child = path;
        while let Some(parent) = Self::parent(child) {
            if let Some(operand) = self.operands.get(parent) {
                let siblings = operand["operands"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_str)
                    .collect::<Vec<_>>();
                let earlier = siblings
                    .iter()
                    .take_while(|sibling| **sibling != child)
                    .copied()
                    .collect::<Vec<_>>();
                let truth = match operand["kind"].as_str() {
                    Some("conjunction") => Some(true),
                    Some("disjunction") => Some(false),
                    Some("implication") => Some(true),
                    _ => None,
                };
                if let Some(truth) = truth {
                    let mut level = earlier
                        .iter()
                        .filter_map(|sibling| {
                            let (sibling, truth) = self.through_negations(sibling, truth);
                            Some((self.text(sibling)?, truth))
                        })
                        .collect::<Vec<_>>();
                    level.extend(chain);
                    chain = level;
                }
            }
            child = parent;
        }
        chain
    }

    /// The author's node and truth whose reached truth is the node at `path` reached with
    /// `truth`, where there is one: the node itself for an atom or an exclusive connective (whose
    /// outcomes are their own); a negation's operand with the other truth; for `true`, a
    /// conjunction's last operand, which is reached only where every operand before it is
    /// `true`; for `false`, a disjunction's last operand, dually, and an implication's right
    /// operand, reached only where its left one is `true`. `None` where the truth is a union of
    /// several nodes' (a conjunction's `false`), or rests on a node a front end inserted.
    fn restated(&self, path: &str, truth: bool) -> Option<(String, bool)> {
        let operand = self.operands.get(path)?;
        let children = operand["operands"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>();
        match (operand["kind"].as_str()?, truth) {
            ("atom" | "exclusive", _) => (!self.generated(path)).then(|| (path.to_owned(), truth)),
            ("negation", _) => match children.as_slice() {
                [one] => self.restated(one, !truth),
                _ => None,
            },
            ("conjunction", true) | ("disjunction" | "implication", false) => {
                self.restated(children.last()?, truth)
            }
            _ => None,
        }
    }

    /// Whether the node at `path` is a conjunct of the condition: every node above it is a
    /// conjunction.
    fn conjunct(&self, path: &str) -> bool {
        let mut child = path;
        while let Some(parent) = Self::parent(child) {
            if self.operands.get(parent).map(|p| &p["kind"]) != Some(&json!("conjunction")) {
                return false;
            }
            child = parent;
        }
        true
    }
}

/// One requirement node: its display path, its text, and its outcomes' lists.
struct Node {
    path: String,
    text: String,
    true_by: Vec<String>,
    false_by: Vec<String>,
    undecided_by: Vec<String>,
}

/// The requirement nodes of `guard`, a rule item's guard: a front end's authored operands where
/// it grouped the guard (`guard.krs`), else the operands with outcomes of their own.
fn requirement_nodes(guard: &Value, tree: &Tree<'_>) -> Vec<Node> {
    let grouped = &guard["krs"];
    if grouped.is_object() {
        grouped["authored"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|node| {
                let path = node["path"].as_str().unwrap_or_default().to_owned();
                Node {
                    text: node["text"]
                        .as_str()
                        .map(str::to_owned)
                        .or_else(|| tree.text(&path))
                        .unwrap_or_else(|| path.clone()),
                    path,
                    true_by: ids(&node["true_by"]),
                    false_by: ids(&node["false_by"]),
                    undecided_by: ids(&node["undecided_by"]),
                }
            })
            .collect()
    } else {
        guard["operands"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|operand| operand.get("never").is_some())
            .map(|operand| {
                let path = operand["path"].as_str().unwrap_or_default().to_owned();
                Node {
                    text: operand["text"].as_str().unwrap_or(&path).to_owned(),
                    path,
                    true_by: ids(&operand["true_by"]),
                    false_by: ids(&operand["false_by"]),
                    undecided_by: ids(&operand["undecided_by"]),
                }
            })
            .collect()
    }
}

/// The label of each node in an id: its text, with `@<path>` added where two nodes of one
/// condition share a text.
fn node_labels(nodes: &[Node]) -> Vec<String> {
    let mut seen = BTreeMap::<&str, usize>::new();
    for node in nodes {
        *seen.entry(node.text.as_str()).or_default() += 1;
    }
    nodes
        .iter()
        .map(|node| {
            if seen[node.text.as_str()] > 1 {
                format!("{}@{}", node.text, node.path)
            } else {
                node.text.clone()
            }
        })
        .collect()
}

/// The requirements of one guarded rule item, `name` its name (module documentation).
fn requirements(name: &str, rule_id: &str, rule: &Value, entered: &[String]) -> Vec<Value> {
    let guard = &rule["guard"];
    if !crate::guards::authored_condition(guard) {
        return Vec::new();
    }
    let tree = Tree::of(guard);
    let grouped = &guard["krs"];
    let nodes = requirement_nodes(guard, &tree);
    let (held, refuted) = if grouped.is_object() {
        (ids(&grouped["held_by"]), ids(&grouped["refuted_by"]))
    } else {
        (ids(&guard["held_by"]), ids(&guard["refuted_by"]))
    };
    // The outcomes the programs that are not comparable saw, which no requirement counts.
    let uncounted = &guard["uncounted"];
    let uncounted_node = |path: &str, truth: bool| {
        ids(&uncounted["nodes"][path][if truth { "true_by" } else { "false_by" }])
    };
    let (uncounted_held, uncounted_refuted) = if grouped.is_object() {
        // The author's condition: its last authored conjunct reached true, or one reached false.
        let conjuncts = nodes
            .iter()
            .filter(|node| tree.conjunct(&node.path))
            .collect::<Vec<_>>();
        (
            conjuncts
                .last()
                .map(|node| uncounted_node(&node.path, true))
                .unwrap_or_default(),
            conjuncts
                .iter()
                .flat_map(|node| uncounted_node(&node.path, false))
                .collect(),
        )
    } else {
        (ids(&uncounted["held_by"]), ids(&uncounted["refuted_by"]))
    };
    let undecided = ids(&guard["undecided_by"]);
    let (file, line) = position(rule);
    let item = |detail: String,
                node: Option<&str>,
                truth: &str,
                text: &str,
                covered_by: Vec<String>,
                undecided_by: Vec<String>,
                touched: Vec<String>| {
        let covered = !covered_by.is_empty();
        json!({
            "id": format!("requirement:{name}:{detail}"),
            "rule": rule_id,
            "node": node,
            "truth": truth,
            "text": text,
            "file": file,
            "line": line,
            "status": if covered { "covered" } else { "open" },
            "covered": covered,
            "covered_by": covered_by,
            "undecided_by": undecided_by,
            "touched_only_by": if covered { Vec::new() } else { without(touched, &[]) },
            "entered_by": entered,
        })
    };
    // The condition's own outcomes are the root's truths. Where one of them is an operand
    // node's reached truth (`Tree::restated`), the two are one obligation: it is listed once, as
    // the root's, with the node and the programs of both.
    let conjuncts = guard["operands"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|operand| operand["path"].as_str())
        .filter(|path| {
            tree.conjunct(path)
                && tree.operands.get(path).map(|o| &o["kind"]) != Some(&json!("conjunction"))
                && !tree.generated(path)
        })
        .collect::<Vec<_>>();
    // Without a front end's grouping, the condition is every conjunct the compile wrote; only
    // where the compile added none (`compiled` empty) are the shown conjuncts all of it.
    let whole = grouped.is_object()
        || guard["compiled"]
            .as_array()
            .is_none_or(|compiled| compiled.is_empty());
    let restated = |truth: bool| -> Option<(String, bool)> {
        if !whole {
            return None;
        }
        let restated = match (truth, conjuncts.as_slice()) {
            (true, [.., last]) => tree.restated(last, true),
            (false, [one]) => tree.restated(one, false),
            _ => None,
        }?;
        nodes
            .iter()
            .any(|node| node.path == restated.0)
            .then_some(restated)
    };
    let (held_node, refuted_node) = (restated(true), restated(false));
    let reaching = |path: &str| {
        Value::Array(
            tree.reaching(path)
                .into_iter()
                .map(|(text, truth)| json!({"text": text, "truth": truth}))
                .collect(),
        )
    };
    let mut items = Vec::new();
    for (outcome, programs, uncounted_programs, restated) in [
        ("held", held, uncounted_held, &held_node),
        ("refuted", refuted, uncounted_refuted, &refuted_node),
    ] {
        let value = match restated {
            None => item(
                outcome.into(),
                None,
                outcome,
                "the condition",
                programs,
                undecided.clone(),
                uncounted_programs,
            ),
            Some((path, truth)) => {
                let node = nodes
                    .iter()
                    .find(|node| &node.path == path)
                    .expect("a restated node is a requirement node");
                let by = if *truth {
                    &node.true_by
                } else {
                    &node.false_by
                };
                let mut covered_by = programs;
                covered_by.extend(by.iter().cloned());
                let mut touched = uncounted_programs;
                touched.extend(uncounted_node(path, *truth));
                let mut undecided_by = undecided.clone();
                undecided_by.extend(node.undecided_by.iter().cloned());
                let mut value = item(
                    outcome.into(),
                    Some(path.as_str()),
                    outcome,
                    &node.text,
                    without(covered_by, &[]),
                    without(undecided_by, &[]),
                    touched,
                );
                value["node_truth"] = json!(if *truth { "true" } else { "false" });
                value["reaching"] = reaching(path);
                value
            }
        };
        items.push(value);
    }
    for (node, label) in nodes.iter().zip(node_labels(&nodes)) {
        for (truth, by) in [(true, &node.true_by), (false, &node.false_by)] {
            let restates = |restated: &Option<(String, bool)>| {
                restated
                    .as_ref()
                    .is_some_and(|(path, t)| *path == node.path && *t == truth)
            };
            if restates(&held_node) || restates(&refuted_node) {
                continue;
            }
            let mut value = item(
                format!("{label}:{truth}"),
                Some(&node.path),
                if truth { "true" } else { "false" },
                &node.text,
                by.clone(),
                node.undecided_by.clone(),
                uncounted_node(&node.path, truth),
            );
            value["reaching"] = reaching(&node.path);
            items.push(value);
        }
    }
    items
}

/// The `level` of a requirement of the unique-cause level (module documentation, "Unique-cause
/// MC/DC").
pub const MCDC: &str = "mcdc";

/// The unique-cause obligations of one guarded rule item `[coverage] mcdc` selects, `name` its
/// name (module documentation, "Unique-cause MC/DC"): one per authored atom of its condition,
/// read from the guard's valuation combinations ([`crate::guards`], `guard.combinations`).
fn mcdc_requirements(name: &str, rule_id: &str, rule: &Value, entered: &[String]) -> Vec<Value> {
    let guard = &rule["guard"];
    if !crate::guards::authored_condition(guard) {
        return Vec::new();
    }
    let tree = Tree::of(guard);
    let nodes = requirement_nodes(guard, &tree);
    let labels = node_labels(&nodes);
    let combinations = &guard["combinations"];
    let atoms = combinations["atoms"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let rows = combinations["rows"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let truncated = ids(&combinations["truncated_by"]);
    // The operands: the author's atoms, each with its position in the combinations.
    let operands = nodes
        .iter()
        .zip(&labels)
        .filter(|(node, _)| {
            tree.operands.get(node.path.as_str()).map(|o| &o["kind"]) == Some(&json!("atom"))
        })
        .filter_map(|(node, label)| {
            let ordinal = atoms.iter().position(|atom| atom == node.path.as_str())?;
            Some((node, label, ordinal))
        })
        .collect::<Vec<_>>();
    let truth = |row: &Value, ordinal: usize| -> String {
        row["truths"][ordinal]
            .as_str()
            .unwrap_or_default()
            .to_owned()
    };
    // A valuation of the operands, as the document and a target state it.
    let valuation = |truths: &dyn Fn(usize) -> String| {
        operands
            .iter()
            .map(|(node, _, ordinal)| {
                json!({"node": node.path, "text": node.text, "truth": truths(*ordinal)})
            })
            .collect::<Vec<_>>()
    };
    let decided = |row: &Value| crate::guards::decided(row["outcome"].as_str().unwrap_or_default());
    let side = |row: &Value| {
        json!({
            "valuation": valuation(&|ordinal| truth(row, ordinal)),
            "outcome": row["outcome"],
            "programs": row["programs"],
        })
    };
    let (file, line) = position(rule);
    let mut items = Vec::new();
    for (node, label, ordinal) in &operands {
        let two_valued = |row: &Value| match truth(row, *ordinal).as_str() {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        };
        // A unique-cause pair: a held and a refuted combination in which the operand has the two
        // truths and every other atom one decided truth; the first in the rows' order.
        let pair = unique_cause_pairs(rows, atoms.len(), *ordinal)
            .into_iter()
            .next();
        // Where there is none, the valuations that would make one with a recorded combination:
        // the operand's truth negated, where the condition then takes the other outcome.
        let mut needed = Vec::<Value>::new();
        if pair.is_none() {
            for row in rows {
                let (Some(outcome), Some(own)) = (decided(row), two_valued(row)) else {
                    continue;
                };
                let flipped = match row["flipped"][node.path.as_str()].as_str() {
                    Some("held") => true,
                    Some("refuted") => false,
                    _ => continue,
                };
                if flipped == outcome {
                    continue;
                }
                let truths = |other: usize| {
                    if other == *ordinal {
                        (!own).to_string()
                    } else {
                        truth(row, other)
                    }
                };
                let wanted = valuation(&truths);
                if needed
                    .iter()
                    .any(|known| known["valuation"] == json!(wanted))
                {
                    continue;
                }
                needed.push(json!({
                    "valuation": wanted,
                    "outcome": if flipped { "held" } else { "refuted" },
                    "against": side(row),
                }));
            }
        }
        let covered_by = pair.map_or_else(Vec::new, |(held, refuted)| {
            without(
                ids(&held["programs"])
                    .into_iter()
                    .chain(ids(&refuted["programs"]))
                    .collect(),
                &[],
            )
        });
        let covered = pair.is_some();
        let status = if covered {
            "covered"
        } else if truncated.is_empty() {
            "open"
        } else {
            UNDECIDED
        };
        items.push(json!({
            "id": format!("requirement:{name}:{label}:{MCDC}"),
            "rule": rule_id,
            "level": MCDC,
            "node": node.path,
            "text": node.text,
            "file": file,
            "line": line,
            "status": status,
            "covered": covered,
            "covered_by": covered_by,
            "pair": pair.map_or(Value::Null, |(held, refuted)| json!([side(held), side(refuted)])),
            "needed": needed,
            "truncated_by": truncated,
            "entered_by": entered,
        }));
    }
    items
}

/// What a combination row is to the unique-cause pairs of the atom at `ordinal` (module
/// documentation, "Unique-cause MC/DC").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PairSide {
    /// A decided side: its guard outcome is decided, the atom has a two-valued truth and every
    /// other atom a decided one, so it is one side of a pair with each decided side of the
    /// other outcome that differs from it in the atom alone.
    Decided,
    /// The row may be a side: the atom is not undefined, and its guard outcome or the truth of
    /// the atom or of another atom is not decided (`undecided`, or a `stopped` outcome).
    Open,
    /// The row is no side: the atom is undefined, a decided truth that is neither of the two.
    No,
}

/// What `row`, a combination of a condition of `atoms` atoms, is to the unique-cause pairs of the
/// atom at `ordinal`.
fn pair_side(row: &Value, atoms: usize, ordinal: usize) -> PairSide {
    let truth = |at: usize| row["truths"][at].as_str().unwrap_or_default();
    let open = match truth(ordinal) {
        "true" | "false" => false,
        "undecided" => true,
        _ => return PairSide::No,
    } || crate::guards::decided(row["outcome"].as_str().unwrap_or_default()).is_none()
        || (0..atoms)
            .filter(|other| *other != ordinal)
            .any(|other| truth(other) == "undecided");
    if open {
        PairSide::Open
    } else {
        PairSide::Decided
    }
}

/// The unique-cause pairs of the atom at `ordinal` among `rows`, the combinations of a condition
/// of `atoms` atoms (module documentation, "Unique-cause MC/DC"): each held and refuted decided
/// side in which the atom has the two truths and every other atom the same decided truth, held
/// sides in the rows' order and each one's refuted sides in it.
fn unique_cause_pairs(rows: &[Value], atoms: usize, ordinal: usize) -> Vec<(&Value, &Value)> {
    let truth = |row: &Value, at: usize| row["truths"][at].as_str().unwrap_or_default().to_owned();
    let side = |row: &Value, held: bool| {
        pair_side(row, atoms, ordinal) == PairSide::Decided
            && crate::guards::decided(row["outcome"].as_str().unwrap_or_default()) == Some(held)
    };
    rows.iter()
        .filter(|held| side(held, true))
        .flat_map(|held| rows.iter().map(move |refuted| (held, refuted)))
        .filter(|(held, refuted)| {
            side(refuted, false)
                && truth(held, ordinal) != truth(refuted, ordinal)
                && (0..atoms)
                    .filter(|other| *other != ordinal)
                    .all(|other| truth(held, other) == truth(refuted, other))
        })
        .collect()
}

/// What the unique-cause requirement `item` states of each program, as an obligation of the
/// corpus ([`crate::prune`], "Pair obligations"), `rules` being the rules family's items, whose
/// item of the requirement's rule keeps the condition's combinations: each pair over every row,
/// not only the one the item shows (`pair`), as the programs of its two sides; the programs of
/// a decided side (each may pair with a combination an unknown cell holds); and the unknown
/// cells, the programs whose record left a combination out (`truncated_by`) or whose row may be
/// a side ([`PairSide::Open`]). Where the rule's combinations or the atom are not found, the
/// requirement is read as `unnamed`: every program's cell is unknown.
fn unique_cause_cells(item: &Value, rules: &[Value]) -> crate::prune::Reading {
    use crate::prune::{Cells, PairCells, Reading};
    let combinations = rules
        .iter()
        .find(|rule| rule["id"] == item["rule"])
        .map(|rule| &rule["guard"]["combinations"]);
    let found = combinations.and_then(|combinations| {
        let atoms = combinations["atoms"].as_array()?;
        let ordinal = atoms.iter().position(|atom| *atom == item["node"])?;
        let rows = combinations["rows"].as_array()?;
        Some((combinations, rows, atoms.len(), ordinal))
    });
    let Some((combinations, rows, atoms, ordinal)) = found else {
        return Reading::Obligation(Cells {
            dischargers: Vec::new(),
            unknown: Vec::new(),
            unnamed: true,
        });
    };
    let pairs = unique_cause_pairs(rows, atoms, ordinal)
        .into_iter()
        .map(|(held, refuted)| [ids(&held["programs"]), ids(&refuted["programs"])])
        .collect::<Vec<_>>();
    let programs = |kind: PairSide| {
        without(
            rows.iter()
                .filter(|row| pair_side(row, atoms, ordinal) == kind)
                .flat_map(|row| ids(&row["programs"]))
                .collect(),
            &[],
        )
    };
    let mut unknown = ids(&item["truncated_by"]);
    unknown.extend(ids(&combinations["truncated_by"]));
    unknown.extend(programs(PairSide::Open));
    Reading::Pairs(PairCells {
        pairs,
        sides: programs(PairSide::Decided),
        unknown: without(unknown, &[]),
    })
}

/// The target text of a unique-cause requirement `requirement` of the rule named `name`: the
/// valuation the first of its `needed` asks for, against the recorded combination it pairs with;
/// else the pair in general, and why no recorded combination gives one; and, for an undecided
/// one, why the record cannot say.
fn mcdc_target(name: &str, requirement: &Value) -> String {
    let operand = requirement["text"].as_str().unwrap_or_default();
    let stated = |valuation: &Value| {
        listed(
            &valuation
                .as_array()
                .into_iter()
                .flatten()
                .map(|step| {
                    format!(
                        "{} {}",
                        step["text"].as_str().unwrap_or_default(),
                        step["truth"].as_str().unwrap_or_default()
                    )
                })
                .collect::<Vec<_>>(),
        )
    };
    let holds = |outcome: &Value| {
        if crate::guards::decided(outcome.as_str().unwrap_or_default()) == Some(true) {
            "holds"
        } else {
            "is false"
        }
    };
    let mut text = match requirement["needed"]
        .as_array()
        .and_then(|needed| needed.first())
    {
        Some(needed) => {
            let against = &needed["against"];
            format!(
                "a case that enters {name} with {}, where its condition {}: against {}'s {}, \
                 where it {}, {operand} alone decides it",
                stated(&needed["valuation"]),
                holds(&needed["outcome"]),
                listed(&ids(&against["programs"])),
                stated(&against["valuation"]),
                holds(&against["outcome"]),
            )
        }
        None if requirement["entered_by"]
            .as_array()
            .is_none_or(Vec::is_empty) =>
        {
            format!(
                "two cases that enter {name}, differ only in {operand}, and differ in whether \
                 its condition holds"
            )
        }
        None => format!(
            "two cases that enter {name}, differ only in {operand}, and differ in whether its \
             condition holds; no recorded valuation with every other atom decided lets \
             {operand} alone change the condition: where {operand} is a function of the other \
             operands, waive the obligation"
        ),
    };
    if requirement["status"] == UNDECIDED {
        let truncated = ids(&requirement["truncated_by"]);
        text.push_str(&format!(
            "; undecided: the {} of {} {} only part of {} combinations of this condition, so \
             such a pair may be among those left out",
            if truncated.len() == 1 {
                "record"
            } else {
                "records"
            },
            listed(&truncated),
            if truncated.len() == 1 {
                "keeps"
            } else {
                "keep"
            },
            if truncated.len() == 1 { "its" } else { "their" },
        ));
    }
    text
}

/// A list of names as a sentence reads it: `a`, `a and b`, `a, b and c`.
/// The text of an open heating item's target ([`heating_item`]): a case whose run evaluates the
/// position from a term that is not a result. `matched` says some comparable program's run
/// reached the construct but never met the heating rule's condition there.
fn heating_target(item: &Value, matched: bool) -> String {
    let heating = &item["heating"];
    let construct = match (item["krs"]["item"].as_str(), heating["production"].as_str()) {
        (Some(name), _) | (None, Some(name)) => name.to_owned(),
        (None, None) => authored_name(item),
    };
    let reached = if heating["attribute"] == "context" {
        format!(
            "reaches a state the context {construct} matches with a term that is not a result in \
             its hole"
        )
    } else {
        let position = if let Some(field) = item["krs"]["field"].as_str() {
            format!("field {field}")
        } else if let Some(position) = heating["position"].as_u64() {
            format!("argument {position}")
        } else {
            "heated argument".to_owned()
        };
        let earlier = if heating["attribute"] == "seqstrict" {
            ", and results as the arguments before it"
        } else {
            ""
        };
        format!(
            "brings {construct} to the front of the computation with a term that is not a result \
             as its {position}{earlier}"
        )
    };
    let entered = if matched {
        " (the comparable runs that reached it did not)"
    } else {
        ""
    };
    format!("a case whose run {reached}, so that heating evaluates it{entered}")
}

fn listed(names: &[String]) -> String {
    match names {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

/// What a target adds for programs that touch its item and do not count: those `open` names end
/// at an end the flow declares incomplete (`crate::results::covers`), the others are not
/// comparable.
fn touched_note(touched: &[String], open: &BTreeSet<String>) -> String {
    let (silent, other): (Vec<String>, Vec<String>) =
        touched.iter().cloned().partition(|id| open.contains(id));
    let mut note = String::new();
    if !other.is_empty() {
        note.push_str(&format!(
            "; {} {} it but {} not comparable: make one comparable (its row's cause says why)",
            listed(&other),
            if other.len() == 1 { "touches" } else { "touch" },
            if other.len() == 1 { "is" } else { "are" }
        ));
    }
    if !silent.is_empty() {
        note.push_str(&format!(
            "; {} {} it but {} at an end the flow declares incomplete: the definition gives \
             {} no value yet, so {} nothing until that ticket closes (its row's `incomplete` \
             names it)",
            listed(&silent),
            if silent.len() == 1 {
                "touches"
            } else {
                "touch"
            },
            if silent.len() == 1 { "ends" } else { "end" },
            if silent.len() == 1 { "it" } else { "them" },
            if silent.len() == 1 {
                "it covers"
            } else {
                "they cover"
            },
        ));
    }
    note
}

/// The programs of `programs`, a document's program rows, whose run ends at an end the flow
/// declares incomplete (`crate::results::ends_incomplete`), by id.
fn open_programs(programs: &[Value]) -> BTreeSet<String> {
    programs
        .iter()
        .filter(|row| crate::results::ends_incomplete(row))
        .filter_map(|row| row["id"].as_str().map(str::to_owned))
        .collect()
}

/// Fill the derived part of a coverage document from its rules' items (module documentation):
/// each item's `id`, `obligation`, `covered` and `touched_only_by`, the counts and measure of
/// each family, the requirements, the targets and the summary. `spelling` spells the fuzz jobs of
/// the targets. A document whose specification was refused, or that is no coverage document, is
/// left as it is. Applying it twice gives what applying it once does.
pub fn derive(document: &mut Value, spelling: &dyn CommandSpelling) {
    derive_with(document, spelling, false);
}

fn derive_with(document: &mut Value, spelling: &dyn CommandSpelling, probe: bool) {
    if document["schema"] != COVERAGE_SCHEMA {
        return;
    }
    let programs = document["programs"].as_array().cloned().unwrap_or_default();
    let open = open_programs(&programs);
    let mut summary_programs = json!({
        "programs": programs.len(),
        "comparable": programs.iter().filter(|p| ResultClass::can_kill(&p["class"])).count(),
        "computed": programs.iter().filter(|p| p["cached"] == false).count(),
        "mismatches": document["mismatches"].as_array().map_or(0, Vec::len),
    });
    // The comparable programs whose run ends at an end the flow declares incomplete, which cover
    // nothing; stated only where some is, so a flow that declares no such end keeps its bytes.
    if !open.is_empty() {
        summary_programs["incomplete"] = json!(open.len());
    }
    unwaive(document);
    // Every id a waiver or its cites name, failed or not: a deep family's listing keeps them.
    let named = named_ids(document);
    // A failed waiver stands in for nothing: its item is open, with its target, wherever the
    // derived part reads the waivers.
    let failed = failed_waivers(document);
    let mut waived_entries = waived_entries(document);
    waived_entries.retain(|id, _| !failed.contains_key(id));
    let mcdc = document["settings"]["mcdc"].clone();
    let mcdc_on = mcdc == true || mcdc.as_array().is_some_and(|names| !names.is_empty());
    let selects = |name: &str| {
        mcdc == true
            || mcdc
                .as_array()
                .is_some_and(|names| names.iter().any(|selected| selected == name))
    };
    let mut mcdc_rules = Vec::new();
    let Some(items) = document
        .get_mut("families")
        .and_then(|families| families.get_mut("rules"))
        .and_then(|rules| rules.get_mut("items"))
        .and_then(Value::as_array_mut)
    else {
        document["summary"] = summary_programs;
        return;
    };
    // Names: a rule's name, made unique by its label where two rules share it.
    let names = items.iter().map(rule_name).collect::<Vec<_>>();
    let mut counts = BTreeMap::<&str, usize>::new();
    for name in &names {
        *counts.entry(name.as_str()).or_default() += 1;
    }
    let fuzz = spelling.command(Verb::Fuzz);
    // The fuzz job that looks for a program covering an obligation by its id (`fuzz --cover`).
    let cover = |id: &str| json!(format!("{fuzz} --template ID --cover {}", shell_word(id)));
    let mut status_counts = BTreeMap::<&'static str, usize>::new();
    let mut requirement_items = Vec::new();
    let mut targets = Vec::new();
    let mut requirement_targets = Vec::new();
    // Each rule's id by its sentence, which the syntax family's targets name.
    let mut rule_ids = BTreeMap::<SentenceRef, String>::new();
    let mut heating_obligations = 0;
    let mut heating_fired = 0;
    for (item, name) in items.iter_mut().zip(&names) {
        let heating = item["kind"] == HEATING;
        let name = if counts[name.as_str()] > 1 {
            let label = if heating {
                &item["heating"]["heat"]["label"]
            } else {
                &item["label"]
            };
            format!("{name}:{}", label.as_str().unwrap_or_default())
        } else {
            name.clone()
        };
        let id = format!("rule:{name}");
        let status = rule_status(item).unwrap_or(UNMATCHED).to_owned();
        let obligation = matches!(status.as_str(), FIRED | MATCHED | UNMATCHED);
        let covered = status == FIRED;
        for known in [
            FIRED,
            MATCHED,
            UNMATCHED,
            OUT_OF_SCOPE,
            CLAIM_HELPER,
            INVARIANT,
            DECLARED_END,
            DELEGATED_DEPENDENCY,
            NO_COVERAGE_SIGNAL,
        ] {
            if status == known {
                *status_counts.entry(known).or_default() += 1;
            }
        }
        let templated = item["guard"]["krs"]["templates"].is_object();
        let mut touched = if obligation && !covered {
            ids(&item["uncounted"]["fired_by"])
        } else {
            Vec::new()
        };
        if status == UNMATCHED && !templated {
            touched.extend(ids(&item["uncounted"]["matched_by"]));
        }
        let touched = without(touched, &[]);
        if heating {
            heating_obligations += usize::from(obligation);
            heating_fired += usize::from(covered);
        } else if let Some(at) = at_of(item) {
            rule_ids.insert(at, id.clone());
        }
        item["id"] = json!(id);
        item["obligation"] = json!(obligation);
        item["covered"] = if obligation {
            json!(covered)
        } else {
            Value::Null
        };
        item["touched_only_by"] = json!(touched);
        let entered = ids(item["krs"]
            .get("matched_by")
            .filter(|_| templated)
            .unwrap_or(&item["matched_by"]));
        let (file, line) = position(item);
        let rewrite = item["rewrite"] == true;
        let rule_spelling = item["label"].as_str().map(str::to_owned).or_else(|| {
            Some(format!(
                "{}:{}",
                item["file"].as_str()?,
                item["start_line"].as_u64()?
            ))
        });
        let held_id = format!("requirement:{name}:held");
        let mut requirements = if obligation && item.get("guard").is_some() {
            requirements(&name, &id, item, &entered)
        } else {
            Vec::new()
        };
        // The unique-cause level, for a rule `[coverage] mcdc` selects whose condition states
        // requirements; the combinations stay only in the rows it reads them from.
        if !requirements.is_empty() && selects(&name) {
            requirements.extend(mcdc_requirements(&name, &id, item, &entered));
            mcdc_rules.push(id.clone());
        } else if !probe
            && let Some(guard) = item.get_mut("guard").and_then(Value::as_object_mut)
        {
            guard.remove("combinations");
        }
        if obligation && !covered && heating {
            targets.push(json!({
                "family": "rules",
                "item": id,
                "text": format!("{}{}", heating_target(item, status == MATCHED), touched_note(&touched, &open)),
                "file": file,
                "line": line,
                "programs": if status == MATCHED { entered.clone() } else { Vec::new() },
                "pattern": null,
                "fuzz": cover(&id),
            }));
        } else if obligation && !covered {
            let (text, job) = if status == MATCHED {
                let requirement = !waived_entries.contains_key(&held_id)
                    && requirements
                        .iter()
                        .any(|r| r["id"] == held_id.as_str() && r["covered"] == false);
                (
                    format!(
                        "a case where {name} is entered and its condition holds, so that its \
                         right-hand side is built on a path{}",
                        if requirement {
                            format!(" (requirement {held_id} is open)")
                        } else {
                            String::new()
                        }
                    ),
                    "--fired",
                )
            } else {
                (
                    format!("a case whose run reaches a state that {name} matches"),
                    "--matched",
                )
            };
            targets.push(json!({
                "family": "rules",
                "item": id,
                "text": format!("{text}{}", touched_note(&touched, &open)),
                "file": file,
                "line": line,
                "programs": if status == MATCHED { entered.clone() } else { Vec::new() },
                // A front end's template-matched sentence has a bare variable as its K left-hand
                // side, so the K text is no pattern of its match.
                "pattern": if status == UNMATCHED && !templated {
                    item["pattern"].clone()
                } else {
                    Value::Null
                },
                "fuzz": match (rewrite, &rule_spelling) {
                    (true, Some(rule)) => json!(format!("{fuzz} --template ID {job} {rule}")),
                    // An equation's firing (an instance that gave a result) is a coverage fact
                    // the rule jobs do not target.
                    _ => cover(&id),
                },
            }));
        }
        for requirement in &requirements {
            if requirement["covered"] == true {
                continue;
            }
            if requirement["level"] == MCDC {
                requirement_targets.push(json!({
                    "family": "requirements",
                    "item": requirement["id"],
                    "text": mcdc_target(&name, requirement),
                    "file": file,
                    "line": line,
                    "programs": entered,
                    "pattern": null,
                    "fuzz": null,
                }));
                continue;
            }
            let truth = requirement["truth"].as_str().unwrap_or_default();
            // The valuation that reaches the requirement's node with its truth: the nodes before
            // it with the truths that reach it, then the node.
            let valuation = |truth: &str| {
                let mut valuation = requirement["reaching"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|step| {
                        format!(
                            "{} {}",
                            step["text"].as_str().unwrap_or_default(),
                            step["truth"]
                        )
                    })
                    .collect::<Vec<_>>();
                valuation.push(format!(
                    "{} {truth}",
                    requirement["text"].as_str().unwrap_or_default()
                ));
                listed(&valuation)
            };
            let outcome = |words: &str| match requirement["node_truth"].as_str() {
                Some(node_truth) => format!(
                    "a case that enters {name} with its condition {words} ({})",
                    valuation(node_truth)
                ),
                None => format!("a case that enters {name} with its condition {words}"),
            };
            let text = match truth {
                "held" => outcome("holding"),
                "refuted" => outcome("false"),
                _ => format!("a case that enters {name} with {}", valuation(truth)),
            };
            let touched = ids(&requirement["touched_only_by"]);
            requirement_targets.push(json!({
                "family": "requirements",
                "item": requirement["id"],
                "text": format!("{text}{}", touched_note(&touched, &open)),
                "file": file,
                "line": line,
                "programs": entered,
                "pattern": null,
                "fuzz": requirement["id"].as_str().map_or(Value::Null, cover),
            }));
        }
        requirement_items.extend(requirements);
    }
    let obligations = status_counts.get(FIRED).copied().unwrap_or(0)
        + status_counts.get(MATCHED).copied().unwrap_or(0)
        + status_counts.get(UNMATCHED).copied().unwrap_or(0);
    let fired = status_counts.get(FIRED).copied().unwrap_or(0);
    let count = |status: &str| status_counts.get(status).copied().unwrap_or(0);
    let requirement_covered = requirement_items
        .iter()
        .filter(|item| item["covered"] == true)
        .count();
    let requirement_obligations = requirement_items.len();
    let requirement_undecided = requirement_items
        .iter()
        .filter(|item| item["status"] == UNDECIDED)
        .count();
    let rules = &mut document["families"]["rules"];
    rules["obligations"] = json!(obligations);
    rules["covered"] = json!(fired);
    rules["measure"] = measure(fired, obligations);
    rules["counts"] = json!({
        "fired": count(FIRED),
        "matched": count(MATCHED),
        "unmatched": count(UNMATCHED),
        "out_of_scope": count(OUT_OF_SCOPE),
        "claim_helper": count(CLAIM_HELPER),
        "invariant": count(INVARIANT),
        "no_coverage_signal": count(NO_COVERAGE_SIGNAL),
        "heating": {"obligations": heating_obligations, "fired": heating_fired},
    });
    // Only a definition that declares ends has such equations, so a document of one that
    // declares none keeps its counts.
    if count(DECLARED_END) > 0 {
        rules["counts"]["declared_end"] = json!(count(DECLARED_END));
    }
    if count(DELEGATED_DEPENDENCY) > 0 {
        rules["counts"]["delegated_dependency"] = json!(count(DELEGATED_DEPENDENCY));
    }
    let families = &mut document["families"];
    families["requirements"] = json!({
        "tier": 1,
        "obligations": requirement_obligations,
        "covered": requirement_covered,
        "measure": measure(requirement_covered, requirement_obligations),
        "counts": {
            "covered": requirement_covered,
            "open": requirement_obligations - requirement_covered - requirement_undecided,
        },
        "items": requirement_items,
    });
    if mcdc_on {
        let level = requirement_items
            .iter()
            .filter(|item| item["level"] == MCDC)
            .collect::<Vec<_>>();
        let requirements = &mut families["requirements"];
        requirements["counts"]["undecided"] = json!(requirement_undecided);
        requirements["mcdc"] = json!({
            "rules": mcdc_rules,
            "obligations": level.len(),
            "covered": level.iter().filter(|item| item["covered"] == true).count(),
        });
    }
    let (syntax_counts, syntax_targets) =
        derive_syntax(&mut families["syntax"], &rule_ids, &fuzz, &open);
    let parser_derived = if families["parser_productions"].is_object() {
        Some(derive_parser_productions(
            &mut families["parser_productions"],
            &open,
        ))
    } else {
        families["parser_productions"] = Value::Null;
        None
    };
    // An unreached flip waits on the reached truths that explain it; a unique-cause pair
    // explains no reach.
    let requirement_ids = requirement_items
        .iter()
        .filter(|item| item["covered"] == false && item["level"] != MCDC)
        .filter_map(|item| {
            Some((
                (
                    item["rule"].as_str()?.to_owned(),
                    item["node"].as_str()?.to_owned(),
                ),
                item["id"].as_str()?.to_owned(),
            ))
        })
        .fold(
            BTreeMap::<(String, String), Vec<String>>::new(),
            |mut ids, (key, id)| {
                ids.entry(key).or_default().push(id);
                ids
            },
        );
    // Borrow `rules.items` and `syntax.items` directly without deep-cloning them by temporarily
    // taking each target family out of `families` (`Map::remove`) and re-inserting it.
    let (window_derived, path_derived, equation_derived, flips) = {
        let families = document["families"]
            .as_object_mut()
            .expect("families is an object");
        let window_derived = if families
            .get("rule_windows")
            .is_some_and(Value::is_object)
        {
            let mut rw = families.remove("rule_windows").unwrap();
            let rules_slice = families
                .get("rules")
                .and_then(|r| r.get("items"))
                .and_then(Value::as_array)
                .map_or(&[][..], Vec::as_slice);
            let derived =
                windows::derive(&mut rw, rules_slice, &waived_entries, &named, !probe);
            families.insert("rule_windows".into(), rw);
            Some(derived)
        } else {
            families.insert("rule_windows".into(), Value::Null);
            None
        };
        let path_derived = if families
            .get("syntax_paths")
            .is_some_and(Value::is_object)
        {
            let mut sp = families.remove("syntax_paths").unwrap();
            let syntax_slice = families
                .get("syntax")
                .and_then(|s| s.get("items"))
                .and_then(Value::as_array)
                .map_or(&[][..], Vec::as_slice);
            let derived =
                paths::derive(&mut sp, syntax_slice, &waived_entries, &open, &named, !probe);
            families.insert("syntax_paths".into(), sp);
            Some(derived)
        } else {
            families.insert("syntax_paths".into(), Value::Null);
            None
        };
        let equation_derived = if families
            .get("equation_windows")
            .is_some_and(Value::is_object)
        {
            let mut ew = families.remove("equation_windows").unwrap();
            let rules_slice = families
                .get("rules")
                .and_then(|r| r.get("items"))
                .and_then(Value::as_array)
                .map_or(&[][..], Vec::as_slice);
            let derived =
                equations::derive(&mut ew, rules_slice, &waived_entries, &named, !probe);
            families.insert("equation_windows".into(), ew);
            Some(derived)
        } else {
            families.insert("equation_windows".into(), Value::Null);
            None
        };
        let mut flips_family = families.remove("flips").unwrap_or(Value::Null);
        let rule_names = families
            .get("rules")
            .and_then(|r| r.get("items"))
            .and_then(Value::as_array)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .filter_map(|item| {
                Some((
                    (item["module"].as_str()?.to_owned(), item["index"].as_u64()?),
                    item,
                ))
            })
            .collect::<BTreeMap<_, _>>();
        let flips = derive_flips(
            &mut flips_family,
            &rule_names,
            &requirement_ids,
            &fuzz,
            &waived_entries,
        );
        families.insert("flips".into(), flips_family);
        (window_derived, path_derived, equation_derived, flips)
    };
    targets.extend(requirement_targets);
    targets.extend(syntax_targets);
    if let Some((_, parser_targets)) = &parser_derived {
        targets.extend(parser_targets.iter().cloned());
    }
    if let Some(derived) = &window_derived {
        targets.extend(derived.targets.iter().cloned());
    }
    if let Some(derived) = &path_derived {
        targets.extend(derived.targets.iter().cloned());
    }
    if let Some(derived) = &equation_derived {
        targets.extend(derived.targets.iter().cloned());
    }
    targets.extend(flips.iter().map(|(_, target)| target.clone()));
    let applied = waive(document, &failed);
    apply_pending(document);
    targets.retain(|target| {
        target["item"]
            .as_str()
            .is_none_or(|id| !applied.waived.contains(id))
    });
    // A deep family's waived items over its whole universe, where every part a waiver names
    // stands (`waived_parts`): the count does not depend on what the listing holds.
    let mut exact = BTreeMap::<&str, usize>::new();
    for (family, open_key) in [
        ("rule_windows", windows::OPEN),
        ("syntax_paths", UNREACHED),
        ("equation_windows", equations::OPEN),
    ] {
        if let Some(waived) = exact_waived(&document["families"][family], &waived_entries) {
            let value = &mut document["families"][family];
            let total = value["obligations"]
                .as_u64()
                .map_or(0, |n| usize::try_from(n).unwrap_or(usize::MAX));
            let covered = value["covered"]
                .as_u64()
                .map_or(0, |n| usize::try_from(n).unwrap_or(usize::MAX));
            value["waived"] = json!(waived);
            if value["counts"].is_object() {
                value["counts"]["waived"] = json!(waived);
                value["counts"][open_key] = json!(total.saturating_sub(covered + waived));
            }
            exact.insert(family, waived);
        }
    }
    let waived_in = |family: &str| {
        exact
            .get(family)
            .or_else(|| applied.counts.get(family))
            .copied()
            .unwrap_or(0)
    };
    let per_family = |family: &str, covered: usize, obligations: usize| {
        let waived = waived_in(family);
        json!({
            "obligations": obligations,
            "covered": covered,
            "waived": waived,
            "open": obligations.saturating_sub(covered + waived),
        })
    };
    let mut per = Map::new();
    per.insert("rules".into(), per_family("rules", fired, obligations));
    per.insert(
        "requirements".into(),
        per_family("requirements", requirement_covered, requirement_obligations),
    );
    if let Some(derived) = &window_derived {
        per.insert(
            "rule_windows".into(),
            derived.counts.map_or_else(
                || json!({"obligations": null, "covered": null, "waived": 0, "open": null}),
                |(covered, obligations)| per_family("rule_windows", covered, obligations),
            ),
        );
    }
    per.insert(
        "syntax".into(),
        syntax_counts.map_or_else(
            || json!({"obligations": null, "covered": null, "waived": 0, "open": null}),
            |(covered, obligations)| per_family("syntax", covered, obligations),
        ),
    );
    if let Some((counts, _)) = &parser_derived {
        per.insert(
            "parser_productions".into(),
            counts.map_or_else(
                || json!({"obligations": null, "covered": null, "waived": 0, "open": null}),
                |(covered, obligations)| per_family("parser_productions", covered, obligations),
            ),
        );
    }
    if let Some(derived) = &path_derived {
        per.insert(
            "syntax_paths".into(),
            derived.counts.map_or_else(
                || json!({"obligations": null, "covered": null, "waived": 0, "open": null}),
                |(covered, obligations)| per_family("syntax_paths", covered, obligations),
            ),
        );
    }
    if let Some(derived) = &equation_derived {
        per.insert(
            "equation_windows".into(),
            derived.counts.map_or_else(
                || json!({"obligations": null, "covered": null, "waived": 0, "open": null}),
                |(covered, obligations)| per_family("equation_windows", covered, obligations),
            ),
        );
    }
    let family = &document["families"]["flips"];
    if family["run"] == true {
        per.insert(
            "flips".into(),
            per_family(
                "flips",
                family["covered"].as_u64().unwrap_or(0) as usize,
                family["counted"].as_u64().unwrap_or(0) as usize,
            ),
        );
    }
    let covered = per
        .values()
        .filter_map(|counts| counts["covered"].as_u64())
        .sum::<u64>();
    let mut summary = summary_programs;
    summary["covered"] = json!(covered);
    summary["waived"] = json!(applied.waived.len());
    // An open frontier item a deep family's listing leaves out is still a target to meet.
    let unlisted = window_derived
        .as_ref()
        .map_or(0, |derived| derived.unlisted)
        + path_derived.as_ref().map_or(0, |derived| derived.unlisted)
        + equation_derived
            .as_ref()
            .map_or(0, |derived| derived.unlisted);
    summary["open"] = json!(targets.len() + unlisted);
    summary["per_family"] = Value::Object(per);
    summary["lapsed_waivers"] = json!(applied.lapsed);
    summary["waived_by_standing"] = waived_by_standing(document);
    summary["failed_waivers"] = json!(applied.failed);
    summary["invariant_runs"] = if document[INVARIANT_RUNS].is_object() {
        document[INVARIANT_RUNS].clone()
    } else {
        json!({"run": 0, "cached": 0})
    };
    if let Some(by_package) = by_package_summary(document) {
        summary["by_package"] = by_package;
    }
    document["targets"] = Value::Array(targets);
    document["summary"] = summary;
}

/// Per-package breakdown of the rules family when annotated items span more than one distinct
/// KRS package (`krs.package`), so layered definitions always surface own vs. dependency rule
/// progress. Returns `None` when fewer than two distinct packages appear, keeping single-package
/// and raw K documents byte-identical.
fn by_package_summary(document: &Value) -> Option<Value> {
    #[derive(Default)]
    struct Counts {
        obligations: usize,
        covered: usize,
        waived: usize,
        delegated: usize,
    }
    let items = document["families"]["rules"]["items"].as_array()?;
    let mut by_package = BTreeMap::<String, Counts>::new();
    for item in items {
        let Some(package) = item["krs"]["package"].as_str() else {
            continue;
        };
        let entry = by_package.entry(package.to_owned()).or_default();
        if item["obligation"] == true {
            entry.obligations += 1;
            if item["covered"] == true {
                entry.covered += 1;
            } else if item["status"] == WAIVED {
                entry.waived += 1;
            }
        } else if item["status"] == DELEGATED_DEPENDENCY {
            entry.delegated += 1;
        }
    }
    if by_package.len() <= 1 {
        return None;
    }
    Some(Value::Object(
        by_package
            .into_iter()
            .map(|(package, counts)| {
                (
                    package,
                    json!({
                        "obligations": counts.obligations,
                        "covered": counts.covered,
                        "waived": counts.waived,
                        "open": counts
                            .obligations
                            .saturating_sub(counts.covered + counts.waived),
                        "delegated": counts.delegated,
                    }),
                )
            })
            .collect(),
    ))
}

/// The families whose items an obligation waiver can name, in target order.
pub(crate) const WAIVABLE: [&str; 8] = [
    "rules",
    "requirements",
    "syntax",
    "parser_productions",
    "rule_windows",
    "syntax_paths",
    "equation_windows",
    "flips",
];

/// The obligation waivers a document's settings state (`settings.waivers`), by item id: what a
/// waived item carries as its `waiver`, `{cites, reason, ticket}`.
fn waived_entries(document: &Value) -> BTreeMap<String, Value> {
    document["settings"]["waivers"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|entry| {
            Some((
                entry["item"].as_str()?.to_owned(),
                json!({
                    "cites": entry["cites"],
                    "reason": entry["reason"].as_str()?,
                    "ticket": entry["ticket"],
                }),
            ))
        })
        .collect()
}

/// The invariant each obligation waiver a document's settings state names, by item id; a waiver
/// that names none is absent.
fn waiver_invariants(document: &Value) -> BTreeMap<String, String> {
    document["settings"]["waivers"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|entry| {
            Some((
                entry["item"].as_str()?.to_owned(),
                entry["invariant"].as_str()?.to_owned(),
            ))
        })
        .collect()
}

/// The failed waivers of a document's checks, by item id: the check that fails each and its
/// detail, the connection where it fails ([`WAIVER_CHECKS`]), else the evidence where it fails,
/// else the citation where a cite is no obligation of the definition ([`WAIVER_CITATIONS`]).
fn failed_waivers(document: &Value) -> BTreeMap<String, (&'static str, String)> {
    let mut failed = invariant_failures(document);
    for (id, detail) in document[WAIVER_CITATIONS].as_object().into_iter().flatten() {
        if let Some(detail) = detail.as_str() {
            failed
                .entry(id.clone())
                .or_insert_with(|| (CHECK_CITATION, detail.to_owned()));
        }
    }
    failed
}

/// The waivers whose invariant's checks ([`WAIVER_CHECKS`]) refute them, by item id
/// ([`failed_waivers`]).
fn invariant_failures(document: &Value) -> BTreeMap<String, (&'static str, String)> {
    document[WAIVER_CHECKS]
        .as_object()
        .into_iter()
        .flatten()
        .filter_map(|(id, check)| {
            // Both checks evaluate the invariant as a function: one not shown to be one refutes
            // nothing, since another choice of matching could give it another value there.
            let failed = if check["function"]["status"] == FUNCTION_NOT_SHOWN {
                return None;
            } else if check["connection"]["status"] == CONNECTION_FAILS {
                (
                    CHECK_CONNECTION,
                    check["connection"]["reason"]
                        .as_str()
                        .unwrap_or_default()
                        .to_owned(),
                )
            } else if check["evidence"]["status"] == EVIDENCE_FAILS {
                (CHECK_EVIDENCE, evidence_failure(check))
            } else {
                return None;
            };
            Some((id.clone(), failed))
        })
        .collect()
}

/// Where a waived item's evidence fails, in words: the invariant is false at a state of a
/// program's run.
fn evidence_failure(check: &Value) -> String {
    let failure = &check["evidence"]["failure"];
    let at = match failure["at"].as_str() {
        Some("initial") => "at its initial state".to_owned(),
        Some("end") => format!("at its end {}", failure["index"]),
        _ => format!(
            "before the step of `{}` at its arrival {}",
            failure["rule"].as_str().unwrap_or("?"),
            failure["index"]
        ),
    };
    let cells = failure["cells"]
        .as_array()
        .map(|cells| {
            format!(
                ", where the cells hold {}",
                cells
                    .iter()
                    .filter_map(Value::as_str)
                    .collect::<Vec<_>>()
                    .join(" and ")
            )
        })
        .unwrap_or_default();
    format!(
        "the invariant `{}` is false in the run of the program `{}`, {at}{cells}, so it is no \
         invariant of the definition",
        check["invariant"].as_str().unwrap_or("?"),
        failure["program"].as_str().unwrap_or("?"),
    )
}

/// A waived item's `waiver_check`, what its reason rests on (module documentation, "Waived
/// obligations"): the standing [`STANDING_TEXT`] where its waiver names no invariant; under the
/// invariant `invariant`, whether the invariant is shown to be a function, the connection and the
/// evidence `check` gives for the item ([`WAIVER_CHECKS`], `not-run` where none was asked), no
/// proof, and the standing: [`STANDING_UNCHECKED`] with the function's `reason` where it is not
/// shown to be one, else [`STANDING_CHECKED_ON_RUNS`] where the connection holds and the
/// evidence holds, [`STANDING_CONNECTED`] where the connection holds and the evidence is
/// vacuous, else [`STANDING_UNCHECKED`] with its `reason`. A refuted waiver has no
/// `waiver_check`.
fn waiver_check(invariant: Option<&String>, check: Option<&Value>) -> Value {
    match invariant {
        None => json!({"standing": STANDING_TEXT}),
        Some(name) => {
            let not_run = || json!({"status": CHECK_NOT_RUN});
            let function = check
                .map(|check| check["function"].clone())
                .filter(Value::is_object)
                .unwrap_or_else(not_run);
            let connection = check.map_or_else(not_run, |check| check["connection"].clone());
            let evidence = check
                .map(|check| check["evidence"].clone())
                .filter(Value::is_object)
                .unwrap_or_else(not_run);
            let (standing, reason) = if function["status"] == FUNCTION_NOT_SHOWN {
                (
                    STANDING_UNCHECKED,
                    function["reason"].as_str().map(str::to_owned),
                )
            } else if connection["status"] != CONNECTION_HOLDS {
                (
                    STANDING_UNCHECKED,
                    Some(format!(
                        "the connection is {}: {}",
                        connection["status"].as_str().unwrap_or(CHECK_NOT_RUN),
                        connection["reason"]
                            .as_str()
                            .unwrap_or("no connection was asked")
                    )),
                )
            } else if evidence["status"] == EVIDENCE_HOLDS {
                (STANDING_CHECKED_ON_RUNS, None)
            } else if evidence["status"] == EVIDENCE_VACUOUS {
                (STANDING_CONNECTED, None)
            } else {
                (
                    STANDING_UNCHECKED,
                    Some(format!(
                        "the connection holds, and the evidence on runs is {}: {}",
                        evidence["status"].as_str().unwrap_or(CHECK_NOT_RUN),
                        evidence["reason"]
                            .as_str()
                            .unwrap_or("no evidence was read")
                    )),
                )
            };
            json!({
                "invariant": name,
                "standing": standing,
                "reason": reason,
                "function": function,
                "connection": connection,
                "evidence": evidence,
                "proof": null,
            })
        }
    }
}

/// The number of waived items of each standing (the summary's `waived_by_standing`, keyed by
/// [`STANDINGS`] with `_` for `-`): every item of an arguable family whose status is [`WAIVED`],
/// so that the numbers add up to the summary's `waived`.
fn waived_by_standing(document: &Value) -> Value {
    let mut counts = STANDINGS.map(|standing| (standing, 0_u64));
    for family in WAIVABLE {
        for item in document["families"][family]["items"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|item| item["status"] == WAIVED)
        {
            let standing = item["waiver_check"]["standing"]
                .as_str()
                .unwrap_or(STANDING_TEXT);
            if let Some((_, count)) = counts.iter_mut().find(|(known, _)| *known == standing) {
                *count += 1;
            }
        }
    }
    Value::Object(
        counts
            .into_iter()
            .map(|(standing, count)| (standing.replace('-', "_"), json!(count)))
            .collect(),
    )
}

/// Undo [`waive`] on the items [`derive`] keeps from one application to the next (the rules',
/// the syntax family's and the flips'; the requirements are rebuilt), so that deriving twice
/// gives what deriving once does.
fn unwaive(document: &mut Value) {
    for family in WAIVABLE {
        let Some(items) = document
            .get_mut("families")
            .and_then(|families| families.get_mut(family))
            .and_then(|family| family.get_mut("items"))
            .and_then(Value::as_array_mut)
        else {
            continue;
        };
        for item in items.iter_mut().filter_map(Value::as_object_mut) {
            if let Some(status) = item.remove("unwaived_status") {
                item.insert("status".into(), status);
            }
            item.remove("waiver");
            item.remove("waived_by");
            item.remove("waiver_lapsed");
            item.remove("waiver_check");
            item.remove("waiver_failed");
            item.remove("pending");
        }
    }
    if let Some(flips) = document
        .get_mut("families")
        .and_then(|families| families.get_mut("flips"))
        .and_then(Value::as_object_mut)
    {
        flips.remove("pending");
    }
}

/// What [`waive`] applied: the ids now `waived`, their number per family, the lapsed waivers
/// (`{family, item, reason}`) and the failed ones (`{family, item, check, detail}`), in family
/// then item order.
struct Applied {
    waived: BTreeSet<String>,
    counts: BTreeMap<&'static str, usize>,
    lapsed: Vec<Value>,
    failed: Vec<Value>,
}

/// Apply the obligation waivers of the document's settings to the derived items of `document` (module
/// documentation, "Waived obligations"). Every item a waiver names carries the waiver as
/// `waiver` (`{cites, reason, ticket}`). An open obligation a waiver names takes status [`WAIVED`], keeps
/// the status it had as `unwaived_status`, and its `waiver_check`; it stays in its family's
/// obligations, is not covered, and gives no target. A waiver naming an item that is covered, or
/// that is no obligation, has lapsed (`waiver_lapsed`, [`NEEDLESS_COVERED`] or
/// [`NEEDLESS_NOT_OBLIGATION`]): the item keeps its status, and the summary lists it, since a
/// waiver kept on a covered item would turn the item's next regression into `waived` instead of
/// `open`. An open obligation whose waiver a check failed (`failed`, its detail by id) keeps its
/// status and carries `waiver_failed` (`{check, detail}`), and the summary lists it: the waiver
/// stands in for nothing, and the item gives its target. A failed citation of a waiver whose item
/// is not open is no failure: the waiver has lapsed whatever it cites. Each family's counts gain
/// `waived`, taken from the status the item had.
fn waive(document: &mut Value, failed: &BTreeMap<String, (&'static str, String)>) -> Applied {
    use crate::flips::{
        DISTINGUISHED, UNDISTINGUISHED, UNKNOWN as FLIP_UNKNOWN, UNREACHED as FLIP_UNREACHED,
    };
    let mut applied = Applied {
        waived: BTreeSet::new(),
        counts: BTreeMap::new(),
        lapsed: Vec::new(),
        failed: Vec::new(),
    };
    let invariants = waiver_invariants(document);
    let checks = document[WAIVER_CHECKS].clone();
    let all = waived_entries(document);
    for family in WAIVABLE {
        let value = &mut document["families"][family];
        if family == "flips" && value["run"] != true {
            continue;
        }
        let Some(items) = value.get_mut("items").and_then(Value::as_array_mut) else {
            continue;
        };
        let mut waived_from = Vec::<(String, Value)>::new();
        for item in items.iter_mut() {
            let Some(id) = item["id"].as_str().map(str::to_owned) else {
                continue;
            };
            let Some(waiver) = all.get(&id) else {
                continue;
            };
            let status = item["status"].clone();
            let (open, covered) = if family == "flips" {
                let status = status.as_str().unwrap_or_default();
                (
                    matches!(status, UNDISTINGUISHED | FLIP_UNREACHED | FLIP_UNKNOWN),
                    status == DISTINGUISHED,
                )
            } else {
                (
                    item["obligation"] != false && item["covered"] == false,
                    item["covered"] == true,
                )
            };
            item["waiver"] = waiver.clone();
            if let Some((check, detail)) = failed
                .get(&id)
                .filter(|(check, _)| *check != CHECK_CITATION || open)
            {
                item["waiver_failed"] = json!({"check": check, "detail": detail});
                applied.failed.push(json!({
                    "family": family,
                    "item": id,
                    "check": check,
                    "detail": detail,
                }));
                continue;
            }
            if open {
                item["unwaived_status"] = status.clone();
                item["status"] = json!(WAIVED);
                item["waiver_check"] = waiver_check(invariants.get(&id), checks.get(&id));
                applied.waived.insert(id.clone());
                *applied.counts.entry(family).or_default() += 1;
                waived_from.push((id, status));
            } else {
                let reason = if covered {
                    NEEDLESS_COVERED
                } else {
                    NEEDLESS_NOT_OBLIGATION
                };
                item["waiver_lapsed"] = json!(reason);
                applied
                    .lapsed
                    .push(json!({"family": family, "item": id, "reason": reason}));
            }
        }
        // The kind of each waived syntax / parser_productions item, for the counts by kind.
        let kinds = items
            .iter()
            .filter(|item| item["status"] == WAIVED)
            .map(|item| item["kind"].as_str() == Some(FIELD_VALUE))
            .collect::<Vec<_>>();
        let waived_tokens = items
            .iter()
            .filter(|item| item["status"] == WAIVED)
            .map(|item| item["kind"].as_str() == Some(TOKEN))
            .collect::<Vec<_>>();
        // A window waived by a part it contains (`waived_by`, `windows::derive`) is waived with
        // no waiver of its own.
        // Its reason is the part's waiver's, and so is what the reason rests on.
        for item in items
            .iter_mut()
            .filter(|item| item["waived_by"].is_string())
        {
            let by = item["waived_by"].as_str().unwrap_or_default();
            item["waiver_check"] = waiver_check(invariants.get(by), checks.get(by));
            if let Some(id) = item["id"].as_str() {
                applied.waived.insert(id.to_owned());
                *applied.counts.entry(family).or_default() += 1;
            }
        }
        let waived = applied.counts.get(family).copied().unwrap_or(0);
        value["waived"] = json!(waived);
        let counts = &mut value["counts"];
        if !counts.is_object() {
            continue;
        }
        counts["waived"] = json!(waived);
        // The status each waived item had leaves its count.
        let less = |counts: &mut Value, key: &str| {
            if let Some(n) = counts[key].as_u64() {
                counts[key] = json!(n.saturating_sub(1));
            }
        };
        for (_, status) in &waived_from {
            match family {
                "rules" | "flips" => {
                    if let Some(status) = status.as_str() {
                        less(counts, &status.replace('-', "_"));
                    }
                }
                "requirements" => less(counts, status.as_str().unwrap_or("open")),
                "rule_windows" | "equation_windows" => less(counts, windows::OPEN),
                _ => less(counts, "unreached"),
            }
        }
        if family == "syntax" {
            for kind_key in ["productions", "field_values"] {
                counts[kind_key]["waived"] = json!(0);
            }
            for field_value in kinds {
                let key = if field_value {
                    "field_values"
                } else {
                    "productions"
                };
                let n = counts[key]["waived"].as_u64().unwrap_or(0);
                counts[key]["waived"] = json!(n + 1);
            }
        } else if family == "parser_productions" {
            for kind_key in ["productions", "tokens"] {
                counts[kind_key]["waived"] = json!(0);
            }
            for is_token in waived_tokens {
                let key = if is_token { "tokens" } else { "productions" };
                let n = counts[key]["waived"].as_u64().unwrap_or(0);
                counts[key]["waived"] = json!(n + 1);
            }
        }
    }
    applied
}

/// Apply `[[coverage.pending]]` entries from `settings.pending` to `families.flips.items[]` when
/// the flips family ran (`run == true`), mirroring `crate::report::pending_expectation` for
/// authored mutations:
///
/// - `status == "refused"`, `kink_status == "not-admitted"`, `reason == "consistency-open"`:
///   outcome `pending` (status 0). The flip keeps its `refused` status and `consistency-open`
///   reason (no fake verdict, still excluded from `counted`), carries `pending`, and is listed in
///   `families.flips.pending.rows`.
/// - A verdict (`distinguished`, `undistinguished`, `equivalent`): outcome `lapsed` (status 1).
///   The consistency check decided the flip, so the ticket appears to have landed and the entry
///   should be dropped (`families.flips.pending.lapsed`).
/// - Any other status or refusal reason (`inconsistent-mutant`, `not-judged`, `invalid-mutation`,
///   `unreached`, `unknown`, ...): outcome `not-pending` (status 1, or 2 where `kink_status` is
///   `error`), listed in `families.flips.pending.not_pending`.
///
/// Absent where `settings.pending` is empty or the flips family did not run, so documents without
/// `[[coverage.pending]]` are unchanged byte for byte.
fn apply_pending(document: &mut Value) {
    use crate::flips::{DISTINGUISHED, EQUIVALENT, REFUSED, UNDISTINGUISHED};
    use crate::report::PendingOutcome;

    let markers: Vec<(String, String, String)> = document["settings"]["pending"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|entry| {
            Some((
                entry["flip"].as_str()?.to_owned(),
                entry["ticket"].as_str()?.to_owned(),
                entry["reason"].as_str()?.to_owned(),
            ))
        })
        .collect();
    if markers.is_empty() {
        return;
    }
    let Some(flips) = document
        .get_mut("families")
        .and_then(|families| families.get_mut("flips"))
        .and_then(Value::as_object_mut)
    else {
        return;
    };
    if flips.get("run").and_then(Value::as_bool) != Some(true) {
        return;
    }
    let mut rows = Vec::new();
    let mut lapsed = Vec::new();
    let mut not_pending = Vec::new();
    let mut matched = BTreeSet::new();
    if let Some(items) = flips.get_mut("items").and_then(Value::as_array_mut) {
        for item in items.iter_mut() {
            let Some(id) = item["id"].as_str().map(str::to_owned) else {
                continue;
            };
            let Some((_, ticket, reason)) = markers.iter().find(|(flip, _, _)| flip == &id) else {
                continue;
            };
            matched.insert(id.clone());
            let status = item["status"].as_str().unwrap_or("no status").to_owned();
            let item_reason = item["reason"].as_str().map(str::to_owned);
            let open = status == REFUSED
                && item["kink_status"] == "not-admitted"
                && item_reason.as_deref() == Some(crate::cli::CONSISTENCY_OPEN);
            let (outcome, detail) = if open {
                (
                    PendingOutcome::Pending,
                    format!(
                        "pending on `{ticket}`: {reason}; k-rust's consistency check could not \
                         decide the flipped definition (consistency-open), and the ticket names \
                         the work that would let it decide"
                    ),
                )
            } else if matches!(status.as_str(), DISTINGUISHED | UNDISTINGUISHED | EQUIVALENT) {
                (
                    PendingOutcome::Lapsed,
                    format!(
                        "it is pending on `{ticket}`, but the flip now has a verdict ({status}): \
                         the ticket appears to have landed, so drop [[coverage.pending]]"
                    ),
                )
            } else {
                let actual = match item_reason.as_deref() {
                    Some(why) if !why.is_empty() => format!("{status} ({why})"),
                    _ => status.clone(),
                };
                (
                    PendingOutcome::NotPending,
                    format!(
                        "it is pending on `{ticket}`, which accounts only for a flip the \
                         consistency check could not decide (refused, consistency-open); this \
                         flip is {actual}"
                    ),
                )
            };
            item["pending"] = json!({
                "ticket": ticket,
                "reason": reason,
                "outcome": outcome.as_str(),
                "detail": detail,
            });
            match outcome {
                PendingOutcome::Pending => rows.push(json!({"id": id, "ticket": ticket})),
                PendingOutcome::Lapsed => {
                    lapsed.push(json!({"id": id, "ticket": ticket, "status": status}));
                }
                PendingOutcome::NotPending => {
                    not_pending.push(json!({
                        "id": id,
                        "ticket": ticket,
                        "status": status,
                        "reason": item_reason,
                    }));
                }
            }
        }
    }
    // Fail closed if a synthetic document passed directly to `derive` names a flip absent from
    // `items` (in live runs `stale_pending` refuses this before mutants run). Under `--only`,
    // unselected flips are intentionally absent from `items` and their pending markers are
    // skipped rather than reported missing.
    let selected_only: Option<BTreeSet<&str>> = flips
        .get("only")
        .and_then(Value::as_array)
        .map(|only| only.iter().filter_map(Value::as_str).collect());
    for (flip, ticket, _) in &markers {
        if selected_only
            .as_ref()
            .is_some_and(|only| !only.contains(flip.as_str()))
        {
            continue;
        }
        if !matched.contains(flip) {
            not_pending.push(json!({
                "id": flip,
                "ticket": ticket,
                "status": null,
                "reason": "missing",
                "detail": format!(
                    "it is pending on `{ticket}`, but no flip with id `{flip}` is listed in this \
                     coverage document"
                ),
            }));
        }
    }
    flips.insert(
        "pending".into(),
        json!({
            "count": rows.len(),
            "rows": rows,
            "lapsed": lapsed,
            "not_pending": not_pending,
        }),
    );
}

/// Fill the derived part of the syntax family `family` ([`syntax_family`]), `rule_ids` naming
/// each rule by its sentence: each item's `id`, `obligation`, `covered` and `touched_only_by`,
/// the sentences that inspect and build it by rule id (`inspecting_rules`, `building_rules`), the
/// counts and the measure, productions and field values counted together and each apart. Returns
/// `(covered, obligations)` and the family's targets, in item order. A family whose syntax facts
/// could not be read (its `reason`) has no universe to count: its counts and measure are null,
/// and so is the `(covered, obligations)` returned.
///
/// An item's name is its front end's (`krs.item`) where it gave one, else its K label. Every item
/// is an obligation, covered when its status is [`REACHED`]; an item a front end added (kind
/// [`FIELD_VALUE`]) states its own target text (`krs.target`), as only the front end knows the
/// inputs that reach a field's value.
fn derive_syntax(
    family: &mut Value,
    rule_ids: &BTreeMap<SentenceRef, String>,
    fuzz: &str,
    open: &BTreeSet<String>,
) -> (Option<(usize, usize)>, Vec<Value>) {
    let mut targets = Vec::new();
    if family["reason"].is_string() {
        for key in ["obligations", "covered", "measure", "counts"] {
            family[key] = Value::Null;
        }
        return (None, targets);
    }
    let Some(items) = family.get_mut("items").and_then(Value::as_array_mut) else {
        return (Some((0, 0)), targets);
    };
    let name_of = |item: &Value| {
        item["krs"]["item"]
            .as_str()
            .or_else(|| item["production"].as_str())
            .unwrap_or_default()
            .to_owned()
    };
    // An item's name, qualified by its sort where two items share a name, and further by its
    // symbol where two share both (two front-end names of one sort): one id per item.
    let names = items.iter().map(name_of).collect::<Vec<_>>();
    let mut counts = BTreeMap::<&str, usize>::new();
    for name in &names {
        *counts.entry(name.as_str()).or_default() += 1;
    }
    let qualified = items
        .iter()
        .zip(&names)
        .map(|(item, name)| {
            if counts[name.as_str()] > 1 {
                format!("{name}@{}", item["sort"].as_str().unwrap_or_default())
            } else {
                name.clone()
            }
        })
        .collect::<Vec<_>>();
    let mut qualified_counts = BTreeMap::<&str, usize>::new();
    for name in &qualified {
        *qualified_counts.entry(name.as_str()).or_default() += 1;
    }
    // Per kind, (covered, obligations).
    let mut by_kind = BTreeMap::<String, (usize, usize)>::new();
    let mut unique = BTreeMap::<String, usize>::new();
    for (item, qualified) in items.iter_mut().zip(&qualified) {
        let mut name = if qualified_counts[qualified.as_str()] > 1 {
            match item["symbol"].as_str() {
                Some(symbol) => format!("{qualified}@{symbol}"),
                None => qualified.clone(),
            }
        } else {
            qualified.clone()
        };
        // A front end's items that share a name, a sort and a symbol (or have none) are told
        // apart by their position among those that share it.
        let seen = unique.entry(name.clone()).or_default();
        *seen += 1;
        if *seen > 1 {
            name = format!("{name}#{seen}");
        }
        let id = format!("syntax:{name}");
        let covered = item["status"] == REACHED;
        let kind = item["kind"].as_str().unwrap_or(PRODUCTION).to_owned();
        let tally = by_kind.entry(kind.clone()).or_default();
        tally.1 += 1;
        if covered {
            tally.0 += 1;
        }
        let touched = if covered {
            Vec::new()
        } else {
            without(
                TOUCHES
                    .iter()
                    .flat_map(|way| ids(&item["uncounted"][*way]))
                    .collect(),
                &[],
            )
        };
        let rules_of = |key: &str| -> Vec<String> {
            let mut named = Vec::new();
            for at in item[key].as_array().into_iter().flatten().filter_map(at_of) {
                if let Some(id) = rule_ids.get(&at)
                    && !named.contains(id)
                {
                    named.push(id.clone());
                }
            }
            named
        };
        let (inspecting, building) = (rules_of("inspecting"), rules_of("building"));
        item["id"] = json!(id);
        item["obligation"] = json!(true);
        item["covered"] = json!(covered);
        item["touched_only_by"] = json!(touched);
        item["inspecting_rules"] = json!(inspecting);
        item["building_rules"] = json!(building);
        if covered {
            continue;
        }
        let text = if let Some(text) = item["krs"]["target"].as_str() {
            text.to_owned()
        } else {
            let mut text = format!(
                "a case in which a step takes {name} as an operand, or inspects or builds it"
            );
            if !inspecting.is_empty() {
                text.push_str(&format!("; {} inspect it", listed(&inspecting)));
            }
            if !building.is_empty() {
                text.push_str(&format!("; {} build it", listed(&building)));
            }
            if inspecting.is_empty() && building.is_empty() {
                text.push_str(
                    "; no rule writes it, so only a step that takes it as an operand reaches it",
                );
            }
            text
        };
        let (file, line) = position(item);
        let mut sentences = inspecting.clone();
        sentences.extend(
            building
                .iter()
                .filter(|id| !inspecting.contains(id))
                .cloned(),
        );
        // A production's facts are the definition's; a field value's are its front end's binder
        // (`binder`), without which no run's fact reaches it.
        let fuzzable = kind != FIELD_VALUE || item["binder"].is_object();
        targets.push(json!({
            "family": "syntax",
            "item": id,
            "text": format!("{text}{}", touched_note(&touched, open)),
            "file": file,
            "line": line,
            "programs": [],
            "rules": sentences,
            "pattern": null,
            "fuzz": if fuzzable {
                json!(format!("{fuzz} --template ID --cover {}", shell_word(&id)))
            } else {
                Value::Null
            },
        }));
    }
    let (covered, obligations) = by_kind
        .values()
        .fold((0, 0), |(c, o), (kc, ko)| (c + kc, o + ko));
    let tally = |kind: &str| {
        let (covered, obligations) = by_kind.get(kind).copied().unwrap_or_default();
        json!({"obligations": obligations, "covered": covered})
    };
    family["obligations"] = json!(obligations);
    family["covered"] = json!(covered);
    family["measure"] = measure(covered, obligations);
    family["counts"] = json!({
        "reached": covered,
        "unreached": obligations - covered,
        "productions": tally(PRODUCTION),
        "field_values": tally(FIELD_VALUE),
    });
    (Some((covered, obligations)), targets)
}

/// Fill the derived part of `families.parser_productions`: stable `parser:<name>` ids (using
/// KRS item name, K label, or `<sort>:token`, disambiguated by `@<sort>` and content-addressed
/// `@<identity[..8]>`), `obligation`, `covered`, `touched_only_by`, counts, measure, and one
/// target per unreached grammar production.
fn derive_parser_productions(
    family: &mut Value,
    open: &BTreeSet<String>,
) -> (Option<(usize, usize)>, Vec<Value>) {
    let mut targets = Vec::new();
    let Some(items) = family.get_mut("items").and_then(Value::as_array_mut) else {
        return (Some((0, 0)), targets);
    };
    let mut unlabeled_tokens_by_sort = BTreeMap::<String, usize>::new();
    for item in items.iter() {
        if item["krs"]["item"].is_null() && item["production"].is_null() {
            let sort = item["sort"].as_str().unwrap_or_default().to_owned();
            *unlabeled_tokens_by_sort.entry(sort).or_default() += 1;
        }
    }
    let name_of = |item: &Value| {
        if let Some(name) = item["krs"]["item"]
            .as_str()
            .or_else(|| item["production"].as_str())
        {
            return name.to_owned();
        }
        let sort = item["sort"].as_str().unwrap_or_default();
        if unlabeled_tokens_by_sort.get(sort).copied().unwrap_or(0) > 1 {
            let ident = item["identity"].as_str().unwrap_or_default();
            let short = &ident[..ident.len().min(8)];
            format!("{sort}:token:{short}")
        } else {
            format!("{sort}:token")
        }
    };
    let names = items.iter().map(name_of).collect::<Vec<_>>();
    let mut counts = BTreeMap::<&str, usize>::new();
    for name in &names {
        *counts.entry(name.as_str()).or_default() += 1;
    }
    let qualified = items
        .iter()
        .zip(&names)
        .map(|(item, name)| {
            if counts[name.as_str()] > 1 {
                format!("{name}@{}", item["sort"].as_str().unwrap_or_default())
            } else {
                name.clone()
            }
        })
        .collect::<Vec<_>>();
    let mut qualified_counts = BTreeMap::<&str, usize>::new();
    for name in &qualified {
        *qualified_counts.entry(name.as_str()).or_default() += 1;
    }
    let short_names = items
        .iter()
        .zip(&qualified)
        .map(|(item, qualified)| {
            if qualified_counts[qualified.as_str()] > 1 {
                let ident = item["identity"].as_str().unwrap_or_default();
                let short = &ident[..ident.len().min(8)];
                format!("{qualified}@{short}")
            } else {
                qualified.clone()
            }
        })
        .collect::<Vec<_>>();
    let mut short_counts = BTreeMap::<&str, usize>::new();
    for name in &short_names {
        *short_counts.entry(name.as_str()).or_default() += 1;
    }
    let mut by_kind = BTreeMap::<String, (usize, usize)>::new();
    for (item, (qualified, short_name)) in items
        .iter_mut()
        .zip(qualified.iter().zip(&short_names))
    {
        let name = if short_counts[short_name.as_str()] > 1 {
            let ident = item["identity"].as_str().unwrap_or_default();
            format!("{qualified}@{ident}")
        } else {
            short_name.clone()
        };
        let id = format!("parser:{name}");
        let covered = item["status"] == REACHED;
        let kind = item["kind"].as_str().unwrap_or(PRODUCTION).to_owned();
        let tally = by_kind.entry(kind).or_default();
        tally.1 += 1;
        if covered {
            tally.0 += 1;
        }
        let touched = if covered {
            Vec::new()
        } else {
            without(ids(&item["uncounted"]), &[])
        };
        item["id"] = json!(id);
        item["obligation"] = json!(true);
        item["covered"] = json!(covered);
        item["touched_only_by"] = json!(touched);
        if covered {
            continue;
        }
        let prod_text = item["text"].as_str().unwrap_or_default();
        let text = format!(
            "a comparable case whose accepted parse uses {name} ({prod_text}){}",
            touched_note(&touched, open)
        );
        let (file, line) = position(item);
        targets.push(json!({
            "family": "parser_productions",
            "item": id,
            "text": text,
            "file": file,
            "line": line,
            "programs": [],
            "rules": [],
            "pattern": null,
            "fuzz": null,
        }));
    }
    let (covered, obligations) = by_kind
        .values()
        .fold((0, 0), |(c, o), (kc, ko)| (c + kc, o + ko));
    let tally = |kind: &str| {
        let (covered, obligations) = by_kind.get(kind).copied().unwrap_or_default();
        json!({"obligations": obligations, "covered": covered})
    };
    family["obligations"] = json!(obligations);
    family["covered"] = json!(covered);
    family["measure"] = measure(covered, obligations);
    family["counts"] = json!({
        "reached": covered,
        "unreached": obligations - covered,
        "productions": tally(PRODUCTION),
        "tokens": tally(TOKEN),
    });
    (Some((covered, obligations)), targets)
}

/// Fill the derived part of a flips family that ran ([`crate::flips`]): each item's
/// `sentences` (the rules it flips, by rule id, name and position) and each occurrence's
/// `rule`; an `unreached` item's `waits_on`, the open tier-1 obligations that explain it (the
/// open requirements of an operand node, else the rule); the counts, `covered` (distinguished),
/// `counted` (the obligations less the refused and equivalent ones, which no program can meet)
/// and the measure. Returns each open item's id and target, in item order: an undistinguished
/// flip asks for a case whose result the flip changes, naming the values of the atom the corpus
/// reached and the programs that reached it (the templates of a fuzz job, `fuzz --kill`); an
/// unreached one for a case that reaches it, naming its tier-1 obligations; an unknown one for a
/// comparable run of its mutant. A family that did not run is left as it is.
fn derive_flips(
    family: &mut Value,
    rules: &BTreeMap<(String, u64), &Value>,
    requirements: &BTreeMap<(String, String), Vec<String>>,
    fuzz: &str,
    waived: &BTreeMap<String, Value>,
) -> Vec<(String, Value)> {
    use crate::flips::{DISTINGUISHED, EQUIVALENT, REFUSED, UNDISTINGUISHED, UNKNOWN, UNREACHED};
    if family["run"] != true {
        return Vec::new();
    }
    let mut targets = Vec::new();
    let empty = Vec::new();
    let items = family
        .get_mut("items")
        .and_then(Value::as_array_mut)
        .map(std::mem::take)
        .unwrap_or_default();
    let mut derived = Vec::new();
    for mut item in items {
        let mut sentences = Vec::<Value>::new();
        let mut waits_on = Vec::<String>::new();
        // The values the corpus reached, per occurrence: `<truth> in <rule> (<programs>)`.
        let mut values = Vec::new();
        let mut reached_by = Vec::new();
        if let Some(occurrences) = item.get_mut("occurrences").and_then(Value::as_array_mut) {
            for occurrence in occurrences {
                let key = (
                    occurrence["module"].as_str().unwrap_or_default().to_owned(),
                    occurrence["index"].as_u64().unwrap_or(0),
                );
                let rule = rules.get(&key).copied();
                let id = rule.and_then(|rule| rule["id"].as_str()).map(str::to_owned);
                occurrence["rule"] = json!(id);
                if let (Some(rule), Some(id)) = (rule, &id)
                    && !sentences
                        .iter()
                        .any(|sentence| sentence["rule"] == id.as_str())
                {
                    let (file, line) = position(rule);
                    sentences.push(json!({
                        "rule": id, "name": rule_name(rule), "label": rule["label"],
                        "file": file, "line": line,
                    }));
                }
                let mut waits = id
                    .as_ref()
                    .zip(occurrence["path"].as_str())
                    .and_then(|(id, path)| requirements.get(&(id.clone(), path.to_owned())))
                    .unwrap_or(&empty)
                    .clone();
                if waits.is_empty()
                    && let Some(id) = &id
                {
                    waits.push(id.clone());
                }
                for wait in waits {
                    if !waits_on.contains(&wait) {
                        waits_on.push(wait);
                    }
                }
                let name = rule.map_or_else(|| "?".to_owned(), rule_name);
                for truth in ["true", "false"] {
                    let programs = ids(&occurrence[format!("{truth}_by")]);
                    if !programs.is_empty() {
                        values.push(format!("{truth} in {name} ({})", listed(&programs)));
                    }
                }
                reached_by.extend(ids(&occurrence["reached_by"]));
            }
        }
        if let Some(seeded) = item.get("sentences").and_then(Value::as_array) {
            for entry in seeded {
                if let Some(id) = entry["rule"].as_str() {
                    if !sentences.iter().any(|sentence| sentence["rule"] == id) {
                        sentences.push(entry.clone());
                    }
                    continue;
                }
                let (Some(module), Some(index)) =
                    (entry["module"].as_str(), entry["index"].as_u64())
                else {
                    continue;
                };
                let key = (module.to_owned(), index);
                let Some(rule) = rules.get(&key) else {
                    continue;
                };
                if rule["obligation"] == false {
                    continue;
                }
                let Some(id) = rule["id"].as_str() else {
                    continue;
                };
                if !sentences.iter().any(|sentence| sentence["rule"] == id) {
                    let (file, line) = position(rule);
                    sentences.push(json!({
                        "rule": id, "name": rule_name(rule), "label": rule["label"],
                        "file": file, "line": line,
                    }));
                }
            }
        }
        let names = sentences
            .iter()
            .filter_map(|sentence| sentence["name"].as_str().map(str::to_owned))
            .collect::<Vec<_>>();
        item["sentences"] = json!(sentences);
        let status = item["status"].as_str().unwrap_or_default().to_owned();
        item["waits_on"] = json!(if status == UNREACHED {
            waits_on.clone()
        } else {
            Vec::new()
        });
        let id = item["id"].as_str().unwrap_or_default().to_owned();
        let text = item["text"].as_str().unwrap_or_default().to_owned();
        let (changed, changes) = if item["operator"] == "bitflip" {
            ("toggled", "toggles")
        } else {
            ("negated", "negates")
        };
        let (file, line) = sentences.first().map_or((Value::Null, Value::Null), |s| {
            (s["file"].clone(), s["line"].clone())
        });
        let target = |text: String, programs: Vec<String>, fuzz: Value| {
            json!({
                "family": "flips", "item": id, "text": text, "file": file, "line": line,
                "programs": programs, "pattern": null, "fuzz": fuzz,
            })
        };
        let in_names = if names.is_empty() {
            String::new()
        } else {
            format!(" in {}", listed(&names))
        };
        match status.as_str() {
            UNDISTINGUISHED => {
                let values = if values.is_empty() {
                    String::new()
                } else {
                    format!("; the corpus reached it {}", listed(&values))
                };
                targets.push((
                    id.clone(),
                    target(
                        format!(
                            "a case whose result changes when {text} is {changed}{in_names}{values}"
                        ),
                        without(reached_by, &[]),
                        json!(format!("{fuzz} --template ID --kill {id}")),
                    ),
                ));
            }
            UNREACHED => targets.push((
                id.clone(),
                target(
                    format!(
                        "a case that reaches {text}{in_names}: no comparable program does, so \
                         no program can tell the flip apart ({})",
                        waiting(&waits_on, waived)
                    ),
                    Vec::new(),
                    Value::Null,
                ),
            )),
            UNKNOWN => targets.push((
                id.clone(),
                target(
                    format!(
                        "a comparable run of the mutant that {changes} {text}{in_names}: kink \
                         gave no verdict ({})",
                        no_verdict(&item)
                    ),
                    Vec::new(),
                    Value::Null,
                ),
            )),
            _ => {}
        }
        derived.push(item);
    }
    let count = |status: &str| {
        derived
            .iter()
            .filter(|item| item["status"] == status)
            .count()
    };
    let distinguished = count(DISTINGUISHED);
    let counted = derived.len() - count(REFUSED) - count(EQUIVALENT);
    let not_generated = family["not_generated"].as_array().map_or(0, Vec::len);
    family["counts"] = crate::flips::counts(&derived, not_generated);
    family["covered"] = json!(distinguished);
    family["counted"] = json!(counted);
    family["measure"] = measure(distinguished, counted);
    family["items"] = Value::Array(derived);
    targets
}

/// Why the kill search gave an `unknown` flip no verdict, as its target states it: the row's
/// `reason` where it has one (a cause of the whole search), else kink's status where it is not
/// `unknown` (`timeout`, `error`), then each executed program's cause (`causes`, `<program>:
/// <cause>`), joined by `; `. A row need carry none of them (an outcome cache's `unknown` entry
/// recorded with no cause is input, not an invariant), and the text then says that kink
/// recorded no cause, rather than invent one.
fn no_verdict(item: &Value) -> String {
    let mut parts = Vec::new();
    if let Some(reason) = item["reason"].as_str() {
        parts.push(reason.to_owned());
    } else if let Some(status) = item["kink_status"]
        .as_str()
        .filter(|status| *status != "unknown")
    {
        parts.push(status.to_owned());
    }
    for cause in item["causes"].as_array().into_iter().flatten() {
        if let (Some(program), Some(cause)) = (cause["program"].as_str(), cause["cause"].as_str()) {
            parts.push(format!("{program}: {cause}"));
        }
    }
    if parts.is_empty() {
        "kink recorded no cause".to_owned()
    } else {
        parts.join("; ")
    }
}

/// The tier-1 obligations an unreached flip waits on, as its target states them: the open ones,
/// then those an obligation waiver waives (`X open; Y waived`).
fn waiting(waits_on: &[String], waived: &BTreeMap<String, Value>) -> String {
    let (waived, open): (Vec<String>, Vec<String>) = waits_on
        .iter()
        .cloned()
        .partition(|id| waived.contains_key(id));
    let mut parts = Vec::new();
    if !open.is_empty() {
        parts.push(format!("{} open", listed(&open)));
    }
    if !waived.is_empty() {
        parts.push(format!("{} waived", listed(&waived)));
    }
    parts.join("; ")
}

/// What a family's line of the text rendering adds for its waived items: `, N waived`, or
/// nothing when none is waived.
fn waived_note(family: &Value) -> String {
    match family["waived"].as_u64() {
        Some(n) if n > 0 => format!(", {n} waived"),
        _ => String::new(),
    }
}

/// A measure as text: a percentage with one decimal, `-` without obligations.
fn percent(measure: &Value) -> String {
    measure
        .as_f64()
        .map_or_else(|| "-".to_owned(), |ratio| format!("{:.1}%", ratio * 100.0))
}

/// The `expectations:` line of the text rendering ([`text`]): the programs whose expectation is
/// `met`, `unmet`, `waived` (only where one is) and `inconclusive`, then the programs that state none (their row carries no
/// `expectation`: the case states no expectation its flow checks), so the four counts add up to
/// the programs. Every program that states one has a row with its `expectation` (a refused case's
/// is `inconclusive`), so none is stated and unchecked, as a mutation of the run document's
/// `expectations.unchecked` is. `None` where no program has an expectation: the line would say
/// only that none states one.
fn expectations_line(document: &Value) -> Option<String> {
    use crate::expect::ExpectationVerdict;
    let programs = document["programs"].as_array()?;
    let count = |verdict: &str| {
        programs
            .iter()
            .filter(|program| program["expectation"]["verdict"] == verdict)
            .count()
    };
    // `waived` (an expectation waiver's, `crate::expect::WAIVED`) is counted where a program is,
    // so a flow without one prints the line it printed.
    let waived = count(crate::expect::WAIVED);
    let verdicts = [
        ExpectationVerdict::Met.as_str(),
        ExpectationVerdict::Unmet.as_str(),
        crate::expect::WAIVED,
        ExpectationVerdict::Inconclusive.as_str(),
    ]
    .into_iter()
    .filter(|verdict| *verdict != crate::expect::WAIVED || waived > 0);
    let stating_none = programs
        .iter()
        .filter(|program| program.get("expectation").is_none_or(Value::is_null))
        .count();
    if stating_none == programs.len() {
        return None;
    }
    let counts = verdicts
        .map(|verdict| format!("{} {verdict}", count(verdict)))
        .collect::<Vec<_>>()
        .join(", ");
    let none = if stating_none == 1 {
        "1 program states none".to_owned()
    } else {
        format!("{stating_none} programs state none")
    };
    Some(format!("expectations: {counts}; {none}\n"))
}

/// Whether a coverage item is covered or a non-obligation (with no waiver/pending anomaly), and
/// should therefore be omitted from `families.*.items` in `--output summary-json`.
fn is_omitted_summary_item(item: &Value) -> bool {
    if item.get("waiver_lapsed").is_some() || item.get("waiver_failed").is_some() {
        return false;
    }
    if item["pending"]["outcome"]
        .as_str()
        .is_some_and(|outcome| outcome != "pending")
    {
        return false;
    }
    matches!(
        item["status"].as_str(),
        Some(
            FIRED
                | "covered"
                | REACHED
                | crate::flips::DISTINGUISHED
                | crate::flips::EQUIVALENT
                | OUT_OF_SCOPE
                | CLAIM_HELPER
                | INVARIANT
                | DECLARED_END
                | NO_COVERAGE_SIGNAL
                | DELEGATED_DEPENDENCY
        )
    )
}

/// Whether a top-level `programs[]` entry is clean (comparable, no incomplete end, no unmet or
/// lapsed expectation, no declared-end finding, no undefined steps, no short-circuit readings,
/// no specification diagnostics, no verify mismatch) and should be omitted from `programs` in
/// `--output summary-json`.
fn is_clean_summary_program(program: &Value) -> bool {
    if !ResultClass::can_kill(&program["class"]) {
        return false;
    }
    if crate::results::ends_incomplete(program) {
        return false;
    }
    if program.get("declared_end").is_some_and(|v| !v.is_null()) {
        return false;
    }
    if let Some(expectation) = program.get("expectation").filter(|v| !v.is_null()) {
        if expectation["verdict"].as_str() != Some("holds") {
            return false;
        }
        if expectation["waiver"]["outcome"]
            .as_str()
            .is_some_and(|outcome| outcome != "waived")
        {
            return false;
        }
    }
    if program.get("undefined_steps") == Some(&json!(true)) {
        return false;
    }
    if program
        .get("short_circuit_readings")
        .and_then(Value::as_array)
        .is_some_and(|readings| !readings.is_empty())
    {
        return false;
    }
    if program
        .get("specification_diagnostics")
        .and_then(Value::as_array)
        .is_some_and(|diags| !diags.is_empty())
    {
        return false;
    }
    if let Some(verify) = program.get("verify").filter(|v| !v.is_null())
        && verify.as_str() != Some("match")
    {
        return false;
    }
    true
}

/// Compact a derived coverage document in place for `--output summary-json` so its size is
/// O(open obligations + anomalies) rather than O(all rules + all programs):
///
/// - In every family's `items` array, omit covered and non-obligation items (recording the count
///   in `omitted_items`), keeping only open obligations, waived items, refused/unknown/error items,
///   and items with waiver/pending anomalies.
/// - On kept items and open targets, replace program-ID witness arrays with `*_count` integers and
///   drop heavy witness fields (`guard`, `binders`, `uncounted`, `touched_only_by`, `TOUCHES`,
///   `inspecting`, `building`, `witness`, `witnesses`).
/// - In `families.flips`, collapse `not_generated` into per-reason counts (`not_generated_counts`).
/// - On top-level `programs`, retain only non-clean/anomalous entries and record totals in
///   `programs_summary`.
/// - Preserve `summary` (including `by_package`), family `counts`, `assumptions`, `waivers`,
///   `expectations`, `lock`, `spec`, and `schema` intact.
pub fn compact(document: &mut Value) {
    if document["schema"] != COVERAGE_SCHEMA {
        return;
    }
    let replace_len = |object: &mut Map<String, Value>, array_key: &str, count_key: &str| {
        if let Some(value) = object.remove(array_key)
            && let Some(array) = value.as_array()
        {
            object.insert(count_key.to_owned(), json!(array.len()));
        }
    };
    let omit_covered = |family: &mut Map<String, Value>| {
        let Some(items) = family.get_mut("items").and_then(Value::as_array_mut) else {
            return;
        };
        let before = items.len();
        items.retain(|item| !is_omitted_summary_item(item));
        let removed = (before - items.len()) as u64;
        let prior = family
            .get("omitted_items")
            .and_then(Value::as_u64)
            .unwrap_or(0);
        family.insert("omitted_items".to_owned(), json!(prior + removed));
    };
    if let Some(targets) = document.get_mut("targets").and_then(Value::as_array_mut) {
        for target in targets.iter_mut().filter_map(Value::as_object_mut) {
            replace_len(target, "programs", "programs_count");
        }
    }
    if let Some(programs) = document.get_mut("programs").and_then(Value::as_array_mut) {
        let total = programs.len();
        let comparable = programs
            .iter()
            .filter(|program| ResultClass::can_kill(&program["class"]))
            .count();
        programs.retain(|program| !is_clean_summary_program(program));
        let omitted = total - programs.len();
        if document.get("programs_summary").is_none() {
            document["programs_summary"] = json!({
                "total": total,
                "comparable": comparable,
                "omitted": omitted,
            });
        }
    }
    let Some(families) = document.get_mut("families").and_then(Value::as_object_mut) else {
        return;
    };
    if let Some(rules) = families.get_mut("rules").and_then(Value::as_object_mut) {
        omit_covered(rules);
        if let Some(items) = rules.get_mut("items").and_then(Value::as_array_mut) {
            for item in items.iter_mut().filter_map(Value::as_object_mut) {
                replace_len(item, "matched_by", "matched_by_count");
                replace_len(item, "fired_by", "fired_by_count");
                item.remove("uncounted");
                item.remove("touched_only_by");
                item.remove("guard");
                item.remove("binders");
                if let Some(krs) = item.get_mut("krs").and_then(Value::as_object_mut) {
                    replace_len(krs, "matched_by", "matched_by_count");
                }
                if let Some(cool) = item
                    .get_mut("heating")
                    .and_then(|h| h.get_mut("cool"))
                    .and_then(Value::as_object_mut)
                {
                    replace_len(cool, "matched_by", "matched_by_count");
                    replace_len(cool, "fired_by", "fired_by_count");
                    cool.remove("uncounted");
                }
            }
        }
    }
    if let Some(requirements) = families
        .get_mut("requirements")
        .and_then(Value::as_object_mut)
    {
        omit_covered(requirements);
        if let Some(items) = requirements.get_mut("items").and_then(Value::as_array_mut) {
            for item in items.iter_mut().filter_map(Value::as_object_mut) {
                replace_len(item, "covered_by", "covered_by_count");
                replace_len(item, "entered_by", "entered_by_count");
                replace_len(item, "undecided_by", "undecided_by_count");
                replace_len(item, "truncated_by", "truncated_by_count");
                item.remove("witness");
                item.remove("touched_only_by");
            }
        }
    }
    if let Some(syntax) = families.get_mut("syntax").and_then(Value::as_object_mut) {
        syntax.remove("binders");
        omit_covered(syntax);
        if let Some(items) = syntax.get_mut("items").and_then(Value::as_array_mut) {
            for item in items.iter_mut().filter_map(Value::as_object_mut) {
                replace_len(item, "reached_by", "reached_by_count");
                item.remove("uncounted");
                item.remove("touched_only_by");
                item.remove("inspecting");
                item.remove("building");
                for key in TOUCHES {
                    item.remove(key);
                }
            }
        }
    }
    if let Some(parser) = families
        .get_mut("parser_productions")
        .and_then(Value::as_object_mut)
    {
        omit_covered(parser);
        if let Some(items) = parser.get_mut("items").and_then(Value::as_array_mut) {
            for item in items.iter_mut().filter_map(Value::as_object_mut) {
                replace_len(item, "reached_by", "reached_by_count");
                item.remove("uncounted");
                item.remove("touched_only_by");
            }
        }
    }
    for name in ["rule_windows", "syntax_paths", "equation_windows"] {
        let Some(family) = families.get_mut(name).and_then(Value::as_object_mut) else {
            continue;
        };
        omit_covered(family);
        if let Some(items) = family.get_mut("items").and_then(Value::as_array_mut) {
            for item in items.iter_mut().filter_map(Value::as_object_mut) {
                replace_len(item, "covered_by", "covered_by_count");
                if name == "syntax_paths" {
                    replace_len(item, "programs", "programs_count");
                }
                item.remove("uncounted");
                item.remove("touched_only_by");
            }
        }
        if let Some(outside) = family
            .get_mut("outside_universe")
            .and_then(Value::as_array_mut)
        {
            for entry in outside.iter_mut().filter_map(Value::as_object_mut) {
                replace_len(entry, "covered_by", "covered_by_count");
            }
        }
    }
    if let Some(flips) = families.get_mut("flips").and_then(Value::as_object_mut) {
        omit_covered(flips);
        if let Some(Value::Array(entries)) = flips.remove("not_generated") {
            let mut counts = BTreeMap::<String, u64>::new();
            for entry in entries {
                let reason = entry["reason"].as_str().unwrap_or("unknown").to_owned();
                *counts.entry(reason).or_default() += 1;
            }
            flips.insert("not_generated_counts".to_owned(), json!(counts));
        }
        if let Some(items) = flips.get_mut("items").and_then(Value::as_array_mut) {
            for item in items.iter_mut().filter_map(Value::as_object_mut) {
                if let Some(occurrences) =
                    item.get_mut("occurrences").and_then(Value::as_array_mut)
                {
                    for occ in occurrences.iter_mut().filter_map(Value::as_object_mut) {
                        replace_len(occ, "reached_by", "reached_by_count");
                        replace_len(occ, "true_by", "true_by_count");
                        replace_len(occ, "false_by", "false_by_count");
                        replace_len(occ, "undecided_by", "undecided_by_count");
                    }
                }
                item.remove("witnesses");
            }
        }
    }
}

/// The `--output text` rendering of a coverage document: the counts, the expectations' verdicts
/// where some program has an expectation ([`expectations_line`]), one line per family with covered /
/// obligations and the measure, the programs that cannot count, then one line per open target
/// with its position, its pattern and its fuzz hint. It is a reading aid, not a lock: its
/// wording may change without any coverage changing (`--output verdicts` is the lock format). The error names what
/// the document is when it is no coverage document.
pub fn text(document: &Value) -> Result<String, String> {
    if document["schema"] != COVERAGE_SCHEMA {
        return Err(format!(
            "--output text renders a coverage document, not {}",
            document["schema"]
                .as_str()
                .unwrap_or("a document with no schema")
        ));
    }
    let mut out = String::new();
    if document["lock"]["outcome"] == "refused" {
        out.push_str(&format!(
            "coverage: the coverage lock is refused: {}\n",
            document["lock"]["detail"].as_str().unwrap_or("no detail"),
        ));
        return Ok(out);
    }
    if document["spec"]["outcome"] == "refused" {
        out.push_str(&format!(
            "coverage: the specification is refused at stage {}, {}: {}\n",
            document["spec"]["stage"].as_str().unwrap_or("?"),
            document["spec"]["reason"].as_str().unwrap_or("?"),
            document["spec"]["detail"].as_str().unwrap_or("no detail"),
        ));
        return Ok(out);
    }
    let summary = &document["summary"];
    out.push_str(&format!(
        "coverage: {} covered, {} waived, {} open; {} programs, {} comparable{}\n",
        summary["covered"],
        summary["waived"],
        summary["open"],
        summary["programs"],
        summary["comparable"],
        summary["incomplete"]
            .as_u64()
            .map(|count| format!(" ({count} at an incomplete end, which cover nothing)"))
            .unwrap_or_default()
    ));
    if let Some(line) = expectations_line(document) {
        out.push_str(&line);
    }
    let families = &document["families"];
    for family in ["rules", "requirements"] {
        let value = &families[family];
        let what = if family == "rules" {
            "fired"
        } else {
            "covered"
        };
        out.push_str(&format!(
            "{family}: {} of {} {what} ({}){}",
            value["covered"],
            value["obligations"],
            percent(&value["measure"]),
            waived_note(value)
        ));
        if let Some(level) = value["mcdc"].as_object() {
            out.push_str(&format!(
                "; unique-cause: {} of {} covered, {} undecided",
                level["covered"], level["obligations"], value["counts"]["undecided"]
            ));
        }
        if family == "rules" {
            let counts = &value["counts"];
            let delegated_note = match counts["delegated_dependency"].as_u64() {
                Some(n) if n > 0 => format!(", {n} delegated dependency"),
                _ => String::new(),
            };
            out.push_str(&format!(
                "; {} matched, {} unmatched; heating {} of {} fired; not obligations: {} out of \
                 scope, {} claim helper, {} invariant, {} no coverage signal{delegated_note}",
                counts["matched"],
                counts["unmatched"],
                counts["heating"]["fired"],
                counts["heating"]["obligations"],
                counts["out_of_scope"],
                counts["claim_helper"],
                counts["invariant"],
                counts["no_coverage_signal"]
            ));
        }
        out.push('\n');
    }
    if let Some(by_package) = summary["by_package"].as_object() {
        let parts = by_package
            .iter()
            .map(|(pkg, counts)| {
                let mut part = format!(
                    "{pkg}: {}/{} covered",
                    counts["covered"], counts["obligations"]
                );
                if let Some(open) = counts["open"].as_u64()
                    && open > 0
                {
                    part.push_str(&format!(", {open} open"));
                }
                if let Some(waived) = counts["waived"].as_u64()
                    && waived > 0
                {
                    part.push_str(&format!(", {waived} waived"));
                }
                if let Some(delegated) = counts["delegated"].as_u64()
                    && delegated > 0
                {
                    part.push_str(&format!(", {delegated} delegated"));
                }
                part
            })
            .collect::<Vec<_>>()
            .join("; ");
        out.push_str(&format!("by_package: {parts}\n"));
    }
    let syntax = &families["syntax"];
    if let Some(reason) = syntax["reason"].as_str() {
        out.push_str(&format!("syntax: not read: {reason}\n"));
    } else if syntax.is_object() {
        let counts = &syntax["counts"];
        out.push_str(&format!(
            "syntax: {} of {} reached ({}){}; productions {} of {}, field values {} of {}",
            syntax["covered"],
            syntax["obligations"],
            percent(&syntax["measure"]),
            waived_note(syntax),
            counts["productions"]["covered"],
            counts["productions"]["obligations"],
            counts["field_values"]["covered"],
            counts["field_values"]["obligations"],
        ));
        out.push('\n');
    }
    let parser_productions = &families["parser_productions"];
    if parser_productions.is_object() {
        let counts = &parser_productions["counts"];
        out.push_str(&format!(
            "parser_productions: {} of {} reached ({}){}; productions {} of {}, tokens {} of {}\n",
            parser_productions["covered"],
            parser_productions["obligations"],
            percent(&parser_productions["measure"]),
            waived_note(parser_productions),
            counts["productions"]["covered"],
            counts["productions"]["obligations"],
            counts["tokens"]["covered"],
            counts["tokens"]["obligations"],
        ));
    }
    let windows = &families["rule_windows"];
    if let Some(reason) = windows["reason"].as_str() {
        out.push_str(&format!("rule_windows: not read: {reason}\n"));
    } else if windows.is_object() {
        let counts = &windows["counts"];
        let lengths = counts["by_length"]
            .as_object()
            .into_iter()
            .flatten()
            .map(|(length, count)| {
                format!(
                    "length {length} {} of {}",
                    count["covered"], count["obligations"]
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(
            "rule_windows: {} of {}{} covered ({}){}; {lengths}; {} on the frontier; may-follow \
             graph of {} rules, {} edges\n",
            windows["covered"],
            if windows["saturated"] == true {
                "at least "
            } else {
                ""
            },
            windows["obligations"],
            percent(&windows["measure"]),
            waived_note(windows),
            counts["frontier"],
            windows["nodes"],
            windows["edges"],
        ));
        if let Some(warning) = windows["warning"].as_str() {
            out.push_str(&format!("rule_windows: warning: {warning}\n"));
        }
    }
    let paths = &families["syntax_paths"];
    if let Some(reason) = paths["reason"].as_str() {
        out.push_str(&format!("syntax_paths: not read: {reason}\n"));
    } else if paths.is_object() {
        let counts = &paths["counts"];
        let lengths = counts["by_length"]
            .as_object()
            .into_iter()
            .flatten()
            .map(|(length, count)| {
                format!(
                    "length {length} {} of {}",
                    count["covered"], count["obligations"]
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(
            "syntax_paths: {} of {}{} reached ({}){}; {lengths}; joint field values {} of {}; {} \
             on the frontier; grammar graph of {} productions, {} edges\n",
            paths["covered"],
            if paths["saturated"] == true {
                "at least "
            } else {
                ""
            },
            paths["obligations"],
            percent(&paths["measure"]),
            waived_note(paths),
            counts["field_values"]["covered"],
            counts["field_values"]["obligations"],
            counts["frontier"],
            paths["productions"],
            paths["edges"],
        ));
        if let Some(warning) = paths["warning"].as_str() {
            out.push_str(&format!("syntax_paths: warning: {warning}\n"));
        }
    }
    let equations = &families["equation_windows"];
    if let Some(reason) = equations["reason"].as_str() {
        out.push_str(&format!("equation_windows: not read: {reason}\n"));
    } else if equations.is_object() {
        out.push_str(&format!(
            "equation_windows: {} of {} covered ({}){}; {} on the frontier; may-call graph of {} \
             equations, {} edges\n",
            equations["covered"],
            equations["obligations"],
            percent(&equations["measure"]),
            waived_note(equations),
            equations["counts"]["frontier"],
            equations["nodes"],
            equations["edges"],
        ));
        if let Some(warning) = equations["warning"].as_str() {
            out.push_str(&format!("equation_windows: warning: {warning}\n"));
        }
    }
    // A depth-dependent family is computed above depth 1 only.
    for family in ["syntax", "rule_windows", "syntax_paths", "equation_windows"] {
        if families[family].is_null() {
            // A deep family's own depth where the manifest sets it apart, else the shorthand.
            let depth = document["settings"]["families"][family]["depth"]
                .as_u64()
                .or_else(|| document["settings"]["depth"].as_u64());
            let why = if family != "syntax" && depth == Some(1) {
                "computed above depth 1 only"
            } else {
                "not computed"
            };
            out.push_str(&format!("{family}: {why}\n"));
        }
    }
    let flips = &families["flips"];
    if flips["run"] == false {
        out.push_str(&format!(
            "flips: not run: {}\n",
            flips["reason"].as_str().unwrap_or_default()
        ));
    } else if flips["run"] == true {
        let counts = &flips["counts"];
        let pending_note = match flips["pending"]["count"].as_u64() {
            Some(n) if n > 0 => format!(" ({n} pending)"),
            _ => String::new(),
        };
        out.push_str(&format!(
            "flips: {} of {} distinguished ({}){}; {} undistinguished, {} unreached, {} unknown; \
             not counted: {} refused{pending_note}, {} equivalent; {} not generated\n",
            flips["covered"],
            flips["counted"],
            percent(&flips["measure"]),
            waived_note(flips),
            counts["undistinguished"],
            counts["unreached"],
            counts["unknown"],
            counts["refused"],
            counts["equivalent"],
            counts["not_generated"],
        ));
        for item in flips["items"].as_array().into_iter().flatten() {
            if item["status"] == crate::flips::REFUSED {
                out.push_str(&format!(
                    "flip {}: refused by the {}: {}: {}\n",
                    item["id"].as_str().unwrap_or("?"),
                    if item["judge"] == "kink-flow" {
                        "kink-flow admission"
                    } else {
                        "front end's judge"
                    },
                    item["reason"].as_str().unwrap_or("?"),
                    item["detail"].as_str().unwrap_or("no detail"),
                ));
            }
        }
    }
    for program in document["programs"].as_array().into_iter().flatten() {
        if !ResultClass::can_kill(&program["class"]) {
            out.push_str(&format!(
                "program {}: {}, counts for nothing: {}\n",
                program["id"].as_str().unwrap_or("?"),
                program["class"].as_str().unwrap_or("?"),
                program["cause"].as_str().unwrap_or("no cause"),
            ));
        } else if crate::results::ends_incomplete(program) {
            let incomplete = &program[crate::expect::INCOMPLETE];
            out.push_str(&format!(
                "program {}: ends at `{}`, an end the flow declares incomplete ({}), so it covers \
                 nothing\n",
                program["id"].as_str().unwrap_or("?"),
                incomplete["end"].as_str().unwrap_or("?"),
                incomplete["ticket"].as_str().map_or_else(
                    || "no ticket".to_owned(),
                    |ticket| format!("ticket {ticket}")
                ),
            ));
        }
    }
    let mut waived = Vec::new();
    let mut lapsed = Vec::new();
    let mut failed = Vec::new();
    for family in WAIVABLE {
        for item in families[family]["items"].as_array().into_iter().flatten() {
            let Some(reason) = item["waiver"]["reason"].as_str() else {
                continue;
            };
            let id = item["id"].as_str().unwrap_or("?");
            if let Some(detail) = item["waiver_failed"]["detail"].as_str() {
                failed.push(format!(
                    "  {id} [the {} fails]: {detail}; it is open again\n",
                    item["waiver_failed"]["check"]
                        .as_str()
                        .unwrap_or(CHECK_CONNECTION)
                ));
            } else if item["status"] == WAIVED {
                let check = &item["waiver_check"];
                let standing = check["standing"].as_str().unwrap_or(STANDING_TEXT);
                let rests = match check["invariant"].as_str() {
                    Some(invariant) => format!("{standing}, invariant {invariant}"),
                    None => standing.to_owned(),
                };
                waived.push(format!("  {id} [{rests}]: {reason}\n"));
            } else {
                let why = if item["waiver_lapsed"] == NEEDLESS_COVERED {
                    "a program covers it"
                } else {
                    "it is no obligation"
                };
                lapsed.push(format!("  {id}: {why}; remove its [[waiver]]\n"));
            }
        }
    }
    if !waived.is_empty() {
        out.push_str("waived:\n");
        out.push_str(&waived.concat());
    }
    if !lapsed.is_empty() {
        out.push_str("lapsed waivers:\n");
        out.push_str(&lapsed.concat());
    }
    if !failed.is_empty() {
        out.push_str("failed waivers:\n");
        out.push_str(&failed.concat());
    }
    let mut pending_held = Vec::new();
    let mut pending_lapsed = Vec::new();
    let mut pending_invalid = Vec::new();
    for item in families["flips"]["items"]
        .as_array()
        .into_iter()
        .flatten()
    {
        let Some(pending) = item["pending"].as_object() else {
            continue;
        };
        let id = item["id"].as_str().unwrap_or("?");
        match pending.get("outcome").and_then(Value::as_str) {
            Some("pending") => pending_held.push(format!(
                "  {id} [ticket {}]: {}\n",
                pending
                    .get("ticket")
                    .and_then(Value::as_str)
                    .unwrap_or("?"),
                pending
                    .get("reason")
                    .and_then(Value::as_str)
                    .unwrap_or("no reason"),
            )),
            Some("lapsed") => pending_lapsed.push(format!(
                "  {id}: {}\n",
                pending
                    .get("detail")
                    .and_then(Value::as_str)
                    .unwrap_or("no detail"),
            )),
            Some(_) => pending_invalid.push(format!(
                "  {id}: {}\n",
                pending
                    .get("detail")
                    .and_then(Value::as_str)
                    .unwrap_or("no detail"),
            )),
            None => {}
        }
    }
    for entry in families["flips"]["pending"]["not_pending"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|entry| entry["status"].is_null())
    {
        let id = entry["id"].as_str().unwrap_or("?");
        let detail = entry["detail"]
            .as_str()
            .unwrap_or("the pending flip is absent from this coverage document");
        pending_invalid.push(format!("  {id}: {detail}\n"));
    }
    if !pending_held.is_empty() {
        out.push_str("pending flips:\n");
        out.push_str(&pending_held.concat());
    }
    if !pending_lapsed.is_empty() {
        out.push_str("lapsed pending flips:\n");
        out.push_str(&pending_lapsed.concat());
    }
    if !pending_invalid.is_empty() {
        out.push_str("invalid pending flips:\n");
        out.push_str(&pending_invalid.concat());
    }
    if let Some(assumptions) = document["assumptions"].as_object() {
        let format_entries = |out: &mut String, heading: &str, entries: &[Value]| {
            if entries.is_empty() {
                return;
            }
            out.push_str(&format!("{heading} ({}):\n", entries.len()));
            for entry in entries {
                let name = entry["item"]
                    .as_str()
                    .or_else(|| entry["label"].as_str())
                    .unwrap_or("?");
                let at = match (entry["file"].as_str(), entry["line"].as_u64()) {
                    (Some(file), Some(line)) => format!(" ({file}:{line})"),
                    (Some(file), None) => format!(" ({file})"),
                    _ => String::new(),
                };
                let reason = entry["reason"].as_str().unwrap_or_default();
                out.push_str(&format!("  {name}{at}: {reason}\n"));
            }
        };
        if let Some(assumed) = assumptions
            .get("assumed_totals")
            .and_then(Value::as_array)
        {
            format_entries(&mut out, "assumed totals", assumed);
            if assumptions.get("denied").and_then(Value::as_bool) == Some(true)
                && !assumed.is_empty()
            {
                let noun = if assumed.len() == 1 {
                    "totality"
                } else {
                    "totalities"
                };
                out.push_str(&format!(
                    "finding: --deny-assumed rejected {} reachable assumed {noun}\n",
                    assumed.len()
                ));
            }
        }
        if let Some(underspecified) = assumptions
            .get("underspecified")
            .and_then(Value::as_array)
        {
            format_entries(&mut out, "underspecified functions", underspecified);
        }
    }
    let targets = document["targets"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    if !targets.is_empty() {
        out.push_str("targets:\n");
    }
    for target in targets {
        let at = match (target["file"].as_str(), target["line"].as_u64()) {
            (Some(file), Some(line)) => format!(" ({file}:{line})"),
            _ => String::new(),
        };
        out.push_str(&format!(
            "  {}{at}: {}\n",
            target["item"].as_str().unwrap_or("?"),
            target["text"].as_str().unwrap_or_default()
        ));
        if let Some(pattern) = target["pattern"].as_str() {
            out.push_str(&format!("    pattern: {pattern}\n"));
        }
        if let Some(fuzz) = target["fuzz"].as_str() {
            out.push_str(&format!("    fuzz: {fuzz}\n"));
        }
    }
    Ok(out)
}

/// Diagnostic lines to print on stderr when `coverage --deny-assumed` rejected reachable assumed
/// totalities; empty otherwise.
#[must_use]
pub fn denied_assumed_lines(document: &Value) -> Vec<String> {
    let Some(assumptions) = document["assumptions"].as_object() else {
        return Vec::new();
    };
    if assumptions.get("denied").and_then(Value::as_bool) != Some(true) {
        return Vec::new();
    }
    let Some(entries) = assumptions
        .get("assumed_totals")
        .and_then(Value::as_array)
        .filter(|entries| !entries.is_empty())
    else {
        return Vec::new();
    };
    let noun = if entries.len() == 1 {
        "totality"
    } else {
        "totalities"
    };
    let mut lines = vec![format!(
        "--deny-assumed: {} reachable assumed {noun} found",
        entries.len()
    )];
    for entry in entries {
        let name = entry["item"]
            .as_str()
            .or_else(|| entry["label"].as_str())
            .unwrap_or("?");
        let at = match (entry["file"].as_str(), entry["line"].as_u64()) {
            (Some(file), Some(line)) => format!(" ({file}:{line})"),
            (Some(file), None) => format!(" ({file})"),
            _ => String::new(),
        };
        let reason = entry["reason"].as_str().unwrap_or_default();
        lines.push(format!("  {name}{at}: {reason}"));
    }
    lines
}

/// The open ids of each family of a coverage document, in item order: what its verdicts
/// rendering lists ([`crate::verdicts`]). A waived item is not open, nor is an undecided one.
#[must_use]
pub fn open_ids(document: &Value) -> Vec<(&'static str, Vec<String>)> {
    tier_one_ids(document, |item| {
        item["covered"] == false && item["status"] != WAIVED && item["status"] != UNDECIDED
    })
}

/// The undecided ids of each tier-1 family of a coverage document, in item order ([`UNDECIDED`]):
/// what its verdicts rendering lists apart from the open ones ([`crate::verdicts`]).
#[must_use]
pub fn undecided_ids(document: &Value) -> Vec<(&'static str, Vec<String>)> {
    tier_one_ids(document, |item| item["status"] == UNDECIDED)
}

/// The waived ids of each tier-1 family of a coverage document, in item order: what its verdicts
/// rendering lists beside the open ones ([`crate::verdicts`]). A flip's waived status is its
/// row's.
#[must_use]
pub fn waived_ids(document: &Value) -> Vec<(&'static str, Vec<String>)> {
    tier_one_ids(document, |item| item["status"] == WAIVED)
}

/// Each waived item of a coverage document with the standing of its waiver
/// (`waiver_check.standing`), in the order of [`FAMILIES`], then item order: what its verdicts
/// rendering lists in each family's `waived` entries ([`crate::verdicts`]). A standing whose invariant is a
/// function only by findings `[spec] assume_joined` assumes (`waiver_check.function`, status
/// [`FUNCTION_ASSUMED`]) names them (`checked-on-runs, assuming joined <name>, ...`): the
/// premise is part of what the waiver rests on, and the lock records it. The flips family's
/// waived flips are listed where it ran.
#[must_use]
pub fn waiver_standings(document: &Value) -> Vec<(String, String)> {
    WAIVABLE
        .into_iter()
        .filter(|family| *family != "flips" || document["families"]["flips"]["run"] == true)
        .flat_map(|family| {
            document["families"][family]["items"]
                .as_array()
                .into_iter()
                .flatten()
        })
        .filter(|item| item["status"] == WAIVED)
        .filter_map(|item| {
            let check = &item["waiver_check"];
            let standing = check["standing"].as_str().unwrap_or(STANDING_TEXT);
            // A standing that rests on an assumed finding says so, so that a lock records the
            // premise and moves when it does.
            let assumed = (check["function"]["status"] == FUNCTION_ASSUMED)
                .then(|| {
                    check["function"]["findings"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter(|finding| finding["assumed"] == true)
                        .map(|finding| {
                            finding["name"]
                                .as_str()
                                .or_else(|| finding["description"].as_str())
                                .unwrap_or("?")
                                .to_owned()
                        })
                        .collect::<Vec<_>>()
                })
                .filter(|names| !names.is_empty());
            let standing = match assumed {
                Some(names) => format!("{standing}, assuming joined {}", names.join(", ")),
                None => standing.to_owned(),
            };
            Some((item["id"].as_str()?.to_owned(), standing))
        })
        .collect()
}

/// The ids of each tier-1 family's items that `keep` selects, in item order.
fn tier_one_ids(
    document: &Value,
    keep: impl Fn(&Value) -> bool,
) -> Vec<(&'static str, Vec<String>)> {
    [
        "rules",
        "requirements",
        "syntax",
        "parser_productions",
        "rule_windows",
        "syntax_paths",
        "equation_windows",
    ]
    .into_iter()
    // The deep and opt-in families only where the document built them, so that a rendering of
    // depth 1 without parser_productions is what it was.
    .filter(|family| {
        !matches!(
            *family,
            "parser_productions" | "rule_windows" | "syntax_paths" | "equation_windows"
        ) || document["families"][family].is_object()
    })
    .map(|family| {
        let ids = document["families"][family]["items"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|item| keep(item))
            .filter_map(|item| item["id"].as_str().map(str::to_owned))
            .collect();
        (family, ids)
    })
    .collect()
}

/// The object a rule item names its sentence by, for readers that look one up by position.
#[must_use]
pub fn rule_item<'d>(document: &'d Value, at: &SentenceRef) -> Option<&'d Map<String, Value>> {
    document["families"]["rules"]["items"]
        .as_array()?
        .iter()
        .filter_map(Value::as_object)
        .find(|item| {
            item.get("module").and_then(Value::as_str) == Some(at.module.as_str())
                && item.get("index").and_then(Value::as_u64) == Some(u64::from(at.index))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Under `[citations] form = "kk"`, each cite of an obligation waiver is an obligation of the
    /// definition: an item of a family of the derived document that is not marked `obligation =
    /// false`, or a flip of the front end's derived list, whatever the tier. A waiver with a cite
    /// that is none fails, its detail naming each such cite; one all of whose cites are
    /// obligations is absent.
    #[test]
    fn a_kk_cite_is_an_obligation_of_the_definition() {
        let probe = json!({"families": {
            "rules": {"items": [
                {"id": "rule:a", "obligation": true},
                {"id": "rule:b", "obligation": true},
                {"id": "rule:s", "obligation": false},
            ]},
            "requirements": {"items": [{"id": "requirement:a:held"}]},
            "syntax": {"items": [{"id": "syntax:p", "obligation": true}]},
        }});
        let manifest = FlowManifest::decode(
            "[spec]\nentry = \"m.k\"\nmain_module = \"M\"\n[[program]]\nid = \"p\"\ntext = \"a\"\n\
             [citations]\nform = \"kk\"\n\
             [[waiver]]\ncheck = \"obligation\"\nitem = \"rule:a\"\n\
             cites = [\"rule:b\", \"requirement:a:held\", \"syntax:p\", \"flip--x\"]\nreason = \"r\"\n\
             [[waiver]]\ncheck = \"obligation\"\nitem = \"rule:b\"\n\
             cites = [\"rule:s\", \"rule:a\", \"rule:gone\"]\nreason = \"r\"\n\
             [[waiver]]\ncheck = \"obligation\"\nitem = \"syntax:p\"\ncites = \"flip--x\"\n\
             reason = \"r\"\n",
            Path::new("corpus"),
        )
        .unwrap();
        assert_eq!(manifest.coverage.citations, CitationForm::Kk);
        let list = crate::flips::DerivedList {
            entries: vec![crate::flips::DerivedEntry {
                id: "flip--x".to_owned(),
                operator: "flip".to_owned(),
                text: "X".to_owned(),
                atom: json!({}),
                occurrences: Vec::new(),
                sentences: None,
                judged: Judged::Refused {
                    reason: "r".to_owned(),
                    next: None,
                    detail: "d".to_owned(),
                },
            }],
            not_generated: Vec::new(),
            none: None,
        };
        assert_eq!(
            citation_failures(&probe, &manifest, Derived::Flips(&list)),
            json!({"rule:b": "`rule:s` is no obligation of the definition; `rule:gone` is no \
                              obligation of the definition"})
        );
        // A front end that derives no flips: a flip's id is no obligation it lists, and the
        // detail says why it lists none.
        assert_eq!(
            citation_failures(&probe, &manifest, Derived::None("none")),
            json!({
                "rule:a": "`flip--x` is no obligation of the definition (none)",
                "rule:b": "`rule:s` is no obligation of the definition; `rule:gone` is no \
                           obligation of the definition",
                "syntax:p": "`flip--x` is no obligation of the definition (none)",
            })
        );
    }

    /// A waiver whose citation fails stands in for nothing: its open item keeps its status and
    /// carries `waiver_failed` (`{check: "citation", detail}`) beside its `waiver`, and
    /// the summary's `failed_waivers` lists it. A failed connection of the same item is named
    /// instead; a failed citation of an item a program covers is no failure, the waiver having
    /// lapsed whatever it cites.
    #[test]
    fn a_failed_citation_fails_the_waiver() {
        let document = |citations: Value, checks: Value| {
            json!({
                "settings": {"waivers": [
                    {"check": "obligation", "item": "rule:a", "cites": ["rule:x"],
                     "reason": "r", "invariant": null},
                    {"check": "obligation", "item": "rule:b", "cites": ["rule:x"],
                     "reason": "s", "invariant": null},
                    {"check": "obligation", "item": "rule:c", "cites": ["rule:a"],
                     "reason": "t", "invariant": null},
                ]},
                "families": {"rules": {"items": [
                    {"id": "rule:a", "status": "matched", "obligation": true, "covered": false},
                    {"id": "rule:b", "status": "fired", "obligation": true, "covered": true},
                    {"id": "rule:c", "status": "matched", "obligation": true, "covered": false},
                ], "counts": {"matched": 2, "fired": 1}}},
                WAIVER_CITATIONS: citations,
                WAIVER_CHECKS: checks,
            })
        };
        let citations = json!({
            "rule:a": "`rule:x` is no obligation of the definition",
            "rule:b": "`rule:x` is no obligation of the definition",
        });
        let mut cited = document(citations.clone(), Value::Null);
        let failed = failed_waivers(&cited);
        let applied = waive(&mut cited, &failed);
        let rules = &cited["families"]["rules"]["items"];
        assert_eq!(rules[0]["status"], "matched", "{rules:#}");
        assert_eq!(
            rules[0]["waiver_failed"],
            json!({"check": "citation", "detail": "`rule:x` is no obligation of the definition"})
        );
        assert_eq!(
            (&rules[0]["waiver"]["reason"], &rules[0]["waiver"]["cites"]),
            (&json!("r"), &json!(["rule:x"]))
        );
        assert_eq!(
            applied.failed,
            [
                json!({"family": "rules", "item": "rule:a", "check": "citation",
                    "detail": "`rule:x` is no obligation of the definition"})
            ]
        );
        assert_eq!(rules[1]["waiver_lapsed"], NEEDLESS_COVERED, "{rules:#}");
        assert!(rules[1]["waiver_failed"].is_null(), "{rules:#}");
        assert_eq!(rules[2]["status"], WAIVED, "{rules:#}");
        assert_eq!(applied.waived, BTreeSet::from(["rule:c".to_owned()]));
        // The connection is named first.
        let mut both = document(
            citations,
            json!({"rule:a": {"invariant": "i", "connection": {"status": CONNECTION_FAILS,
                                                                "reason": "a state"}}}),
        );
        let failed = failed_waivers(&both);
        waive(&mut both, &failed);
        assert_eq!(
            both["families"]["rules"]["items"][0]["waiver_failed"],
            json!({"check": "connection", "detail": "a state"})
        );
    }

    /// What an invariant cannot support is named by what it is, read from the derived document:
    /// an item of a rewrite rule, or a held, refuted or node requirement of one, is arguable; an
    /// equation's items, a rule that is no obligation, a unique-cause requirement, the deeper
    /// families and a flip are not.
    #[test]
    fn an_unsupported_item_is_named_by_its_kind() {
        let probe = json!({"families": {
            "rules": {"items": [
                {"id": "rule:r", "status": "matched", "rewrite": true},
                {"id": "rule:e", "status": "unmatched", "rewrite": false},
                {"id": "rule:s", "status": "out-of-scope", "rewrite": false},
                {"id": "rule:h", "status": "claim-helper", "rewrite": false},
            ]},
            "requirements": {"items": [
                {"id": "requirement:r:held", "rule": "rule:r", "level": "condition"},
                {"id": "requirement:r:A:mcdc", "rule": "rule:r", "level": "mcdc"},
                {"id": "requirement:e:refuted", "rule": "rule:e", "level": "condition"},
                {"id": "requirement:h:held", "rule": "rule:h", "level": "condition"},
            ]},
            "syntax": {"items": [{"id": "syntax:p"}]},
            "rule_windows": {"items": [{"id": "window:r,e"}]},
            "syntax_paths": {"items": [{"id": "path:p/0/q"}]},
        }});
        let kinds = [
            "rule:r",
            "requirement:r:held",
            "rule:e",
            "requirement:e:refuted",
            "rule:s",
            "requirement:h:held",
            "requirement:r:A:mcdc",
            "syntax:p",
            "window:r,e",
            "path:p/0/q",
            "flip--x",
        ]
        .map(|id| unsupported_kind(&probe, id));
        assert_eq!(
            kinds,
            [
                None,
                None,
                Some("equation"),
                Some("equation"),
                Some("out-of-scope"),
                Some("claim-helper"),
                Some("mcdc"),
                Some("syntax"),
                Some("rule_windows"),
                Some("syntax_paths"),
                Some("flip"),
            ]
        );

        // An entry both unsupported and the only one naming its table: one refusal names both.
        let manifest = FlowManifest::decode(
            "[spec]\nentry = \"m.k\"\nmain_module = \"M\"\n[[program]]\nid = \"a\"\ntext = \"a\"\n\
             [[coverage.invariant]]\nname = \"i\"\nfunction = \"f\"\ncells = [\"k\"]\n\
             [[coverage.invariant]]\nname = \"j\"\nfunction = \"g\"\ncells = [\"k\"]\n\
             [[waiver]]\ncheck = \"obligation\"\nitem = \"rule:r\"\ncites = \"c\"\n\
             reason = \"x\"\ninvariant = \"i\"\n\
             [[waiver]]\ncheck = \"obligation\"\nitem = \"syntax:p\"\ncites = \"c\"\n\
             reason = \"x\"\ninvariant = \"j\"\n",
            Path::new("corpus"),
        )
        .unwrap();
        let refusal = invariant_refusal(&probe, &manifest).unwrap();
        assert_eq!(refusal.reason, "waiver-invariant-unsupported");
        assert!(
            refusal.detail.contains(": `syntax:p` (syntax); ")
                && refusal.detail.ends_with(
                    "; then [[coverage.invariant]] declares an invariant no other [[waiver]] \
                     check = \"obligation\" names: `j`; name it in the `invariant` of the \
                     waivers whose reason rests on it, or remove the table"
                ),
            "{}",
            refusal.detail
        );
    }

    /// A family whose syntax facts could not be read counts nothing: its counts and measure are
    /// null, not zero obligations with nothing open, and it gives no target.
    #[test]
    fn an_unread_syntax_family_counts_nothing() {
        let mut family = json!({"tier": 1, "items": [], "binders": [], "reason": "unreadable"});
        let (counts, targets) = derive_syntax(
            &mut family,
            &BTreeMap::new(),
            "kink-flow fuzz",
            &BTreeSet::new(),
        );
        assert_eq!(counts, None);
        assert!(targets.is_empty());
        for key in ["obligations", "covered", "measure", "counts"] {
            assert_eq!(family[key], Value::Null, "{key}: {family:#}");
        }
        assert_eq!(family["reason"], "unreadable");
    }

    /// Every item has its own id: two items of one name are told apart by their sorts, two of
    /// one name and one sort by their symbols, and two that share all three by their position.
    #[test]
    fn every_syntax_item_has_its_own_id() {
        let item = |name: &str, sort: &str, symbol: &str| {
            json!({
                "kind": PRODUCTION,
                "production": name,
                "sort": sort,
                "symbol": symbol,
                "status": UNREACHED,
            })
        };
        let mut family = json!({
            "tier": 1,
            "items": [
                item("a", "S", "Lbla"),
                item("a", "T", "Lbla'T"),
                item("b", "S", "Lblb1"),
                item("b", "S", "Lblb2"),
                item("c", "S", "Lblc"),
                item("c", "S", "Lblc"),
                item("d", "S", "Lbld"),
            ],
            "binders": [],
        });
        let (counts, targets) = derive_syntax(
            &mut family,
            &BTreeMap::new(),
            "kink-flow fuzz",
            &BTreeSet::new(),
        );
        assert_eq!(counts, Some((0, 7)));
        assert_eq!(targets.len(), 7);
        let ids = family["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["id"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>();
        assert_eq!(
            ids,
            [
                "syntax:a@S",
                "syntax:a@T",
                "syntax:b@S@Lblb1",
                "syntax:b@S@Lblb2",
                "syntax:c@S@Lblc",
                "syntax:c@S@Lblc#2",
                "syntax:d",
            ]
        );
    }

    /// A node of a guard tree: `(path, kind, krs text, K connective, children)`.
    type TreeNode<'n> = (
        &'n str,
        &'n str,
        Option<&'n str>,
        Option<&'n str>,
        &'n [&'n str],
    );

    /// A guard tree of `nodes`.
    fn tree_guard(nodes: &[TreeNode<'_>]) -> Value {
        json!({"operands": nodes.iter().map(|(path, kind, krs, connective, children)| {
            let mut node = json!({"path": path, "kind": kind, "operands": children});
            if let Some(text) = krs {
                node["krs"] = json!({"text": text, "origin": "authored"});
            }
            if let Some(connective) = connective {
                node["connective"] = json!(connective);
            }
            node
        }).collect::<Vec<_>>()})
    }

    /// An `if`/`else if` chain's condition: each `else` is a negation of the condition before
    /// it, and the valuation that reaches a later condition names the earlier ones `false`, not
    /// a negation spelt with its `else` token.
    #[test]
    fn reaching_reads_an_else_as_the_condition_before_it_false() {
        let guard = tree_guard(&[
            ("0", "conjunction", Some("&&"), None, &["0.0", "0.1", "0.2"]),
            ("0.0", "negation", Some("else"), None, &["0.0.0"]),
            ("0.0.0", "atom", Some("requested & 0x01 != 0"), None, &[]),
            ("0.1", "negation", Some("else"), None, &["0.1.0"]),
            ("0.1.0", "atom", Some("requested & 0x02 != 0"), None, &[]),
            ("0.2", "atom", Some("requested & 0x04 != 0"), None, &[]),
        ]);
        let tree = Tree::of(&guard);
        let earlier = |texts: &[&str]| {
            texts
                .iter()
                .map(|text| ((*text).to_owned(), false))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            tree.reaching("0.2"),
            earlier(&["requested & 0x01 != 0", "requested & 0x02 != 0"])
        );
        assert_eq!(tree.reaching("0.1.0"), earlier(&["requested & 0x01 != 0"]));
        assert_eq!(
            tree.text("0.1").as_deref(),
            Some("!(requested & 0x02 != 0)")
        );
    }

    /// A compound sibling renders a negation as `!` before its operand, parenthesized unless
    /// the operand is a negation, an identifier, a path or a call, whatever its spacing; a
    /// negated negation reaching a node is its operand with the same truth; a K negation keeps
    /// its connective, with a space.
    #[test]
    fn a_negation_is_written_before_its_operand() {
        let guard = tree_guard(&[
            ("0", "conjunction", Some("&&"), None, &["0.0", "0.1", "0.2"]),
            ("0.0", "disjunction", Some("||"), None, &["0.0.0", "0.0.1"]),
            ("0.0.0", "atom", Some("ready"), None, &[]),
            ("0.0.1", "negation", Some("!"), None, &["0.0.1.0"]),
            ("0.0.1.0", "atom", Some("value < 0"), None, &[]),
            ("0.1", "negation", Some("!"), None, &["0.1.0"]),
            ("0.1.0", "negation", Some("!"), None, &["0.1.0.0"]),
            ("0.1.0.0", "atom", Some("halted"), None, &[]),
            ("0.2", "atom", Some("c"), None, &[]),
        ]);
        let tree = Tree::of(&guard);
        assert_eq!(
            tree.reaching("0.2"),
            [
                ("ready || !(value < 0)".to_owned(), true),
                ("halted".to_owned(), true)
            ]
        );
        assert_eq!(tree.text("0.1").as_deref(), Some("!!halted"));
        let unspaced = tree_guard(&[
            ("0", "negation", Some("!"), None, &["0.0"]),
            ("0.0", "atom", Some("x<0"), None, &[]),
            ("1", "negation", Some("!"), None, &["1.0"]),
            ("1.0", "atom", Some("self.ready(a, f(b))"), None, &[]),
            ("2", "negation", Some("!"), None, &["2.0"]),
            ("2.0", "atom", Some("f(a)(b)"), None, &[]),
            ("3", "negation", Some("!"), None, &["3.0"]),
            ("3.0", "atom", Some("crate::m::HALTED"), None, &[]),
        ]);
        let tree = Tree::of(&unspaced);
        assert_eq!(tree.text("0").as_deref(), Some("!(x<0)"));
        assert_eq!(tree.text("1").as_deref(), Some("!self.ready(a, f(b))"));
        assert_eq!(tree.text("2").as_deref(), Some("!(f(a)(b))"));
        assert_eq!(tree.text("3").as_deref(), Some("!crate::m::HALTED"));
        let k = json!({"operands": [
            {"path": "0", "kind": "negation", "connective": "notBool", "operands": ["0.0"]},
            {"path": "0.0", "kind": "atom", "text": "X <Int 0", "operands": []},
            {"path": "1", "kind": "negation", "connective": "notBool", "operands": ["1.0"]},
            {"path": "1.0", "kind": "atom", "text": "B", "operands": []},
        ]});
        let tree = Tree::of(&k);
        assert_eq!(tree.text("0").as_deref(), Some("notBool (X <Int 0)"));
        assert_eq!(tree.text("1").as_deref(), Some("notBool B"));
    }

    /// The target of the unknown flip whose run row is `row`.
    fn unknown_target(row: &Value) -> String {
        let mut item = json!({"id": "f", "operator": "flip", "text": "x", "occurrences": []});
        crate::flips::fill_from_row(&mut item, row);
        assert_eq!(item["status"], crate::flips::UNKNOWN, "{item:#}");
        let mut family = json!({"run": true, "items": [item], "not_generated": []});
        let targets = derive_flips(
            &mut family,
            &BTreeMap::new(),
            &BTreeMap::new(),
            "kink-flow fuzz",
            &BTreeMap::new(),
        );
        assert_eq!(targets.len(), 1, "{family:#}");
        targets[0].1["text"].as_str().unwrap().to_owned()
    }

    /// An unknown flip's target says why kink gave no verdict: the row's reason, else kink's
    /// status where it is not `unknown`, then each executed program's cause, in the search's
    /// order; a program with no cause is not named.
    #[test]
    fn an_unknown_flips_target_states_each_programs_cause() {
        let prefix = "a comparable run of the mutant that negates x: kink gave no verdict";
        let executed = json!([
            {"program": "p1", "cause": "the step bound (100) fired"},
            {"program": "p2", "outcome": "agree", "cause": null},
            {"program": "p3", "cause": "an undecided end"},
        ]);
        assert_eq!(
            unknown_target(&json!({"status": "unknown", "reason": null, "executed": executed})),
            format!("{prefix} (p1: the step bound (100) fired; p3: an undecided end)")
        );
        assert_eq!(
            unknown_target(&json!({"status": "timeout", "reason": null, "executed": [
                {"program": "p1", "cause": "the time limit fired"},
            ]})),
            format!("{prefix} (timeout; p1: the time limit fired)")
        );
        assert_eq!(
            unknown_target(&json!({"status": "unknown", "reason": "open-application",
                                   "executed": [{"program": "p1", "cause": "an open f(1)"}]})),
            format!("{prefix} (open-application; p1: an open f(1))")
        );
        assert_eq!(
            unknown_target(&json!({"status": "unknown", "reason": null, "executed": [
                {"program": "p1", "cause": null},
            ]})),
            format!("{prefix} (kink recorded no cause)"),
            "a cached unknown entry with no cause is input the target states"
        );
        let mut item = json!({"id": "f"});
        crate::flips::fill_from_row(
            &mut item,
            &json!({"status": "killed", "killer": "p1", "executed": executed}),
        );
        assert_eq!(item["causes"], json!([]));
    }

    /// A unique-cause requirement reads as a pair obligation over every pair its rule's
    /// combinations give, not only the one the item shows: here A of `A andThenBool B` pairs
    /// (true, true) of x with (false, true) of y and of z; w's (true, true) is also a held side,
    /// and v's (false, true) refuted with B undecided is no decided side but may be one, as may
    /// what u's truncated record left out. The item shows x with y alone.
    #[test]
    fn a_unique_cause_requirement_reads_every_pair_of_its_rows() {
        use crate::prune::{PairCells, Reading};
        fn row(truths: [&str; 2], outcome: &str, programs: &[&str]) -> Value {
            json!({"truths": truths, "outcome": outcome, "programs": programs})
        }
        let rules = [json!({
            "id": "rule:r",
            "guard": {"combinations": {
                "atoms": ["0.0", "0.1"],
                "rows": [
                    row(["true", "true"], "held", &["x", "w"]),
                    row(["false", "true"], "refuted-false", &["y"]),
                    row(["false", "true"], "refuted-decided", &["z"]),
                    row(["false", "undecided"], "refuted-false", &["v"]),
                    row(["undefined", "true"], "refuted-undefined", &["t"]),
                ],
                "truncated_by": ["u"],
            }},
        })];
        let item = json!({
            "id": "requirement:r:A:mcdc", "rule": "rule:r", "level": MCDC, "node": "0.0",
            "status": "covered", "covered": true, "covered_by": ["x", "w", "y"],
            "truncated_by": ["u"],
        });
        let strings = |ids: &[&str]| ids.iter().map(|id| (*id).to_owned()).collect::<Vec<_>>();
        assert_eq!(
            cover_cells("requirements", &item, &[], &rules),
            Reading::Pairs(PairCells {
                pairs: vec![
                    [strings(&["x", "w"]), strings(&["y"])],
                    [strings(&["x", "w"]), strings(&["z"])],
                ],
                sides: strings(&["x", "w", "y", "z"]),
                unknown: strings(&["u", "v"]),
            })
        );
        // The first pair is the one the item shows (`mcdc_requirements`).
        let rows = rules[0]["guard"]["combinations"]["rows"]
            .as_array()
            .unwrap();
        let (held, refuted) = unique_cause_pairs(rows, 2, 0)[0];
        assert_eq!(
            (&held["programs"], &refuted["programs"]),
            (&json!(["x", "w"]), &json!(["y"]))
        );
        // B's pairs: none; v's row may be a side, t's is no side of A but a decided side of B.
        let b = json!({"rule": "rule:r", "level": MCDC, "node": "0.1", "covered": false});
        assert_eq!(
            cover_cells("requirements", &b, &[], &rules),
            Reading::Pairs(PairCells {
                pairs: Vec::new(),
                sides: strings(&["x", "w", "y", "z", "t"]),
                unknown: strings(&["u", "v"]),
            })
        );
        // A rule whose combinations are not found reads as unnamed: every cell unknown.
        assert!(matches!(
            cover_cells("requirements", &item, &[], &[]),
            Reading::Obligation(cells) if cells.unnamed
        ));
    }

    /// A rule item of the rules family at `M`'s sentence `index`, fired where `fired`.
    fn deep_rule(name: &str, index: u64, fired: bool) -> Value {
        json!({"kind": RULE, "label": name, "module": "M", "index": index,
               "covered": fired, "status": if fired { FIRED } else { UNMATCHED },
               "fired_by": if fired { json!(["p"]) } else { json!([]) }})
    }

    /// A rule windows item before derivation, of the sentences `indices` of `M`.
    fn deep_window(indices: &[u64], covered: bool, frontier: bool) -> Value {
        json!({"kind": windows::WINDOW, "length": indices.len(),
               "rules": indices.iter().map(|index| json!({"module": "M", "index": index}))
                   .collect::<Vec<_>>(),
               "covered_by": if covered { json!(["p"]) } else { json!([]) },
               "uncounted": [], "frontier": frontier, "pattern": null})
    }

    /// A document at depth 2 whose rule windows universe holds 1000 windows (counted, never
    /// enumerated), of which the records cover one, `a, b`, while `a` fired and may be followed
    /// by four rules no program took after it: four frontier windows. Its listing bound
    /// (`max_obligations`) is 3.
    fn over_the_bound() -> Value {
        json!({
            "schema": COVERAGE_SCHEMA,
            "programs": [],
            "settings": {"depth": 2, "mcdc": [], "waivers": []},
            "families": {
                "rules": {"items": [
                    deep_rule("a", 0, true), deep_rule("b", 1, true), deep_rule("c", 2, false),
                    deep_rule("d", 3, false), deep_rule("e", 4, false), deep_rule("f", 5, false),
                ]},
                "rule_windows": {
                    "tier": 1, "depth": 2, "nodes": 6, "roots": 6, "edges": 1000,
                    "obligations_by_length": {"2": 1000}, "saturated": false,
                    "listing": {"max": 3, "unlisted_frontier": 0},
                    "items": [
                        deep_window(&[0, 1], true, false), deep_window(&[0, 2], false, true),
                        deep_window(&[0, 3], false, true), deep_window(&[0, 4], false, true),
                        deep_window(&[0, 5], false, true),
                    ],
                    "outside_universe": [],
                },
                "syntax_paths": null,
                "flips": {"run": false, "reason": "tier 1"},
            },
        })
    }

    /// A deep family whose listing would exceed its `max_obligations` is measured, never refused:
    /// it reports covered over the whole universe (1 of 1000), lists the covered window and the
    /// frontier up to the bound, counts the frontier windows it leaves out, which stay open
    /// targets of the summary, and says so in a warning. Deriving again gives the same document.
    #[test]
    fn a_deep_family_over_its_bound_is_measured_with_a_warning() {
        let mut document = over_the_bound();
        derive(&mut document, &crate::KinkFlowSpelling);
        let family = &document["families"]["rule_windows"];
        assert_eq!(document["spec"]["reason"], Value::Null, "{document:#}");
        assert_eq!(
            (&family["covered"], &family["obligations"]),
            (&json!(1), &json!(1000)),
            "{family:#}"
        );
        assert_eq!(family["measure"], json!(0.001));
        let ids = family["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["id"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(ids, ["window:a,b", "window:a,c", "window:a,d"]);
        assert_eq!(family["counts"]["frontier"], 4, "{family:#}");
        assert_eq!(family["counts"]["unlisted_frontier"], 2, "{family:#}");
        assert_eq!(family["counts"]["open"], 999, "{family:#}");
        assert_eq!(
            family["counts"]["by_length"]["2"],
            json!({"obligations": 1000, "covered": 1})
        );
        let warning = family["warning"]
            .as_str()
            .unwrap_or_else(|| panic!("{family:#}"));
        assert!(
            warning.contains("max_obligations = 3") && warning.contains("leaving out 2"),
            "{warning}"
        );
        let window_targets = document["targets"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|target| target["family"] == "rule_windows")
            .count();
        assert_eq!(window_targets, 2, "{document:#}");
        // The summary counts every open target, listed or not.
        let open = document["summary"]["open"].as_u64().unwrap();
        assert_eq!(
            open,
            document["targets"].as_array().unwrap().len() as u64 + 2,
            "{document:#}"
        );
        assert_eq!(
            document["summary"]["per_family"]["rule_windows"],
            json!({"obligations": 1000, "covered": 1, "waived": 0, "open": 999})
        );
        let once = document.clone();
        derive(&mut document, &crate::KinkFlowSpelling);
        assert_eq!(document, once);
        // Within the bound the same family lists every frontier window, and warns of nothing.
        let mut document = over_the_bound();
        document["families"]["rule_windows"]["listing"]["max"] = json!(100);
        derive(&mut document, &crate::KinkFlowSpelling);
        let family = &document["families"]["rule_windows"];
        assert_eq!(family["items"].as_array().unwrap().len(), 5, "{family:#}");
        assert_eq!(family["warning"], Value::Null, "{family:#}");
        assert_eq!(family["counts"]["frontier"], 4, "{family:#}");
    }

    /// A waiver names a frontier window past the bound: it stays listed, waived, while the
    /// unnamed frontier windows that come last leave the listing. A window a waiver's cite names
    /// stays listed too, and so does the window of a waiver whose check failed, open with its
    /// target and named in `failed_waivers`: the bound decides no finding.
    #[test]
    fn a_waived_deep_item_is_listed_past_the_bound() {
        let mut document = over_the_bound();
        document["settings"]["waivers"] = json!([{"check": "obligation",
            "item": "window:a,f", "cites": ["window:a,e"], "reason": "no program"}]);
        derive(&mut document, &crate::KinkFlowSpelling);
        let listed = |document: &Value| {
            document["families"]["rule_windows"]["items"]
                .as_array()
                .unwrap()
                .iter()
                .map(|item| {
                    (
                        item["id"].as_str().unwrap().to_owned(),
                        item["status"].as_str().unwrap().to_owned(),
                    )
                })
                .collect::<Vec<_>>()
        };
        let family = &document["families"]["rule_windows"];
        assert_eq!(
            listed(&document),
            [
                ("window:a,b".to_owned(), "covered".to_owned()),
                ("window:a,e".to_owned(), "open".to_owned()),
                ("window:a,f".to_owned(), "waived".to_owned()),
            ],
            "{family:#}"
        );
        assert_eq!(family["counts"]["unlisted_frontier"], 2, "{family:#}");
        assert_eq!(family["counts"]["waived"], 1, "{family:#}");
        assert_eq!(family["counts"]["open"], 998, "{family:#}");
        // The waiver's citation fails: its window is open again, listed, with its target.
        let mut document = over_the_bound();
        document["settings"]["waivers"] = json!([{"check": "obligation",
            "item": "window:a,f", "cites": ["nothing"], "reason": "no program"}]);
        document[WAIVER_CITATIONS] = json!({"window:a,f": "`nothing` is no obligation"});
        derive(&mut document, &crate::KinkFlowSpelling);
        assert!(
            listed(&document).contains(&("window:a,f".to_owned(), "open".to_owned())),
            "{document:#}"
        );
        assert_eq!(
            document["summary"]["failed_waivers"][0]["item"], "window:a,f",
            "{document:#}"
        );
        assert!(
            document["targets"]
                .as_array()
                .unwrap()
                .iter()
                .any(|target| target["item"] == "window:a,f"),
            "{document:#}"
        );
    }

    /// One document under two bounds, one that cuts the listing and one that does not, has the
    /// same summary, measure, counts and exit status: the waived windows are counted over the
    /// whole universe (here the 50 windows containing the waived rule `f`, as the family counted
    /// them from the graph), not over the listing. Only the listing and `unlisted_frontier`
    /// differ.
    #[test]
    fn the_bound_moves_the_listing_alone() {
        let bounded = |max: u64| {
            let mut document = over_the_bound();
            document["settings"]["waivers"] = json!([{"check": "obligation",
                "item": "rule:f", "cites": ["the fixture"], "reason": "no program"}]);
            let family = &mut document["families"]["rule_windows"];
            family["listing"]["max"] = json!(max);
            family["waived_parts"] = json!(["rule:f"]);
            family["waived_by_length"] = json!({"2": 50});
            derive(&mut document, &crate::KinkFlowSpelling);
            document
        };
        let (cut, whole) = (bounded(3), bounded(100));
        let (cut_family, whole_family) = (
            &cut["families"]["rule_windows"],
            &whole["families"]["rule_windows"],
        );
        assert_eq!(cut["summary"], whole["summary"]);
        assert_eq!(cut_family["measure"], whole_family["measure"]);
        let counts = |family: &Value| {
            let mut counts = family["counts"].clone();
            counts.as_object_mut().unwrap().remove("unlisted_frontier");
            counts
        };
        assert_eq!(counts(cut_family), counts(whole_family));
        assert_eq!(
            crate::cli::coverage_status(&cut),
            crate::cli::coverage_status(&whole)
        );
        assert_eq!(cut_family["counts"]["waived"], 50, "{cut_family:#}");
        assert_eq!(cut_family["counts"]["open"], 949, "{cut_family:#}");
        assert_eq!(
            cut["summary"]["per_family"]["rule_windows"],
            json!({"obligations": 1000, "covered": 1, "waived": 50, "open": 949})
        );
        assert_eq!(
            cut_family["counts"]["unlisted_frontier"], 2,
            "{cut_family:#}"
        );
        assert_eq!(whole_family["counts"]["unlisted_frontier"], 0);
        assert_ne!(cut_family["items"], whole_family["items"]);
    }

    /// The verdicts rendering lists a depth-1 family's open items as it did, with no `covered`
    /// list, and a deep family's listed open items, its covered ids and what the bound left out.
    #[test]
    fn depth_one_open_lists_are_unchanged_and_a_deep_family_names_its_covered_items() {
        let mut document = over_the_bound();
        derive(&mut document, &crate::KinkFlowSpelling);
        let mut rendered = String::new();
        crate::verdicts::coverage_section_for_test(&mut rendered, &document);
        let section = |name: &str| {
            rendered
                .split(&format!("[coverage.{name}]\n"))
                .nth(1)
                .unwrap_or_else(|| panic!("{rendered}"))
                .lines()
                .take_while(|line| !line.starts_with('[') && !line.starts_with('#'))
                .collect::<Vec<_>>()
                .join("\n")
                .trim_end()
                .to_owned()
        };
        assert_eq!(
            section("rules"),
            "open = [\n  \"rule:c\",\n  \"rule:d\",\n  \"rule:e\",\n  \"rule:f\",\n]\n\
             waived = [\n]",
            "{rendered}"
        );
        assert_eq!(
            section("rule_windows"),
            "open = [\n  \"window:a,c\",\n  \"window:a,d\",\n]\nwaived = [\n]\n\
             covered = [\n  \"window:a,b\",\n]\nunlisted_frontier = 2",
            "{rendered}"
        );
    }

    /// The universe of a deep family counts the walks of each length from its roots alone, each
    /// walk passing through every node: a scope restricts where a window starts, not where it
    /// goes.
    #[test]
    fn a_scope_counts_the_walks_from_its_roots() {
        // a -> b -> c -> a, d -> a.
        let nodes = ["a", "b", "c", "d"];
        let successors = |node: &&str| -> Vec<&&str> {
            match *node {
                "a" => vec![&nodes[1]],
                "b" => vec![&nodes[2]],
                _ => vec![&nodes[0]],
            }
        };
        let refs = nodes.iter().collect::<Vec<_>>();
        assert_eq!(
            windows::walks_by_length(&refs, successors, |_| true, 3),
            [4, 4]
        );
        assert_eq!(
            windows::walks_by_length(&refs, successors, |node| *node == "a", 3),
            [1, 1]
        );
        assert_eq!(
            windows::walks_by_length(&refs, successors, |node| *node == "d", 3),
            [1, 1]
        );
        assert_eq!(
            windows::walks_by_length(&refs, successors, |_| false, 3),
            [0, 0]
        );
        let (counts, saturated) = windows::universe_counts(&[u64::MAX, 1]);
        assert!(saturated, "{counts}");
    }

    /// `[coverage] depth = 2`, the shorthand, computes the equation windows family with the
    /// others, and the settings state it apart where a greater depth is capped at 2.
    #[test]
    fn the_shorthand_computes_the_equation_windows() {
        let manifest = |coverage: &str| {
            FlowManifest::decode(
                &format!(
                    "[spec]\nentry = \"m.k\"\nmain_module = \"M\"\n[[program]]\nid = \"p\"\n\
                     text = \"a\"\n{coverage}"
                ),
                Path::new("FLOW.toml"),
            )
            .unwrap()
        };
        let two = manifest("[coverage]\ndepth = 2\n");
        assert_eq!(
            two.coverage
                .computed_depth_of(DeepKind::EquationWindows, None)
                .get(),
            2
        );
        assert!(settings(&two, None, false, false)["families"].is_null());
        let three = manifest("[coverage]\ndepth = 3\n");
        let families = &settings(&three, None, false, false)["families"];
        assert_eq!(families["equation_windows"]["depth"], 2);
        assert_eq!(families["rule_windows"]["depth"], 3);
    }

    /// `[[coverage.pending]]` accounts for `refused` (`not-admitted`, `consistency-open`) flips
    /// without fabricating a verdict, lapses (exit 1) when a flip gains a verdict, fails (exit 1)
    /// when a flip's refusal reason changes or its status is not `consistency-open`, preserves
    /// exit 2 on `kink_status = "error"`, stays idempotent across repeated `derive()` calls, and
    /// leaves documents without `[[coverage.pending]]` unchanged.
    #[test]
    fn pending_flips_account_for_consistency_open_and_fail_on_lapse_or_drift() {
        use crate::cli::{EXIT_NO, EXIT_UNASKED, EXIT_YES, coverage_status};
        use crate::report::expectation_lines;

        let flip_item = |id: &str, status: &str, kink_status: Value, reason: Value| {
            json!({
                "id": id,
                "operator": "flip",
                "text": "x == 0",
                "occurrences": [],
                "sentences": [],
                "status": status,
                "kink_status": kink_status,
                "judge": if status == "refused" { json!("kink-flow") } else { Value::Null },
                "reason": reason,
                "detail": "detail",
                "causes": [],
            })
        };
        let make_doc = |items: Vec<Value>, pending: Option<Value>| {
            let mut settings = json!({
                "depth": 1,
                "mcdc": [],
                "waivers": [],
            });
            if let Some(pending) = pending {
                settings["pending"] = pending;
            }
            let mut doc = json!({
                "schema": COVERAGE_SCHEMA,
                "settings": settings,
                "programs": [{"id": "p", "class": "comparable"}],
                "mismatches": [],
                "families": {
                    "rules": {"items": []},
                    "syntax": {"reason": "no syntax"},
                    "flips": {
                        "tier": 2,
                        "run": true,
                        "obligations": items.len(),
                        "items": items,
                        "not_generated": [],
                    },
                },
            });
            derive(&mut doc, &crate::KinkFlowSpelling);
            doc
        };

        // Without `[[coverage.pending]]`: no `pending` members, exit 0.
        let plain = make_doc(
            vec![flip_item(
                "flip--open",
                "refused",
                json!("not-admitted"),
                json!("consistency-open"),
            )],
            None,
        );
        assert!(plain["families"]["flips"].get("pending").is_none());
        assert!(plain["families"]["flips"]["items"][0].get("pending").is_none());
        assert_eq!(plain["families"]["flips"]["counted"], 0);
        assert_eq!(coverage_status(&plain), EXIT_YES);
        let plain_text = text(&plain).unwrap();
        assert!(plain_text.contains("not counted: 1 refused, 0 equivalent"), "{plain_text}");
        assert!(!plain_text.contains("pending flips:"), "{plain_text}");

        // Valid `[[coverage.pending]]` on `consistency-open`: exit 0, still `refused` and outside
        // `counted`, idempotent across a second `derive()`.
        let mut held = make_doc(
            vec![flip_item(
                "flip--open",
                "refused",
                json!("not-admitted"),
                json!("consistency-open"),
            )],
            Some(json!([{
                "flip": "flip--open",
                "ticket": "KR-1",
                "reason": "pair stays open"
            }])),
        );
        let first = held.clone();
        derive(&mut held, &crate::KinkFlowSpelling);
        assert_eq!(held, first, "derive must be idempotent with pending flips");
        assert_eq!(coverage_status(&held), EXIT_YES);
        assert_eq!(held["families"]["flips"]["counted"], 0);
        assert_eq!(held["families"]["flips"]["counts"]["refused"], 1);
        assert_eq!(held["families"]["flips"]["items"][0]["status"], "refused");
        assert_eq!(
            held["families"]["flips"]["items"][0]["pending"]["outcome"],
            "pending"
        );
        assert_eq!(
            held["families"]["flips"]["pending"],
            json!({
                "count": 1,
                "rows": [{"id": "flip--open", "ticket": "KR-1"}],
                "lapsed": [],
                "not_pending": [],
            })
        );
        assert!(expectation_lines(&held).is_empty());
        let held_text = text(&held).unwrap();
        assert!(
            held_text.contains("not counted: 1 refused (1 pending), 0 equivalent"),
            "{held_text}"
        );
        assert!(
            held_text.contains("pending flips:\n  flip--open [ticket KR-1]: pair stays open\n"),
            "{held_text}"
        );

        // Verdict on a pending flip -> `lapsed`, exit 1, stderr line.
        for status in ["distinguished", "undistinguished", "equivalent"] {
            let doc = make_doc(
                vec![flip_item("flip--open", status, json!("killed"), Value::Null)],
                Some(json!([{"flip": "flip--open", "ticket": "KR-1", "reason": "r"}])),
            );
            assert_eq!(coverage_status(&doc), EXIT_NO, "{status}: {doc:#}");
            assert_eq!(
                doc["families"]["flips"]["items"][0]["pending"]["outcome"],
                "lapsed"
            );
            assert_eq!(
                doc["families"]["flips"]["pending"]["lapsed"],
                json!([{"id": "flip--open", "ticket": "KR-1", "status": status}])
            );
            let lines = expectation_lines(&doc);
            assert_eq!(lines.len(), 1, "{lines:?}");
            assert!(lines[0].contains("drop [[coverage.pending]]"), "{lines:?}");
            assert!(text(&doc).unwrap().contains("lapsed pending flips:"));
        }

        // Changed refusal reason / front-end refusal / unreached / unknown -> `not-pending`, exit 1.
        for (status, kink_status, reason) in [
            ("refused", json!("not-admitted"), json!("inconsistent-mutant")),
            ("refused", Value::Null, json!("not-judged")),
            ("refused", json!("invalid-mutation"), json!("no-change")),
            ("unreached", Value::Null, Value::Null),
            ("unknown", json!("timeout"), Value::Null),
        ] {
            let doc = make_doc(
                vec![flip_item("flip--open", status, kink_status, reason)],
                Some(json!([{"flip": "flip--open", "ticket": "KR-1", "reason": "r"}])),
            );
            assert_eq!(coverage_status(&doc), EXIT_NO, "{status}: {doc:#}");
            assert_eq!(
                doc["families"]["flips"]["items"][0]["pending"]["outcome"],
                "not-pending"
            );
            assert_eq!(
                doc["families"]["flips"]["pending"]["not_pending"].as_array().unwrap().len(),
                1
            );
            let lines = expectation_lines(&doc);
            assert_eq!(lines.len(), 1, "{lines:?}");
            assert!(lines[0].contains("flip flip--open:"), "{lines:?}");
            assert!(text(&doc).unwrap().contains("invalid pending flips:"));
        }

        // `kink_status = "error"` keeps exit 2 even when marked pending.
        let errored = make_doc(
            vec![flip_item("flip--open", "unknown", json!("error"), json!("boom"))],
            Some(json!([{"flip": "flip--open", "ticket": "KR-1", "reason": "r"}])),
        );
        assert_eq!(coverage_status(&errored), EXIT_UNASKED, "{errored:#}");

        // Synthetic document naming a flip absent from `items` fails closed (`not_pending`, exit 1)
        // and reports the missing entry in both `--output text` and stderr `expectation_lines`.
        let missing = make_doc(
            vec![],
            Some(json!([{"flip": "flip--gone", "ticket": "KR-1", "reason": "r"}])),
        );
        assert_eq!(coverage_status(&missing), EXIT_NO, "{missing:#}");
        assert_eq!(
            missing["families"]["flips"]["pending"]["not_pending"][0]["id"],
            "flip--gone"
        );
        assert_eq!(
            missing["families"]["flips"]["pending"]["not_pending"][0]["reason"],
            "missing"
        );
        assert!(
            text(&missing)
                .unwrap()
                .contains("invalid pending flips:\n  flip--gone:"),
            "{}",
            text(&missing).unwrap()
        );
        let missing_lines = expectation_lines(&missing);
        assert_eq!(missing_lines.len(), 1, "{missing_lines:?}");
        assert!(
            missing_lines[0].contains("flip flip--gone:") && missing_lines[0].contains("KR-1"),
            "{missing_lines:?}"
        );
    }

    #[test]
    fn text_renders_assumptions_when_present_and_omits_when_absent() {
        let base = json!({
            "schema": COVERAGE_SCHEMA,
            "spec": {"refusal": null},
            "settings": {"depth": 1, "waivers": []},
            "programs": [],
            "families": {
                "rules": {"items": [], "obligations": 0, "covered": 0, "measure": null, "counts": {"fired": 0, "matched": 0, "unmatched": 0, "out_of_scope": 0, "claim_helper": 0, "invariant": 0, "declared_end": 0, "no_coverage_signal": 0}},
                "requirements": {"items": [], "obligations": 0, "covered": 0, "measure": null, "counts": {"covered": 0, "open": 0}},
                "syntax": {"items": [], "obligations": 0, "covered": 0, "measure": null, "counts": {"reached": 0, "unreached": 0, "productions": {"obligations": 0, "covered": 0}, "field_values": {"obligations": 0, "covered": 0}}},
                "flips": {"tier": 2, "run": false, "obligations": 0, "reason": "none", "items": []},
            },
            "targets": [],
        });
        let clean = text(&base).unwrap();
        assert!(!clean.contains("assumed totals"), "{clean}");
        assert!(!clean.contains("underspecified functions"), "{clean}");

        let mut with_assumptions = base;
        with_assumptions["assumptions"] = json!({
            "counts": {"assumed_totals": 1, "underspecified": 1},
            "assumed_totals": [{
                "label": "at9",
                "item": "crate::At9",
                "file": "src/lib.rs",
                "line": 42,
                "reason": "memory holds key 9",
            }],
            "underspecified": [{
                "label": "decode",
                "item": "crate::Decode",
                "file": "src/lib.rs",
                "line": 88,
                "reason": "only valid opcodes",
            }],
        });
        let rendered = text(&with_assumptions).unwrap();
        assert!(
            rendered.contains("assumed totals (1):\n  crate::At9 (src/lib.rs:42): memory holds key 9\n"),
            "{rendered}"
        );
        assert!(
            rendered.contains(
                "underspecified functions (1):\n  crate::Decode (src/lib.rs:88): only valid opcodes\n"
            ),
            "{rendered}"
        );
        assert!(
            !rendered.contains("--deny-assumed"),
            "default rendering should not report a --deny-assumed finding: {rendered}"
        );
        assert!(denied_assumed_lines(&with_assumptions).is_empty());

        let mut denied = with_assumptions;
        denied["assumptions"]["denied"] = json!(true);
        let denied_text = text(&denied).unwrap();
        assert!(
            denied_text.contains("finding: --deny-assumed rejected 1 reachable assumed totality\n"),
            "{denied_text}"
        );
        let stderr_lines = denied_assumed_lines(&denied);
        assert_eq!(
            stderr_lines,
            vec![
                "--deny-assumed: 1 reachable assumed totality found".to_owned(),
                "  crate::At9 (src/lib.rs:42): memory holds key 9".to_owned(),
            ]
        );
    }

    #[test]
    fn compact_omits_covered_and_delegated_items_and_compacts_flips_and_programs() {
        let mut doc = json!({
            "schema": COVERAGE_SCHEMA,
            "spec": {"outcome": "admitted"},
            "settings": {"depth": 2, "mcdc": [], "waivers": []},
            "programs": [
                {"id": "clean1", "class": "comparable", "cached": true, "verify": null},
                {
                    "id": "clean-expect",
                    "class": "comparable",
                    "cached": false,
                    "verify": null,
                    "expectation": {"verdict": "holds"}
                },
                {"id": "timed-out", "class": "timeout", "cause": "clock", "cached": false},
                {
                    "id": "bad-expect",
                    "class": "comparable",
                    "cached": true,
                    "expectation": {"verdict": "does-not-hold"}
                },
                {
                    "id": "incomplete-end",
                    "class": "comparable",
                    "cached": true,
                    "incomplete": {"end": "unimplemented", "ticket": "T-1"}
                }
            ],
            "summary": {
                "programs": 5,
                "comparable": 4,
                "covered": 5,
                "waived": 1,
                "open": 3,
                "by_package": {
                    "base": {"obligations": 0, "covered": 0, "waived": 0, "open": 0, "delegated": 1},
                    "ext": {"obligations": 3, "covered": 1, "waived": 1, "open": 1, "delegated": 0}
                }
            },
            "assumptions": {
                "counts": {"assumed_totals": 1, "underspecified": 0},
                "assumed_totals": [{"label": "baseAssumed", "reason": "kept in summary"}]
            },
            "lock": {"status": "unchanged"},
            "targets": [
                {"family": "rules", "item": "rule:open", "text": "cover open", "programs": ["clean1"]}
            ],
            "families": {
                "rules": {
                    "counts": {"fired": 2, "matched": 1, "unmatched": 0, "waived": 1, "delegated_dependency": 1, "out_of_scope": 1},
                    "items": [
                        {"id": "rule:fired", "status": FIRED, "matched_by": ["clean1"], "fired_by": ["clean1"]},
                        {"id": "rule:lapsed", "status": FIRED, "waiver_lapsed": "covered", "matched_by": ["clean1"], "fired_by": ["clean1"], "guard": {"raw": true}},
                        {"id": "rule:open", "status": MATCHED, "matched_by": ["clean1"], "fired_by": [], "uncounted": {}, "guard": {"raw": true}},
                        {"id": "rule:waived", "status": WAIVED, "matched_by": [], "fired_by": []},
                        {"id": "rule:delegated", "status": DELEGATED_DEPENDENCY, "matched_by": ["clean1"], "fired_by": ["clean1"]},
                        {"id": "rule:oos", "status": OUT_OF_SCOPE, "matched_by": [], "fired_by": []}
                    ]
                },
                "requirements": {
                    "counts": {"covered": 1, "open": 1, "undecided": 1},
                    "items": [
                        {"id": "req:cov", "status": "covered", "covered_by": ["clean1"]},
                        {"id": "req:open", "status": "open", "covered_by": [], "entered_by": ["clean1"], "witness": {}},
                        {"id": "req:undec", "status": UNDECIDED, "covered_by": [], "undecided_by": ["clean1"]}
                    ]
                },
                "syntax": {
                    "counts": {"reached": 1, "unreached": 1},
                    "binders": [{"axiom": "a", "variable": "VarX"}],
                    "items": [
                        {"id": "syntax:reached", "status": REACHED, "reached_by": ["clean1"]},
                        {
                            "id": "syntax:open",
                            "status": UNREACHED,
                            "reached_by": [],
                            "inspected_by": [],
                            "operand_of": [],
                            "built_by": [],
                            "inspecting": [{"module": "M", "index": 0}],
                            "building": [{"module": "M", "index": 1}],
                            "inspecting_rules": ["rule:open"],
                            "building_rules": []
                        }
                    ]
                },
                "parser_productions": {
                    "counts": {"reached": 1, "unreached": 1},
                    "items": [
                        {"id": "parser:ok", "status": REACHED, "reached_by": ["clean1"]},
                        {"id": "parser:miss", "status": UNREACHED, "reached_by": [], "uncounted": []}
                    ]
                },
                "rule_windows": {
                    "counts": {"covered": 1, "open": 1},
                    "items": [
                        {"id": "window:cov", "status": "covered", "covered_by": ["clean1"]},
                        {"id": "window:open", "status": "open", "covered_by": [], "uncounted": []}
                    ]
                },
                "flips": {
                    "run": true,
                    "counts": {"distinguished": 1, "equivalent": 1, "undistinguished": 1, "refused": 1, "not_generated": 3},
                    "items": [
                        {"id": "flip:dist", "status": crate::flips::DISTINGUISHED, "killer": "clean1", "occurrences": []},
                        {"id": "flip:eq", "status": crate::flips::EQUIVALENT, "occurrences": []},
                        {
                            "id": "flip:undist",
                            "status": crate::flips::UNDISTINGUISHED,
                            "occurrences": [{"reached_by": ["clean1"], "true_by": ["clean1"], "false_by": [], "undecided_by": []}],
                            "witnesses": [{"program": "clean1"}]
                        },
                        {"id": "flip:refused", "status": crate::flips::REFUSED, "reason": "consistency-open", "occurrences": []}
                    ],
                    "not_generated": [
                        {"id": "flip:b1", "reason": DELEGATED_DEPENDENCY},
                        {"id": "flip:b2", "reason": DELEGATED_DEPENDENCY},
                        {"id": "flip:ch", "reason": CLAIM_HELPER}
                    ]
                }
            }
        });
        let original_summary = doc["summary"].clone();
        let original_assumptions = doc["assumptions"].clone();
        let original_lock = doc["lock"].clone();

        compact(&mut doc);
        let after_first = doc.clone();
        compact(&mut doc);
        assert_eq!(doc, after_first, "compact must be idempotent");

        assert_eq!(doc["summary"], original_summary);
        assert_eq!(doc["assumptions"], original_assumptions);
        assert_eq!(doc["lock"], original_lock);

        // Programs: only the 3 anomalous entries remain, with accurate `programs_summary`.
        let kept_programs: Vec<&str> = doc["programs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| p["id"].as_str().unwrap())
            .collect();
        assert_eq!(
            kept_programs,
            vec!["timed-out", "bad-expect", "incomplete-end"]
        );
        assert_eq!(
            doc["programs_summary"],
            json!({"total": 5, "comparable": 4, "omitted": 2})
        );

        // Rules: fired, delegated-dependency, out-of-scope omitted (3); open, waived, and lapsed-waiver anomaly kept (3).
        assert_eq!(doc["families"]["rules"]["omitted_items"], 3);
        let kept_rules: Vec<&str> = doc["families"]["rules"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|i| i["id"].as_str().unwrap())
            .collect();
        assert_eq!(kept_rules, vec!["rule:lapsed", "rule:open", "rule:waived"]);
        assert!(doc["families"]["rules"]["items"][1].get("guard").is_none());
        assert_eq!(doc["families"]["rules"]["items"][1]["matched_by_count"], 1);

        // Requirements: covered omitted (1); open + undecided kept (2).
        assert_eq!(doc["families"]["requirements"]["omitted_items"], 1);
        assert_eq!(doc["families"]["requirements"]["items"].as_array().unwrap().len(), 2);

        // Syntax: binders removed, reached omitted (1); open kept without raw `inspecting`/`building`.
        assert!(doc["families"]["syntax"].get("binders").is_none());
        assert_eq!(doc["families"]["syntax"]["omitted_items"], 1);
        let kept_syntax = doc["families"]["syntax"]["items"].as_array().unwrap();
        assert_eq!(kept_syntax.len(), 1);
        assert_eq!(kept_syntax[0]["id"], "syntax:open");
        assert!(kept_syntax[0].get("inspecting").is_none());
        assert!(kept_syntax[0].get("building").is_none());
        assert_eq!(kept_syntax[0]["inspecting_rules"], json!(["rule:open"]));

        // Parser productions & rule windows: covered/reached omitted.
        assert_eq!(doc["families"]["parser_productions"]["omitted_items"], 1);
        assert_eq!(doc["families"]["parser_productions"]["items"].as_array().unwrap().len(), 1);
        assert_eq!(doc["families"]["rule_windows"]["omitted_items"], 1);
        assert_eq!(doc["families"]["rule_windows"]["items"].as_array().unwrap().len(), 1);

        // Flips: distinguished & equivalent omitted (2); undistinguished & refused kept (2);
        // `not_generated` collapsed to `not_generated_counts`.
        assert_eq!(doc["families"]["flips"]["omitted_items"], 2);
        let kept_flips: Vec<&str> = doc["families"]["flips"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|i| i["id"].as_str().unwrap())
            .collect();
        assert_eq!(kept_flips, vec!["flip:undist", "flip:refused"]);
        assert!(doc["families"]["flips"].get("not_generated").is_none());
        assert_eq!(
            doc["families"]["flips"]["not_generated_counts"],
            json!({"claim-helper": 1, "delegated-dependency": 2})
        );
        assert!(doc["families"]["flips"]["items"][0].get("witnesses").is_none());
        assert_eq!(
            doc["families"]["flips"]["items"][0]["occurrences"][0]["reached_by_count"],
            1
        );

        // Targets: `programs` replaced with `programs_count`.
        assert!(doc["targets"][0].get("programs").is_none());
        assert_eq!(doc["targets"][0]["programs_count"], 1);
    }
}
