//! Per-input pattern checks (flow F-18): does some run of a corpus program, from its input, reach
//! a state that matches a pattern written in K? The LLM proposes a pattern it thinks a test should
//! hit and writes a program meant to hit it; kink validates the claim (an anti-hallucination check)
//! and caches the answer ([`crate::query`]). The initial state, every reached state and the final
//! states all count. "Every path hits" is not asked.
//!
//! **`PATTERNS.toml`** ([`PatternList`]): `[[pattern]]` entries with a unique non-empty `id`, a
//! `pattern` and optional `programs` (the corpus programs the author claims hit it: the per-input
//! claims), `expect` (`"no"`: the author claims no program hits it), `note` and `imports` (the
//! K modules its text names beside the main module: "Vocabulary", below). Every pattern is
//! also an obligation of the corpus, "some program's run reaches a state matching it", which
//! `query` discharges by a witness ([`crate::query`]). Decoding is strict, as for `FLOW.toml` and
//! `MUTATIONS.toml`: an unknown key, a value of the wrong type, a duplicate or empty id or program
//! id, `expect` beside `programs`, and a claimed program the manifest does not have are errors
//! naming the key. Decoding reads a table's keys and the types of their values
//! ([`WrittenPattern`]), and then checks the pattern ([`WrittenPattern::checked`]); a front end
//! that compiles patterns written in another language (a KRS patterns package) gives them as
//! written, and they pass the same checks. A corpus declares its lists in `FLOW.toml`
//! (`[[patterns]]`), and the patterns a command asks are assembled from them, or from the one
//! list the command line names ([`declared`]).
//!
//! **Chains** ([`chain`]): a `[[pattern]]` may write `steps = [{ pattern = "...", unless =
//! "..." }, ...]` in place of `pattern`: some path of the run passes states matching each step in
//! order, under one assignment of the variables the steps share, with no state matching a step's
//! `unless` between it and the step before. Each step and each `unless` is lowered as a single
//! pattern is, and the variables the parts share are checked ([`Lowering::lower_chain`]). A
//! `steps` of one step without `unless` is that step's `pattern`.
//!
//! **Explanations** ([`explain`]): the parts of a lowered pattern (the cells it names, the
//! conjuncts of its condition) and the weaker patterns that each leave one out, which `query`
//! asks to explain a refuted claim or an open obligation ([`crate::query`], "Explanations").
//!
//! **The chain route** ([`Route::ChainRun`], [`Searcher::run_chain`]): a chain is asked of a
//! program by the program's run as the stopped route makes it, with the corpus's stop, or with no
//! stop on a corpus without `[stop]` (every path then ends where the definition's run ends), the
//! manifest's `max_depth`, `baseline_max_work` and `time_ms`, and the chain run's work budget
//! ([`ChainWork`]) in place of `baseline_max_polls` ([`Searcher::run_chain`]), matching the
//! chain along every path it explores (kink-campaign `Stop::execute_result_chain_matching`) with
//! proof agreement on every part, under a cap of partial occurrences per path (kink-campaign
//! `CHAIN_PARTIAL_CAP`), and kink-campaign
//! `judge_chain_matches` answers it, resting a hit and a `no` on the readings of the program's
//! start as the stopped route does ("The start"); [`judge`] then applies the premises every
//! route shares. A
//! chain is never asked by a search, also on a corpus without `[stop]`: the run's matcher is the
//! one evaluation of a chain, and the run has a counted work bound, where a search has only the
//! clock. A run that matches a chain merges two states only when their paths' chain progress
//! agrees, so it can explore more states than the program's run without the chain, and so more
//! than the program's baseline run, which completed. A chain run is therefore a run of the program
//! other than its baseline, as a mutant's run is, and it is bounded as a mutant's run is: by
//! `max(work_factor × P, P_max)` polls (k-rust `max_polls`), `P` the polls of the program's
//! baseline run and `P_max` the largest of the corpus's comparable programs (FB45-KINK), so a run
//! asked of a program does at most `work_factor` program-worths of work, on every corpus: a stop
//! ends each path at its last stop event, but bounds neither a path that meets no stop event
//! before `max_depth` nor the number of paths, so with `[stop]` too the clock was the only bound
//! of a chain run's total work without `baseline_max_work`. `baseline_max_work`, a bound of a run
//! of the baseline's definition, still applies, and the run ends at whichever bound it reaches
//! first; both are counted. A program whose baseline is not comparable has no `P`: its bound is
//! `P_max`, and a `no` is withheld there anyway (the baseline premise of [`judge`]), while a hit
//! within the bound stands. A corpus none of whose programs counted polls gives no bound, and the
//! chain is not run: its answer is `unknown`, never one the clock decides. A run a bound cut is
//! `unknown` for the work bound, never for the chain; one the bound of polls cut
//! ([`SearchOutcome::WorkCut`]) is cut at the same poll on every host, so its `unknown` is a
//! function of the request, which a query caches under the key that names the bound
//! ([`crate::query`]). A hit's witness is
//! the completion's last step at the top level (`depth`, `state`), `bindings` every variable of
//! the chain's steps that the author wrote, once each (the steps' own bindings, which the run
//! reports), `rules` null, and `steps`, each step's `{step, depth, state, bindings}`
//! ([`chain_witness`]), with the readings the completion's path took and the start's
//! (`readings`, "A witness").
//!
//! **Lowering** ([`Lowering`]). A pattern is K text, parsed by the specification's own grammar: it
//! is compiled by k-rust's public `kompile::compile_search_pattern` (the compiler `krun --pattern`
//! uses), which parses the text as the content of a rule (`#RuleContent`) in the main module's
//! rule grammar of the admitted definition and lowers it with the passes a rule's left-hand side
//! goes through (anonymous variables, semantic casts, cell completion, macro expansion, sort
//! injection as a left-hand side) against the execution definition of the specification's own
//! compile (`CompiledKoreArtifacts::execution_definition`, which k-rust documents as the context a
//! standalone surface pattern must use). The KORE target is `\and(body, P...)`, with one predicate
//! `P` for each conjunct `C` of a `requires`, or `\and(body, \top)`: a `requires` is supported.
//! k-rust emits each `P` as it emits a rule's condition (`module_to_kore::predicate_at`): for a
//! plain Bool conjunct, which is every pattern kink has met, `P` is `\equals(C, true)`; since
//! k-rust MLP/9 (head 8c34a8ab6, merge 7b516dfd0) a conjunct with matching-logic connectives on
//! its spine (`#Equals`, `#Or`, `#Not`, `#Implies`, `#Ceil`, a quantifier) compiles too, its
//! connectives as predicate connectives and each Bool term below them as `\equals(_, true)`.
//! As for a rule's condition, k-rust instantiates it with the definedness of its atoms, so a
//! `requires` undefined at a state does not hold there: that state does not match, which can give
//! a final `no` (a refuted claim); one whose definedness k-rust cannot decide is undecided
//! (`unknown`).
//! k-rust refuses an `ensures` and a variable that occurs only on a rewrite's right side (a pattern
//! denotes the configurations its left side matches). The compiled target must then pass the
//! backend's verified admission of a standalone pattern (`verify_standalone_pattern`), as `krun`
//! requires, so a pattern naming a symbol the baseline's compiled definition lacks is refused.
//! Any refusal is `invalid-pattern` with k-rust's message, and the pattern never runs. No overlay
//! module is loaded and the definition is not compiled again: the compile of the admission is the
//! one every program runs on.
//!
//! **Tokens and variables** ([`token_shadowing_refusal`]). K text reads a capitalised name as a
//! variable before any token regex of the module can read it, so where a sort the name stands
//! at has a token of that spelling (`syntax Name ::= r"[A-Z][a-zA-Z]*" [token]`, or `Id`), the
//! text `<out> Other </out>` reads as a variable, which matches every term there, though its
//! author may have meant the token `Other`. A pattern that matches every term at a place states
//! nothing about it: an expectation written so is met by any end, and a query hits any state. So
//! a pattern whose text writes such a variable does not lower: the refusal names each one (k-rust's
//! `CompiledSearchPattern::token_shadowing_variables`, in order of first occurrence), the place it
//! stands at, the sorts it is a token of, and both readings: `#token("Other", "Name")` writes
//! the token, and a written sort cast (`Other:Name`, `Rest:K`) writes the variable, which is how
//! K text declares one. A variable at `K` or `KItem` is one where its name is a token of any
//! sort, since every term stands there; `_`, `_Other` and the variables the compiler generates
//! are no spelling of a name, and a variable cast on any occurrence is written as one. The check
//! is part of the lowering, so every reader of K pattern text (a query pattern, a chain's steps
//! and `unless`, a K flow's `[expect] ends`, an answer's cell and reason, a fuzz pattern goal)
//! refuses such a text at its own stage, with its own reason.
//!
//! **Vocabulary** ([`PatternEntry::imports`], [`Lowering::lower_importing`]). A pattern is a
//! question about the specification's runs and no sentence of the specification, so which
//! operations its text may name is the pattern's own: a condition may join two tests with
//! `andBool`, or test a key with `in_keys`, whether or not a sentence of the specification does.
//! A K module's sentences name what the module imports, and the main module imports what its own
//! sentences need, so a pattern read in the main module alone could name only that. A pattern
//! therefore names its own `imports`, and its text is read in a module that holds no sentence
//! and imports the main module, the modules the main module imports (what the main module's own
//! sentences see), and the pattern's imports: the K text of a pattern is the content of a rule
//! of that module. The module is added to a copy of the parsing definition and of the execution
//! definition and to nothing else: it declares no sort, symbol or rule, the specification's
//! compile, its KORE and the definition every search runs on are untouched, and the target must
//! still pass that definition's admission. That admission decides what a pattern may name: the
//! compiled definition holds the symbols of the modules the main module imports, directly or
//! through a module it imports, publicly or privately (`INT` imports `BOOL` privately, so a
//! specification that computes with integers holds `BOOL`'s symbols, which its own sentences
//! cannot name), and a pattern that names an operation of another module is refused there,
//! the refusal naming the import outside them. A pattern with no `imports` is read in the main
//! module itself, as before the key existed. A list's author writes the key; a KRS patterns
//! package's clauses carry the builtin modules their steps name, which the KRS front end derives
//! as it derives a module's imports from its sentences.
//!
//! **Evaluation** ([`Searcher`]): one k-rust `search_pattern_kore` per (pattern, program) on the
//! baseline, from the program's start (below): search type all (`=>*`, every reachable
//! configuration, the initial one included), state set, `max_results` 1 (the search stops at the
//! first match), the manifest's `max_depth` and simplifier iterations, under kink's watchdog of
//! `budget.time_ms`. A search has no work budget at k-rust 0068938b1 (KINK-24, drafted), so the
//! clock is its only bound on a runaway program.
//!
//! **The start** (`Searcher::start`). A search asks what the program's run reaches, so it starts
//! where that run starts. The program's initial state, as kink-corpus assembles it, is the
//! application of the definition's top cell initializer to the configuration map; a run does not
//! send it as given but the start the definition admits in kink's reading mode (kink-native
//! `admitted_start`, k-rust `KompiledStart::admit`): the constructor pattern the initializers'
//! equations give, which denotes the configuration the application denotes and holds no
//! `KConfigVar` domain value, so the search compares no configuration map's keys and takes no
//! kk:t440-hookless-token-dv reading for them. A search starts there too. Where that start's
//! content rests on a reading (kk:t439-kompiled-start's `initializer-value`, where it writes
//! `<generatedCounter>`'s content), every answer the search gives rests on it, as every leaf of the
//! run does. The request passes those readings to k-rust (`startReadings`, kink-native
//! `start_reading_args`), which takes them at the start: in default mode, kink's, it records them
//! on every state the search reports, each match's path among them, and on the search's own
//! list, so a hit and a `no` are decided by them as by every reading the search took (below;
//! [`decided`]). Until SEARCHPAT kink added them to those two lists itself after the search; the
//! answers of a default-mode search, the only mode kink searches in, are the same, so no key
//! names the change (a stored answer's key holds kink's build and k-rust's revision, `crate::query`
//! `answer_key`, and kink has no version of the pattern request). A strict search would stop at
//! the start, at `open(start-counter)`, taking no reading of it, as a strict run does. In default
//! mode, kink's, a start whose constructor pattern cannot be built is the application itself,
//! which the search evaluates, resting on no content reading, as the run's start is; a start
//! admission refuses (an initializer looks up a variable the state does not bind) starts no run,
//! and the answer is `error`, as for a program that is not admitted. The search from an end or a
//! reached state (the stopped route's bindings, an expected end) starts at that state, which
//! admission leaves as given. The stopped and chain routes' runs (below) start at the same start:
//! kink-native's adapter admits the program's initial state as the run's, and every leaf of the
//! run lists the start's readings, so a leaf that lists an undecided one is no end and gives no
//! `no`. The run's matcher reads no reading of a reach, so each route also admits the start itself
//! ([`Searcher::start`]) and rests its answer on those readings ([`run_rests_on_start`]): one no
//! registry choice takes makes a hit or a `no` open (`unknown`), with the cause a search gives,
//! and a start admission refuses is the search's `error`, before the run is asked.
//!
//! **The stopped route** ([`Route::StoppedRun`], [`Searcher::run_stopped`]): on a corpus with
//! `[stop]` the case's system is the truncated one, whose every path ends at its last stop event
//! or at its own end, so a search of the definition's own reachable states would ask about states
//! no case has. Each (pattern, program) is then the program's run as every campaign of the
//! command makes it (kink-campaign `Stop::execute_result_matching`: the stop's rules, the
//! program's count and the stop's condition in one execute request, all paths, state set, the
//! manifest's `max_depth`, `baseline_max_work`, `baseline_max_polls` and `time_ms`: the run is
//! the program's baseline result run, so the bounds of one bound it, and a run
//! `baseline_max_polls` cut ends in a `poll-bound` leaf, which is no end of the truncated system,
//! so it is `unknown` with the bound and its value in its cause, never a `no`, while a hit reached
//! before the cut stands), matching every state it reaches
//! (k-rust `match_states`) with proof agreement, so a state is refuted only where both
//! evaluation modes refute it (a refutation in execution mode alone may rest on a value the
//! definition leaves open that nothing records; for a pattern that evaluates nothing agreement
//! costs a second match and changes no verdict); kink-campaign `judge_matches` answers it, and [`judge`] then applies
//! the premises both routes share (the load's facts, data, the initial state, the baseline
//! class). Like a search's, its answer rests on the readings of the program's start ("The
//! start"): a hit or a `no` only where each is decided. A hit also rests on the readings its
//! reach's path and match took (kink-campaign `MatchUnknown::UndecidedReading`). A hit's witness is the reached state and
//! its depth, the bindings of an unconditional match of the pattern against that state (a search
//! of depth 0 from it, bounded work under no clock), or `{absent: reason}`, and `rules` null: the
//! run reports no path to the state.
//!
//! **A witness** is kept as facts, `{depth, state, bindings, rules, readings?}`, the state and
//! every binding's variable and value as whole KORE text: what the cache record stores and
//! `--verify` compares. A hit is an existential claim, "the program's run reaches a state matching
//! the pattern", and it holds under the decided readings of KCore's registry its computation took
//! (each route answers a hit only where every one of them is decided), so the witness lists them:
//! `readings`, the ids (`<entry>#<reading>`, kink-native `reading_id`) sorted by id, each once, of
//! the readings of the program's start ("The start") and those the matched state's path and
//! match took (a search's matched state and match, a stopped run's reach, a chain completion's
//! path; a chain's match takes none). It is left out where the hit took no reading, so such a
//! witness has the bytes it had before the member existed ([`resting_on`]). A search's hit also
//! rests on its check that the matched state is defined ([`defined_state`]), which answers only
//! under decided readings but lists none, so those are not on the witness. A document prints it for a reader when it is written ([`rendered_witness`]): the
//! state listed by its cells, those the pattern names printed in full as K text and every other
//! shortened by its structure, and each binding printed likewise (`crate::evidence`, "A query
//! witness"), so a cached hit is printed as a live one is, and how a witness is printed is in no
//! key.
//!
//! **Answers** ([`judge`]):
//! - `hit`: the search returned a decided match: no condition (`constraints` empty), no diagnostic
//!   of the match or of the matching state's path, a state that carries no predicate, a state whose
//!   term is defined (below), no hook application the search left unevaluated (below), and the
//!   watchdog did not fire. A hit is sound even when the run read a value the definition leaves
//!   open (an implementation-chosen hook, an operand a short-circuiting backend may skip, an
//!   initial state flagged for either): k-rust's choice is one model of the definition, and the
//!   claim is existential. For the short-circuit reading this is K's own latitude: `domains.md`
//!   says `andBool` and `orBool` "may be short-circuited in concrete backends" and that `#if` "does
//!   not short-circuit on symbolic backends", so k-rust's strict reading (a condition with an
//!   undefined operand is undefined, and the rule does not apply) is one reading K allows. The
//!   consequence: a hit may be on a state that only the strict reading reaches (for example an
//!   `owise` rule that fired because another rule's condition was undefined), which a
//!   short-circuiting backend might not reach.
//!
//!   **A defined state.** A reached state that holds an irreducible application of a function not
//!   declared total (a user function with no equation for its argument: `f(3)` where `f` has an
//!   equation for `f(0)` only) denotes no configuration wherever that application is undefined.
//!   k-rust's search match states each fact of the state's definedness it leaves undecided in its
//!   condition (k-rust-backend `search.rs`, `SearchMatch::constraints`; `docs/compatibility.md`,
//!   "Search results"), so the match on such a state carries `\ceil(f(3))` and is not decided
//!   (above). kink does not rest the hit on that condition alone: it also runs its own check of
//!   the state, below, which refuses at least what the empty condition refuses on the states a
//!   hit can have (ground, no predicate). (A hooked partial
//!   operation k-rust evaluates is not such a case: k-rust evaluates `7 /Int 0` or a lookup of a
//!   missing map key to bottom, so the step to it has no successor, the state is never reached,
//!   and the answer is a correct `no`.) So a hit also needs the matched state's term, and with it
//!   every binding, to be defined: the state is internalized on the searcher's definition and
//!   must be shown to exist by k-rust's one existence predicate
//!   (`BackendDefinition::ground_defined`, fz26 KRUST-ANYWHERE-HEAD: ground, and its definedness
//!   walk owes nothing; every application's symbol is a constructor, a function the definition
//!   declares total, or a `value-production` symbol, such as SIMPLE's `_[_]`, whose application
//!   no equation of its head can reach, which that declaration makes a value of its sort, or a
//!   partial application k-rust shows defined: by an unconditional ceil equation whose condition
//!   simplifies to `\top`, or by its source-checked observation catalog (a compiler sort
//!   projection on its exact image, a field of a one-constructor sort; since k-rust 68e362935 and
//!   fdb3ac1a5, re-read at kink27 R1-TRUST); a hooked map lookup or list access it leaves
//!   unevaluated owes its key membership or length bound, which is never discharged here; every
//!   collection a map or set whose keys k-rust shows apart, or a list, over such subterms; it
//!   accepts every state the stored `ceil_free` attribute, read before, accepts) and hold no
//!   term-level `\and` anywhere (the walk owes nothing for `\and(a, a)`, but kink refuses every
//!   conjunction; no K rule writes one on a right-hand side, so this refuses no state known to be
//!   reached). A state that is not, or whose definedness kink cannot read (it does not
//!   verify or internalize on that definition, k-rust provides no stack for it, or k-rust
//!   panics), makes the answer `unknown` (`undefined-state`).
//!
//!   **An unevaluated hook** (KINK-R4, KINK-HOOKED-VP-QUERY-HIT). `ground_defined` counts an
//!   irreducible `value-production` application as a value from its declaration alone, also when
//!   its symbol is hooked and k-rust left it unevaluated (a hook k-rust does not evaluate, or a
//!   `Bytes` result its memory allowance refused). Where such a hook is undefined at its
//!   arguments, the state denotes no configuration and the step to it has no successor, which
//!   k-rust did not compute; no path diagnostic records it. So a match is a hit only when the
//!   search response's `unsupportedHooks` and `allowanceRefusals` lists are empty; otherwise the
//!   answer is `unknown` (`unsupported-hook`). The lists are the search's as a whole, so an entry
//!   on another branch also refuses the hit (fail-closed), and a non-empty list also makes a
//!   completed exploration incomplete (no `no`, below).
//! - `no`: the exploration completed (k-rust's `incomplete` list is empty, the watchdog did not
//!   fire, and the search left no hook application unevaluated, its `unsupportedHooks` and
//!   `allowanceRefusals` lists empty: KINK-R4 review N2, since such an application's value, or its
//!   undefinedness, decides successors k-rust did not compute; and the search read no value the
//!   definition leaves open, its `implementationChosenValues` list empty: kink27
//!   R3-CENSUS-RUNLEVEL, since k-rust's classes are judged per run rather than by the census, and a
//!   search lists every class value it took, the pattern's own matching included, so with one on
//!   the list another model of that value may reach the pattern; and, on a definition whose
//!   short-circuit analysis flags a rule, or for an initial state that applies a function or
//!   operator whose value depends on the short-circuit reading, the search's `shortCircuitReadings`
//!   list holds no entry that counts, as kink-campaign judges a run's list, kink-native
//!   `DefinitionExclusions::short_circuit_excludes` and `state_exclusion`: an empty list means that
//!   every evaluation the search used, the normalization of its start included, gives the same
//!   value under a reading that skips the operand after a deciding one, so its states and its
//!   exploration are that reading's too, while an entry that counts is a place where another
//!   reading may reach another state; a backend that lists no readings gives no `no` there), and
//!   also the program's baseline run, kink's plain state-set run of the same initial state under
//!   the same budget (the result cache), is `comparable`: complete and free of every exclusion
//!   kink-campaign reads (a stack stop the run counted, a load stack stop, a contradicted claim, a
//!   short-circuit reading that counts on its list, an allowance refusal); the definition passes
//!   decision 1's census and kink's other definition exclusions (no implementation-chosen hook, no
//!   condition equating two terms, no load stack stop), and so does the initial state (it applies
//!   no such hook, kink-native `state_references_implementation_chosen`); and the search received
//!   no undecided solver answer (its count is zero, below). Another model of an open value could
//!   reach the pattern, so a `no` is relative to the definition only when no implementation-chosen
//!   value is in play. Under the Z3 profile a `no`'s cause names the count that licensed it.
//!
//!   **Undecided solver answers** (KINK-query-no-z3). A search's decisions take the answers of
//!   the solver k-rust's facade gives the operation, and every one of them passes through the
//!   facade's counting solver (`Backend::with_solver_on`, `smt::UndecidedCounting`), which notes
//!   each undecided answer in the innermost open operation record of the thread
//!   (`stop::with_operation_record`); [`Searcher::search`] opens one around the search and reads its
//!   `unknown_answers`. An answer is one of: a decided answer (`Sat`, `Unsat`, a validity verdict, a
//!   model), a fact about the query and the build; a failure (`Err`: a query that does not
//!   translate, a script Z3 rejects, an internal error of Z3, no solver), also a function of the
//!   query and the build; a model `Unknown` that reports an approximate translation, a fact about
//!   the query; an undecided `Unknown` (a query Z3 did not decide within
//!   `budget.smt_resource_limit` and its retries, or did not decide by its incompleteness), the
//!   one kind counted; or a stop (a cancellation, a failed prelude), which ends
//!   the search ([`outcome`]: the clock, or `error`) or the state it met (an incomplete entry), so a
//!   completed exploration has none. Every query kind goes through that solver: a rule's condition
//!   and its remainder, an equation's side condition, a definedness obligation, a state's
//!   feasibility and the pattern's match against each state, since the backend builds no solver of
//!   its own outside the caller's (the load's discharge and critical-pair check use none, and run
//!   before the search, detached from it). The record is the calling thread's, and the search runs
//!   on it (a deeper stack is a segment of the same thread). Work isolated from the run
//!   (`coverage::isolated`, a condition record or execute's state matcher) is counted by no record,
//!   and the search request asks for none of it. So a completed search whose count is zero took
//!   every decision from decided answers and failures: from facts about its queries (the
//!   definition's `smt-hook` and `smt-lemma` claims are trusted as every claim of the baseline is,
//!   and an `Unsat` is no K valuation on every definition kink answers on, since a condition
//!   equating two terms makes every answer unknown), and from failures, which k-rust reads as no
//!   refutation wherever a search takes a solver answer: only a decided `Unsat` or refutation
//!   refutes a condition, a match or a state. Without Z3 every failure is `Unavailable`; under Z3 a
//!   query can also fail with `Translation`, `SolverFault` or `MalformedScript`, which no portable
//!   run exercises, so the `no` also rests on k-rust reading those as no refutation, which
//!   `kink/trust.md` checks site by site. Such a `no` rests on nothing else the portable
//!   profile's does not, besides Z3's decided answers. The solver's caches hold decided answers
//!   only, and k-rust's memos of condition verdicts close inside the search, so a served verdict
//!   that rested on an undecided answer was counted when the search first decided it. A search
//!   that counted an undecided answer gives `unknown` with its count: its `no` would also rest on
//!   every consumer of an undecided answer reading it as no information about reachability, a
//!   premise the portable profile, whose solver never answers `Unknown`, does not exercise.
//!
//!   **A pattern holding an equation-head application** (fz26 KRUST-ANYWHERE-HEAD, review N5),
//!   such as SIMPLE's `array(_, _)[2]`, which an `anywhere` rule reduces. Neither the pattern
//!   compiler nor the search normalizes the pattern (the facade verifies and internalizes it,
//!   `prepare_backend_match_target`), and it need not: the search matches its target in k-rust's
//!   `Implies` mode, which reads an application of an equation head in the pattern as the value of
//!   its normal form, never by its root as written (k-rust-backend `matching`, `pattern_reading`).
//!   A reached state compared at such a position leaves the match undecided, so the exploration is
//!   incomplete and the answer `unknown`; a `no` rests only on refutations at positions the
//!   matcher reads as values, which hold whatever the equations make of that application.
//! - `unknown`, with its cause, in every other case: a depth bound, the clock, an undecided step
//!   or match, a matched state not shown defined, a stack-exhausted state, the census, a load
//!   stack stop, a baseline run that is not comparable, an undecided solver answer the search
//!   received.
//! - `invalid-pattern` (above) and `error` (a program that is not admitted, a start the
//!   definition does not admit, a search k-rust refuses).
//!
//! **Premises** (the kink-flow README, "Checking a pattern", states them for the reader). Every
//! answer rests on k-rust's search being sound and exact for "some reachable state matches" under
//! the state set (M-2: on IMP and IMP++ it found the distinct states and hits stepping finds), on
//! k-rust's parser and pattern compiler being the authority on what a pattern denotes, and on the
//! baseline's own claims being trusted, as every baseline run does. Load stack stops are read on
//! the backend every search runs on and make both answers unknown, as does a condition equating
//! two terms (`equals-condition`, a gap of k-rust's own answers). A search does not count the
//! stack stops it dismisses while it only refines a result (k-rust `docs/compatibility.md`,
//! "Execute"), so the run-level count kink requires of a comparison is not available for a search.
//! k-rust states at every site a search can reach that the kept outcome is sound: a definedness
//! condition is kept unsimplified, a fold is forgone. Such a stop can leave a condition on a state
//! or a step or a match undecided, and the answer is then `unknown` (an incomplete entry, a match
//! with a condition), but it cannot make a decided match or a completed exploration false: whether
//! an answer is definitive can depend on the host's stack, its truth cannot. For a `no` the
//! baseline run's own count is required to be zero as well, over the same states. A detected
//! contradicted claim does not end its path: since k-rust KINK-18/2 (head 16e88a6d4, merge
//! 7d4c588f9) a path whose decisions rest on one goes on (a condition refuted through it, an `owise`
//! alternative after it, a candidate it removed), and the `contradicted-claim` record is a path
//! fact on the path's states, witnesses and matches, and on the search response's
//! `contradictedClaims` list (k-rust `docs/compatibility.md`, "A contradicted `total` attribute is
//! named, not repaired"). A hit needs a match and a state path with no diagnostic, so a witness
//! whose path rests on a detected contradiction is `unknown`, never a hit. A `no` needs a
//! comparable baseline run, and a record on that run excludes it (so the program is not
//! comparable), on a leaf or, since re-pin adoption A-1, on the run's `contradictedClaims` list
//! (work that ended on no leaf, the load), as a contradicted `total` on a leaf does. kink does not
//! read the search response's list yet (re-pin adoption A-2 will), so a record of the search's own
//! work that ended on no leaf is not seen; such a contradiction rests on the baseline's claims,
//! which are a premise (above). No pattern answer ever feeds a kill or a mutation verdict: pattern-only differences
//! stay unknown by design.

use crate::{
    admit::AdmittedSpec,
    evidence::{EndReader, VALUE_CAP},
    manifest::{Budget, FlowManifest, ManifestError},
    results::{SIMPLIFICATION_ITERATIONS, execution_budget, sentence_value},
};
use k_rust::backend::ShortCircuitReadingOutput;
use k_rust::{
    backend::{
        BACKEND_SCHEMA_VERSION, Backend, BackendError, IncompleteSearchOutput,
        KorePatternSearchResponse, SearchFailureOutput, SearchMatchOutput, SearchPatternRequest,
        SearchPatternsRequest, SearchStateOutput, SearchTypeArg,
    },
    definition::{
        AttributeKey, Attributes, Definition, FlatImport, FlatModule, ResolvedDefinition,
        configuration::declared_cells,
    },
    k_rust_backend::{
        definition::{BackendDefinition, DefinitionError},
        stop::{CancellationToken, StopCause, with_operation_record},
    },
    kompile::{
        CompileSearchPatternError, ProgramGrammar, TokenShadowingVariable,
        compile_search_pattern_with_splits,
    },
    kore::{
        ast::{Associativity, Definition as KoreDefinition, Pattern, Sentence, Sort},
        canonical::{CollectionLaws, Overlap, order_collections},
        json as kore_json,
        parser::{parse_definition, parse_pattern},
        query,
    },
};
use kink_campaign::{MatchAnswer, MatchUnknown, UndecidedReason};
use kink_native::{
    coverage::{Authorship, RuleAuthors},
    exclusion::{DefinitionExclusions, Exclusion, state_references_implementation_chosen},
    execution::{
        AdaptedExecution, DefinitionTables, ExecutionAdapter, HaltClass, MatchedState,
        READING_MODE, ReadingOutput, ResultRun, RunFacts, RunStart, SolverProfile,
        StateMatchRequest, UndecidedMatchReasonOutput, reading_id, start_reading_args,
        start_readings, undecided_reading,
    },
};
use kink_patch::{Sha256Digest, canonical_json, payload_digest};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};
use toml::{Table, Value as TomlValue};

pub mod chain;
pub mod declared;
pub mod explain;
pub use chain::{
    CHAIN_DOMAIN, CHAIN_LOWERING_VERSION, LoweredChain, LoweredStep, LoweredUnless, StepText,
};
pub use declared::{KrsPatternPackages, KrsPatterns, PatternSource, declared_patterns};

/// The lowering of a pattern's K text to its KORE target ([`Lowering`]), a component of every
/// cached answer's key: it changes whenever kink changes how a pattern's text becomes a target.
pub const LOWERING_VERSION: &str = "kink-flow/pattern-lowering/v1";
/// Domain of a pattern's digest: its KORE target and the variables the compiler generated.
pub const PATTERN_DOMAIN: &str = "kink-flow/pattern/v1";
/// The answer of a refused pattern.
pub const INVALID_PATTERN: &str = "invalid-pattern";
/// The search every check of a corpus without `[stop]` makes, as the cache key names it.
pub fn search_modality() -> Value {
    json!({"search_type": "all", "result_modality": "state-set", "max_results": 1})
}

/// The run every check of a corpus with `[stop]` makes ([`Searcher::run_stopped`]), as the cache
/// key names it: one execute request of every path, state set, matching every state it reaches.
pub fn stopped_modality() -> Value {
    json!({"route": Route::StoppedRun.name(), "search_type": "all", "result_modality": "state-set"})
}

/// The run every check of a chain makes ([`Searcher::run_chain`]), as the cache key names it:
/// one execute request of every path, state set, matching the chain along each path, keeping at
/// most `partial_cap` partial occurrences per path.
pub fn chain_modality(partial_cap: usize) -> Value {
    json!({
        "route": Route::ChainRun.name(),
        "search_type": "all",
        "result_modality": "state-set",
        "partial_cap": partial_cap,
    })
}

/// The work budget of a chain run (module docs, the chain route; `[budget] work_factor`): a bound
/// of polls (k-rust `max_polls`), `max(work_factor × P, P_max)`, where `P` is the polls of the
/// program's baseline run and `P_max` the largest `P` of the corpus's comparable programs, the
/// bound of every mutant's run of the program ([`Budget::poll_bound`]). A chain run is a run of
/// the program other than its baseline, as a mutant's run is, so it does at most `work_factor`
/// program-worths of work, and at least the work of the corpus's most expensive baseline. A
/// program whose baseline is not comparable has no `P`, and its bound is `P_max`. The bound only
/// stops a run: a run it does not stop is the run without it (k-rust, "Poll budget"), and the
/// count is a function of the request and the definition, so a run it stops is decided
/// ([`SearchOutcome::WorkCut`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ChainWork {
    /// The bound of polls.
    pub bound: u64,
    /// `P`, the polls of the program's baseline run; `None` where that run is not comparable.
    pub baseline: Option<u64>,
    /// `work_factor`.
    pub factor: u64,
}

impl ChainWork {
    /// The work budget of a chain run of a program whose baseline run counted `baseline` polls,
    /// in a corpus whose comparable programs' largest count is `floor`; `None` when no program of
    /// the corpus counted any (`floor` and `baseline` both `None`): no bound is derived then.
    #[must_use]
    pub fn derived(budget: Budget, baseline: Option<u64>, floor: Option<u64>) -> Option<Self> {
        let floor = floor.into_iter().chain(baseline).max()?;
        Some(Self {
            bound: budget.poll_bound(baseline.unwrap_or(0), floor),
            baseline,
            factor: budget.work_factor,
        })
    }

    /// What a cause says of a run the bound cut: `the chain run used more than 5 × the program's
    /// baseline's 1234 polls (6170), its work budget ([budget] work_factor)`, or, where the
    /// corpus's floor is the bound, that the run used more than that many polls, the polls of the
    /// corpus's most expensive baseline run. A function of the bound and the baseline's count,
    /// never of a clock.
    #[must_use]
    pub fn clause(self) -> String {
        let Self {
            bound,
            baseline,
            factor,
        } = self;
        match baseline {
            Some(baseline) if baseline.saturating_mul(factor) >= bound => format!(
                "the chain run used more than {factor} × the program's baseline's {baseline} polls \
                 ({bound}), its work budget ([budget] work_factor)"
            ),
            Some(baseline) => format!(
                "the chain run used more than {bound} polls, its work budget: the polls of the \
                 corpus's most expensive baseline run, above {factor} × this program's baseline's \
                 {baseline} ([budget] work_factor)"
            ),
            None => format!(
                "the chain run used more than {bound} polls, its work budget: the polls of the \
                 corpus's most expensive baseline run, since this program's baseline run is not \
                 comparable and gives no count of its own ([budget] work_factor)"
            ),
        }
    }
}

/// How a (pattern, program) is asked (module docs): a single pattern by a pattern search of the
/// definition's own reachable states (a corpus without `[stop]`), or by the program's stopped run
/// matching every state of the truncated system it reaches (a corpus with `[stop]`); a chain by
/// the program's run, stopped where the corpus has `[stop]`, matching the chain along its paths.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Route {
    Search,
    StoppedRun,
    ChainRun,
}

impl Route {
    /// The name a query row and a key give the route.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Search => "search",
            Self::StoppedRun => "stopped-run",
            Self::ChainRun => "chain-run",
        }
    }
}

/// A decoded `PATTERNS.toml`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatternList {
    pub patterns: Vec<PatternEntry>,
}

/// One `[[pattern]]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatternEntry {
    pub id: String,
    /// The pattern's K text (key `pattern`), or its chain of steps (key `steps`).
    pub form: PatternForm,
    /// The corpus programs the author claims hit the pattern (per-input claims), each asked and
    /// checked; `None` when the pattern states none. Whether or not it has claims, every pattern
    /// is an obligation of the corpus ([`crate::query`]).
    pub programs: Option<Vec<String>>,
    /// The answer the author claims the corpus gives the pattern's obligation (key `expect`),
    /// when the list states one: [`PatternExpect::No`], no program of the corpus reaches a state
    /// that matches the pattern. `query` checks it against the obligation
    /// ([`crate::query::pattern_expectation`]); it changes no answer and enters no digest, key or
    /// lock. A pattern with `expect` has no `programs`: the two claims contradict each other.
    pub expect: Option<PatternExpect>,
    /// Free text for the reader; it enters no digest.
    pub note: Option<String>,
    /// The K modules the pattern's text names beside the specification's main module (key
    /// `imports`), in name order, none twice (module docs, "Vocabulary"). They decide how the
    /// text is read and so enter a digest only through the target the text lowers to.
    pub imports: Vec<String>,
    /// Where the pattern is written ([`PatternSource`]), which the query document reports; `None`
    /// for a list decoded from text that names no file ([`PatternList::decode`]). It enters no
    /// digest, key or lock: moving a pattern between lists keeps its answers and its obligation.
    pub source: Option<PatternSource>,
}

impl PatternEntry {
    /// The K text of a single pattern; `None` for a chain.
    #[must_use]
    pub fn single(&self) -> Option<&str> {
        match &self.form {
            PatternForm::Single(text) => Some(text),
            PatternForm::Chain(_) => None,
        }
    }
}

/// What a `[[pattern]]` asks of a run ([`PatternEntry::form`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PatternForm {
    /// Key `pattern`, K text: a configuration fragment as a rule's left-hand side is written,
    /// cells completed by k-rust as for rules, optionally followed by `requires` and a condition.
    /// Some state of the run matches it.
    Single(String),
    /// Key `steps`, a chain of at least two steps ([`chain`]): the run passes states matching
    /// each step in order, under one assignment of the variables the steps share. A `steps` of
    /// one step without `unless` asks what its `pattern` asks, and is decoded as that pattern.
    Chain(Vec<StepText>),
}

/// The answer a pattern states it expects of the corpus ([`PatternEntry::expect`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PatternExpect {
    /// `expect = "no"`: every program of the corpus gives a final `no`, so no program's run
    /// reaches a state that matches the pattern.
    No,
}

impl PatternExpect {
    /// The value as the list and the query document write it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::No => "no",
        }
    }

    /// The value the list writes as `text`, if it is one.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "no" => Some(Self::No),
            _ => None,
        }
    }
}

pub(crate) fn pattern_key(id: &str) -> String {
    format!("pattern {id:?}")
}

fn join(prefix: &str, key: &str) -> String {
    if prefix.is_empty() {
        key.to_owned()
    } else {
        format!("{prefix}.{key}")
    }
}

fn known_keys(table: &Table, prefix: &str, known: &[&str]) -> Result<(), ManifestError> {
    match table.keys().find(|key| !known.contains(&key.as_str())) {
        Some(key) => Err(ManifestError::new(
            join(prefix, key),
            crate::manifest::refused_key("PATTERNS.toml", &join(prefix, key), known),
        )),
        None => Ok(()),
    }
}

/// The string `value`, whose key is `key`: a value of another type is an error naming the key.
fn string(value: &TomlValue, key: &str) -> Result<String, ManifestError> {
    value
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| ManifestError::new(key, "expected a string"))
}

/// `text`, whose key is `key`, when it is not empty (layout alone is empty).
fn non_blank(text: String, key: &str) -> Result<String, ManifestError> {
    if text.trim().is_empty() {
        Err(ManifestError::new(key, "must not be empty"))
    } else {
        Ok(text)
    }
}

impl PatternList {
    /// Read and decode the pattern list at `path`, each pattern's source the file as `path`
    /// names it.
    pub fn read(path: &Path) -> Result<Self, ManifestError> {
        Self::read_as(path, &path.display().to_string())
    }

    /// Read and decode the pattern list at `path`, each pattern's source the file `shown`.
    pub fn read_as(path: &Path, shown: &str) -> Result<Self, ManifestError> {
        let text = fs::read_to_string(path)
            .map_err(|e| ManifestError::new("", format!("cannot read the pattern list: {e}")))?;
        let mut list = Self::decode(&text)?;
        for entry in &mut list.patterns {
            entry.source = Some(PatternSource::File(shown.to_owned()));
        }
        Ok(list)
    }

    /// Decode a pattern list, with no source ([`PatternEntry::source`]). Unknown keys, values of
    /// the wrong type, duplicate or empty ids, an empty pattern, and an empty, duplicated or
    /// empty-named `programs` entry are errors naming the key.
    pub fn decode(text: &str) -> Result<Self, ManifestError> {
        let top: Table = toml::from_str(text)
            .map_err(|e| ManifestError::new("", format!("invalid TOML: {e}")))?;
        known_keys(&top, "", &["pattern"])?;
        let patterns = match top.get("pattern") {
            None => Vec::new(),
            Some(TomlValue::Array(entries)) => entries
                .iter()
                .enumerate()
                .map(|(index, entry)| pattern_entry(index, entry))
                .collect::<Result<Vec<_>, _>>()?,
            Some(_) => {
                return Err(ManifestError::new("pattern", "expected [[pattern]] tables"));
            }
        };
        let mut ids = BTreeSet::new();
        for entry in &patterns {
            if !ids.insert(entry.id.as_str()) {
                return Err(ManifestError::new(
                    pattern_key(&entry.id),
                    "duplicate pattern id",
                ));
            }
        }
        Ok(Self { patterns })
    }

    /// Check every claimed program against the manifest: a claim naming a program the corpus
    /// does not have, or one whose entry states that it must be rejected before it runs
    /// (`expect = { rejected = ... }`, PJ-32: it runs nothing, so no pattern can be asked of it),
    /// is an error naming the key.
    pub fn check_programs(&self, manifest: &FlowManifest) -> Result<(), ManifestError> {
        for entry in &self.patterns {
            for (index, id) in entry.programs.iter().flatten().enumerate() {
                let key = || format!("{}.programs[{index}]", pattern_key(&entry.id));
                match manifest.programs.iter().find(|program| &program.id == id) {
                    None => {
                        return Err(ManifestError::new(
                            key(),
                            format!("no program of the manifest has the id {id:?}"),
                        ));
                    }
                    Some(program) if program.rejected.is_some() => {
                        return Err(ManifestError::new(
                            key(),
                            format!(
                                "the program {id:?} states that it is rejected before it runs \
                                 (`expect = {{ rejected = ... }}`), so it runs nothing and no \
                                 pattern can be asked of it"
                            ),
                        ));
                    }
                    Some(program) if program.scope.is_compare_only() => {
                        return Err(ManifestError::new(
                            key(),
                            format!(
                                "the program {id:?} has `scope = \"compare\"`, so `query` does \
                                 not run it and no pattern can claim it"
                            ),
                        ));
                    }
                    Some(_) => {}
                }
            }
        }
        Ok(())
    }
}

/// A `[[pattern]]` as written, its fields apart and not yet checked: what a list's table holds
/// once its keys and the types of their values are read, and what a front end that compiles
/// patterns written in another language gives (`krs kink`, a KRS patterns package's
/// `k::patterns!` clauses). [`WrittenPattern::checked`] makes every check a pattern passes
/// whatever wrote it, so a list's table and a front end's pattern pass the same checks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WrittenPattern {
    /// `id`.
    pub id: String,
    /// `pattern` or `steps`.
    pub form: WrittenForm,
    /// `programs`, when written.
    pub programs: Option<Vec<String>>,
    /// `expect`, when written, as written.
    pub expect: Option<String>,
    /// `note`, when written.
    pub note: Option<String>,
    /// `imports`, as written; empty when not written.
    pub imports: Vec<String>,
}

/// What a [`WrittenPattern`] asks, as written: one pattern's text (key `pattern`) or a chain's
/// steps (key `steps`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WrittenForm {
    Pattern(String),
    Steps(Vec<StepText>),
}

impl WrittenPattern {
    /// The pattern, checked as every pattern is: a non-empty `id`; a non-empty `pattern`, or
    /// `steps` decoded by the chain's rules ([`chain`], "Decoding": at least one step, each text
    /// non-empty, no `unless` on the first step, and one step without `unless` is that step's
    /// pattern); a non-empty `programs` of non-empty ids, none twice; an `expect` of `"no"`;
    /// no `expect` beside `programs`; and `imports` of non-empty module names, none twice. An error names the key, as a list's decoding does, the id
    /// by `position.id` (the id names every other key). The entry has no source
    /// ([`PatternEntry::source`]).
    pub fn checked(self, position: &str) -> Result<PatternEntry, ManifestError> {
        let id = non_blank(self.id, &join(position, "id"))?;
        let key = pattern_key(&id);
        let form = match self.form {
            WrittenForm::Pattern(text) => {
                PatternForm::Single(non_blank(text, &join(&key, "pattern"))?)
            }
            WrittenForm::Steps(steps) => chain::checked_steps(steps, &join(&key, "steps"))?,
        };
        let programs = match self.programs {
            None => None,
            Some(ids) if ids.is_empty() => {
                return Err(ManifestError::new(
                    join(&key, "programs"),
                    "must not be empty; leave it out to ask every program",
                ));
            }
            Some(ids) => {
                let mut seen = BTreeSet::new();
                let ids = ids
                    .into_iter()
                    .enumerate()
                    .map(|(i, id)| {
                        let item = format!("{}[{i}]", join(&key, "programs"));
                        let id = non_blank(id, &item)?;
                        if seen.insert(id.clone()) {
                            Ok(id)
                        } else {
                            Err(ManifestError::new(item, "duplicate program id"))
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Some(ids)
            }
        };
        let expect = self
            .expect
            .map(|text| {
                PatternExpect::parse(&text).ok_or_else(|| {
                    ManifestError::new(
                        join(&key, "expect"),
                        "expected \"no\": the answer the corpus gives the pattern",
                    )
                })
            })
            .transpose()?;
        if expect.is_some() && programs.is_some() {
            return Err(ManifestError::new(
                join(&key, "expect"),
                "a pattern with `programs` claims those programs hit it, which contradicts `expect = \
                 \"no\"`: keep one of the two",
            ));
        }
        let mut imports = Vec::new();
        for (i, import) in self.imports.into_iter().enumerate() {
            let item = format!("{}[{i}]", join(&key, "imports"));
            let import = non_blank(import, &item)?;
            if imports.contains(&import) {
                return Err(ManifestError::new(item, "duplicate module name"));
            }
            imports.push(import);
        }
        imports.sort();
        Ok(PatternEntry {
            id,
            form,
            programs,
            expect,
            note: self.note,
            imports,
            source: None,
        })
    }
}

/// The `[[pattern]]` table at `index` of a list: its keys and the types of their values read
/// ([`WrittenPattern`]), then checked as every pattern is ([`WrittenPattern::checked`]).
fn pattern_entry(index: usize, value: &TomlValue) -> Result<PatternEntry, ManifestError> {
    let position = format!("pattern[{index}]");
    let table = value
        .as_table()
        .ok_or_else(|| ManifestError::new(&position, "expected a table"))?;
    let id = string(
        table
            .get("id")
            .ok_or_else(|| ManifestError::new(join(&position, "id"), "missing required key"))?,
        &join(&position, "id"),
    )?;
    // The other keys are named by the id; an empty one, which `checked` refuses, by the position.
    let key = if id.trim().is_empty() {
        position.clone()
    } else {
        pattern_key(&id)
    };
    known_keys(
        table,
        &key,
        &[
            "id", "pattern", "steps", "programs", "expect", "note", "imports",
        ],
    )?;
    let form = match (table.get("pattern"), table.get("steps")) {
        (Some(_), Some(_)) => {
            return Err(ManifestError::new(
                join(&key, "steps"),
                "a pattern is either one `pattern` or a chain of `steps`: keep one of the two",
            ));
        }
        (Some(pattern), None) => WrittenForm::Pattern(string(pattern, &join(&key, "pattern"))?),
        (None, Some(steps)) => {
            WrittenForm::Steps(chain::written_steps(steps, &join(&key, "steps"))?)
        }
        (None, None) => {
            return Err(ManifestError::new(
                join(&key, "pattern"),
                "missing required key (a pattern has `pattern`, or `steps` for a chain)",
            ));
        }
    };
    let note = table
        .get("note")
        .map(|value| string(value, &join(&key, "note")))
        .transpose()?;
    let programs = match table.get("programs") {
        None => None,
        Some(TomlValue::Array(ids)) => Some(
            ids.iter()
                .enumerate()
                .map(|(i, id)| string(id, &format!("{}[{i}]", join(&key, "programs"))))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Some(_) => {
            return Err(ManifestError::new(
                join(&key, "programs"),
                "expected an array of program ids",
            ));
        }
    };
    let expect = table
        .get("expect")
        .map(|value| {
            value.as_str().map(str::to_owned).ok_or_else(|| {
                ManifestError::new(
                    join(&key, "expect"),
                    "expected \"no\": the answer the corpus gives the pattern",
                )
            })
        })
        .transpose()?;
    let imports = match table.get("imports") {
        None => Vec::new(),
        Some(TomlValue::Array(modules)) => modules
            .iter()
            .enumerate()
            .map(|(i, module)| string(module, &format!("{}[{i}]", join(&key, "imports"))))
            .collect::<Result<Vec<_>, _>>()?,
        Some(_) => {
            return Err(ManifestError::new(
                join(&key, "imports"),
                "expected an array of K module names",
            ));
        }
    };
    WrittenPattern {
        id,
        form,
        programs,
        expect,
        note,
        imports,
    }
    .checked(&position)
}

/// A pattern lowered to its KORE target.
#[derive(Clone, Debug)]
pub struct LoweredPattern {
    /// The compiled target (`\and(body, ...)`).
    pub target: Pattern,
    /// The KORE names of the variables k-rust's compiler lists as generated
    /// (`generated_anonymous_variables`: anonymous variables, the frame `...`, an omitted sibling
    /// cell that stands for one cell, the sort tests of casts), as the digest takes them.
    pub generated: BTreeSet<String>,
    /// The KORE names of every variable the compiler minted: `generated`, and the variables it
    /// minted for the cells a cell fragment stands for when it stands for several (k-rust
    /// `CellFragmentSplits::parts`), which its list leaves out. Their bindings name nothing the
    /// author wrote: a witness leaves them out, and a chain never shares them ([`generated`]).
    /// Derived with the target, so not digested.
    pub minted: BTreeSet<String>,
    /// The KORE names of the variables the text writes that stand for several cells, which the
    /// compiler replaced by one minted variable per cell (k-rust `CellFragmentSplits::written`),
    /// so the target does not name them; not digested.
    pub split: BTreeSet<String>,
    /// [`PATTERN_DOMAIN`] digest of the canonical KORE JSON of the target and the generated
    /// variables.
    pub digest: Sha256Digest,
    /// The KORE names of the variables the pattern's `requires` names that its configuration
    /// body does not ([`requires_only_variables`]); derived from `target`, so not digested.
    pub requires_only: BTreeSet<String>,
}

impl LoweredPattern {
    /// The target's KORE text.
    pub fn kore(&self) -> String {
        self.target.to_string()
    }

    /// The note an undecided match's cause carries when the `requires` names a variable the
    /// body does not bind, or an empty string. Such a variable is existential: the condition
    /// holds where some value of it makes it hold, so the matcher decides it only where the
    /// application holding the variable evaluates to a value, which it does not over an unknown
    /// argument (`f(W) in L`). The same term written in a cell pattern
    /// (`L1:List ListItem(f(W)) L2:List`) binds the variable by matching instead. The note is
    /// added to every cause such a condition can leave: an undecided match, and a solver query
    /// it needs that failed or is unavailable (the portable profile).
    pub fn requires_only_note(&self) -> String {
        requires_only_note(&self.requires_only)
    }
}

/// [`LoweredPattern::requires_only_note`] of the requires-only variables `requires_only`.
fn requires_only_note(requires_only: &BTreeSet<String>) -> String {
    if requires_only.is_empty() {
        return String::new();
    }
    let names = requires_only
        .iter()
        .map(|name| name.strip_prefix("Var").unwrap_or(name))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "; the pattern's requires names {names}, which its cell patterns do not bind \
         (requires-only variable): such a condition is decided only when the application \
         holding the variable evaluates, so write the term that holds {names} in a cell \
         pattern instead (for an element of a list, `L1:List ListItem(E) L2:List` with E \
         holding {names}), where matching binds it"
    )
}

/// The variables the `requires` of the lowered target `\and(body, P...)` names (free in some
/// `P`) that `body` does not, by KORE name, leaving out those the compiler minted (`minted`).
fn requires_only_variables(target: &Pattern, minted: &BTreeSet<String>) -> BTreeSet<String> {
    let Pattern::And { arguments, .. } = target else {
        return BTreeSet::new();
    };
    let Some((body, predicates)) = arguments.split_first() else {
        return BTreeSet::new();
    };
    let bound = body
        .free_variables()
        .into_iter()
        .map(|variable| variable.name)
        .collect::<BTreeSet<_>>();
    predicates
        .iter()
        .flat_map(Pattern::free_variables)
        .map(|variable| variable.name)
        .filter(|name| !bound.contains(name) && !minted.contains(name))
        .collect()
}

/// The lowering context of one admitted specification: its rule grammar and the execution
/// definition of its compile (module docs), and the vocabularies its patterns are read in
/// ([`Vocabulary`]).
pub struct Lowering {
    grammar: ProgramGrammar,
    /// The execution definition of the specification's compile, as compiled.
    compiled: Definition,
    execution: ResolvedDefinition,
    module: String,
    /// The vocabulary of each set of imports a pattern has named, built when first named.
    vocabularies: Mutex<BTreeMap<Vec<String>, Arc<Vocabulary>>>,
}

/// The module a pattern that names imports is read in, in the parsing and the execution
/// definition (module docs, "Vocabulary"): [`Vocabulary::module`] holds no sentence and imports
/// the specification's main module, the modules the main module imports, and the pattern's own.
struct Vocabulary {
    parsing: ResolvedDefinition,
    execution: ResolvedDefinition,
    module: String,
}

/// `definition` with the module `name` added, which holds no sentence and imports `imports`
/// publicly. Every other module is as it was, so the sentences and the symbols of `definition`
/// are its own: the added module only names what a pattern read in it can see.
fn with_pattern_module(definition: &Definition, name: &str, imports: &[String]) -> Definition {
    let mut extended = definition.clone();
    extended.modules.push(FlatModule {
        name: name.to_owned(),
        imports: imports
            .iter()
            .map(|import| FlatImport {
                name: import.clone(),
                public: true,
            })
            .collect(),
        local_sentences: Vec::new(),
        attributes: Attributes::default(),
    });
    extended
}

impl Lowering {
    /// The lowering context of `spec`, whose main module is `main_module` (its K name).
    pub fn new(spec: &AdmittedSpec, main_module: &str) -> Result<Self, String> {
        let grammar = ProgramGrammar::new(spec.loaded.baseline.definition())
            .map_err(|e| format!("cannot resolve the specification's grammar: {e}"))?;
        let compiled = spec.compiled.artifacts().execution_definition.clone();
        let execution = ResolvedDefinition::resolve(&compiled)
            .map_err(|e| format!("cannot resolve the compiled execution definition: {e}"))?;
        Ok(Self {
            grammar,
            compiled,
            execution,
            module: main_module.to_owned(),
            vocabularies: Mutex::new(BTreeMap::new()),
        })
    }

    /// The vocabulary of a pattern that names `imports` (module docs, "Vocabulary"), built once
    /// for each set of imports. An import that names no module of the definition is refused.
    fn vocabulary(&self, imports: &[String]) -> Result<Arc<Vocabulary>, String> {
        let mut vocabularies = self
            .vocabularies
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(vocabulary) = vocabularies.get(imports) {
            return Ok(Arc::clone(vocabulary));
        }
        let parsing = self.grammar.definition();
        for import in imports {
            let held = |definition: &Definition| {
                definition
                    .modules
                    .iter()
                    .any(|module| module.name == *import)
            };
            if !held(parsing) || !held(&self.compiled) {
                return Err(format!(
                    "the pattern imports {import}, which is no module of the specification's \
                     definition or of the K files it requires"
                ));
            }
        }
        // No K module's name holds `$`, so the name is no module's of either definition.
        let module = format!("{}$PATTERN${}", self.module, imports.join("$"));
        let extended = |definition: &Definition, which: &str| {
            // What the main module's own sentences see, and the pattern's imports beside it.
            let main = definition
                .modules
                .iter()
                .find(|candidate| candidate.name == self.module)
                .ok_or_else(|| {
                    format!(
                        "the {which} definition has no module {}: cannot build the pattern's                          vocabulary",
                        self.module
                    )
                })?;
            let mut visible = vec![self.module.clone()];
            for import in main
                .imports
                .iter()
                .map(|import| &import.name)
                .chain(imports)
            {
                if !visible.contains(import) {
                    visible.push(import.clone());
                }
            }
            ResolvedDefinition::resolve(&with_pattern_module(definition, &module, &visible))
                .map_err(|e| {
                    format!(
                        "cannot resolve the {which} definition with the pattern's imports {}: {e}",
                        imports.join(", ")
                    )
                })
        };
        let vocabulary = Arc::new(Vocabulary {
            parsing: extended(parsing, "parsed")?,
            execution: extended(&self.compiled, "compiled")?,
            module,
        });
        vocabularies.insert(imports.to_vec(), Arc::clone(&vocabulary));
        Ok(vocabulary)
    }

    /// Those of `imports` the main module does not import, directly or through a module it
    /// imports, publicly or privately, in the compiled execution definition: the modules whose
    /// declarations the specification's compile had no reason to keep.
    fn outside_the_compile<'i>(&self, imports: &'i [String]) -> Vec<&'i str> {
        let main = self
            .execution
            .module_id(&self.module)
            .unwrap_or_else(|| self.execution.main_module_id());
        let held = self
            .execution
            .transitive_imports(main)
            .into_iter()
            .map(|module| self.execution.module(module).name.as_str())
            .collect::<BTreeSet<_>>();
        imports
            .iter()
            .map(String::as_str)
            .filter(|import| !held.contains(import))
            .collect()
    }

    /// The cells of the configuration by K name, in configuration pre-order (a cell before the
    /// cells it holds, those in argument order), the top cell and `generatedCounter` left out, then
    /// any cell no cell of the tree holds, in sentence order: the cells a refusal of a pattern
    /// names as declared ([`unknown_cells`]). A cell holds the cell whose argument sort (its cell
    /// sort, or a `*` cell's collection sort) is one of its own argument sorts.
    pub(crate) fn configuration_cells(&self) -> Vec<String> {
        let module = self
            .execution
            .module_id(&self.module)
            .unwrap_or_else(|| self.execution.main_module_id());
        let cells = declared_cells(&self.execution, module);
        let mut order = Vec::new();
        let mut pending = cells
            .iter()
            .filter(|cell| cell.name == GENERATED_TOP)
            .collect::<Vec<_>>();
        while let Some(cell) = pending.pop() {
            if order.contains(&cell.name) {
                continue;
            }
            order.push(cell.name.clone());
            let held = cell
                .child_kore_sorts
                .iter()
                .filter_map(|sort| cells.iter().find(|child| child.position_kore_sort == *sort))
                .collect::<Vec<_>>();
            pending.extend(held.into_iter().rev());
        }
        for cell in &cells {
            if !order.contains(&cell.name) {
                order.push(cell.name.clone());
            }
        }
        order.retain(|name| name != GENERATED_TOP && name != GENERATED_COUNTER);
        order
    }

    /// Lower `text` (module docs) in the specification's main module, checking the target
    /// against `definition`, the baseline definition every search runs on:
    /// [`Lowering::lower_importing`] of a pattern that names no import.
    pub fn lower(
        &self,
        text: &str,
        definition: &BackendDefinition,
    ) -> Result<LoweredPattern, String> {
        self.lower_importing(text, &[], definition)
    }

    /// Lower `text` (module docs) in the vocabulary of a pattern that names `imports`
    /// ([`PatternEntry::imports`]), checking the target against `definition`, the baseline
    /// definition every search runs on. The error is k-rust's message; a position in it is a
    /// line and column of the pattern's own text, its surrounding whitespace removed, under the
    /// source name [`PATTERN_SOURCE`], never a line of the file the pattern list came from
    /// (GUIDE-USABILITY 4). A text that k-rust compiles but that writes a variable spelled as a
    /// token where it stands is refused with each such variable's two readings (module docs,
    /// "Tokens and variables").
    pub fn lower_importing(
        &self,
        text: &str,
        imports: &[String],
        definition: &BackendDefinition,
    ) -> Result<LoweredPattern, String> {
        let contents = text.trim();
        let vocabulary = if imports.is_empty() {
            None
        } else {
            Some(self.vocabulary(imports)?)
        };
        let (parsing, execution, module) = match &vocabulary {
            None => (
                self.grammar.resolved(),
                &self.execution,
                self.module.as_str(),
            ),
            Some(vocabulary) => (
                &vocabulary.parsing,
                &vocabulary.execution,
                vocabulary.module.as_str(),
            ),
        };
        let (compiled, splits) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            compile_search_pattern_with_splits(
                parsing,
                execution,
                module,
                contents,
                pattern_attributes(contents),
            )
        }))
        .map_err(|_| "k-rust panicked while compiling the pattern".to_owned())?
        .map_err(|e| {
            let mut message = format!(
                "{e} (a position `{PATTERN_SOURCE}:LINE:COLUMN` is a line and column of the \
                 pattern's text, its surrounding whitespace removed, not of the pattern list's \
                 file)"
            );
            if matches!(e, CompileSearchPatternError::Rule(_))
                && let Some(unknown) = unknown_cells(contents, &self.configuration_cells())
            {
                message.push_str("; ");
                message.push_str(&unknown);
            }
            message
        })?;
        if !compiled.token_shadowing_variables.is_empty() {
            return Err(token_shadowing_refusal(&compiled.token_shadowing_variables));
        }
        // A flow's pattern carries no list of readings, so one that is its text's only under a
        // macro rule's reading is refused rather than matched under it unrecorded.
        if let Some(reading) = compiled.readings.first() {
            return Err(format!(
                "the pattern is its macro expansion only under the reading {}={} a macro rule's \
                 parse took, and a flow's pattern records no reading: it is refused rather than \
                 matched under that reading unrecorded",
                reading.parameter, reading.reading
            ));
        }
        admit_target(definition, &compiled.pattern).map_err(|refusal| {
            let outside = self.outside_the_compile(imports);
            if outside.is_empty() {
                refusal
            } else {
                format!(
                    "{refusal}; the pattern imports {}, which the specification's main module \
                     {} does not import, directly or through a module it imports: the compiled \
                     definition the pattern is asked of holds the symbols of those modules only, \
                     so a pattern can name no operation another module declares",
                    outside.join(", "),
                    self.module
                )
            }
        })?;
        let generated = compiled
            .generated_anonymous_variables
            .iter()
            .map(|identity| identity.name.clone())
            .collect::<BTreeSet<_>>();
        let digest = pattern_digest(&compiled.pattern, &generated)?;
        let minted = generated
            .iter()
            .cloned()
            .chain(splits.parts.into_iter().map(|identity| identity.name))
            .collect::<BTreeSet<_>>();
        let split = splits
            .written
            .into_iter()
            .map(|identity| identity.name)
            .collect();
        let requires_only = requires_only_variables(&compiled.pattern, &minted);
        Ok(LoweredPattern {
            target: compiled.pattern,
            generated,
            minted,
            split,
            digest,
            requires_only,
        })
    }
}

/// The refusal of a pattern whose text writes a variable spelled as a token of a sort where it
/// stands (module docs, "Tokens and variables"): each such variable, in the order k-rust lists
/// them (first occurrence, once per place), with both readings of its name, the token as a
/// `#token` literal and the variable as a written sort cast.
fn token_shadowing_refusal(variables: &[TokenShadowingVariable]) -> String {
    let each = variables
        .iter()
        .map(|variable| {
            let TokenShadowingVariable {
                name,
                place,
                token_sorts,
                ..
            } = variable;
            let sorts = token_sorts
                .iter()
                .map(|sort| format!("`{sort}`"))
                .collect::<Vec<_>>()
                .join(" and of ");
            // One `#token` literal per sort, from the structured fields rather than from k-rust's
            // joined `spellings` text: `name` is a K variable's name and each sort a K sort's,
            // neither of which can hold `"` or `\`, so the literal needs no escape.
            let spellings = token_sorts
                .iter()
                .map(|sort| format!("#token(\"{name}\", \"{sort}\")"))
                .collect::<Vec<_>>()
                .join("` or `");
            let token = if token_sorts.len() > 1 {
                "a token"
            } else {
                "the token"
            };
            format!(
                "`{name}` stands at `{place}`, and `{name}` is also a token of {sorts}: K reads \
                 it as a variable, which matches every `{place}`. Write `{spellings}` for \
                 {token}, or `{name}:{place}` for a variable"
            )
        })
        .collect::<Vec<_>>()
        .join("; ");
    format!("the pattern writes a variable spelled as a token: {each}")
}

/// Check a pattern's compiled `target` as the search admits it ([`Searcher::search`]): as a
/// match target, whose variables are existential, so a set variable matching binds (`@_`
/// compiles to one) is admitted and others are refused, by k-rust's one admission
/// (`Admitted::as_match_target`) on `definition`, the baseline definition every search runs on.
/// The lowering and the search then refuse the same patterns, and so do the patterns an
/// explanation derives ([`explain`]).
fn admit_target(definition: &BackendDefinition, target: &Pattern) -> Result<(), String> {
    definition
        .verify_standalone_pattern(target, &[])
        .map_err(|e| format!("the compiled pattern is not a pattern of the baseline: {e}"))?
        .as_match_target()
        .internalize_pattern()
        .map_err(|e| format!("the compiled pattern does not internalize: {e:?}"))?;
    Ok(())
}

/// The [`PATTERN_DOMAIN`] digest of a target and the variables generated for it
/// ([`LoweredPattern::digest`]).
fn pattern_digest(target: &Pattern, generated: &BTreeSet<String>) -> Result<Sha256Digest, String> {
    let target_json = kore_json::to_value(target)
        .map_err(|e| format!("cannot encode the compiled pattern: {e}"))?;
    Ok(payload_digest(
        PATTERN_DOMAIN,
        canonical_json(&json!({"target": target_json, "generated": generated})).as_bytes(),
    ))
}

/// The K name of the top cell a configuration's expansion declares (k-rust `declared_cells`).
const GENERATED_TOP: &str = "generatedTop";
/// The K name of the counter cell compilation adds beside the declared ones.
const GENERATED_COUNTER: &str = "generatedCounter";

/// What a pattern that does not parse says of its cell tags (FB-53): each name written as a
/// tag `<name>` or `</name>` in `text` that is no cell of `cells` (the configuration's, by K
/// name), in the order first written, and the cells the configuration declares; `None` when every
/// tag names one. k-rust's rule grammar scans each cell's tags as one terminal, so an unknown tag
/// is refused as an unexpected character sequence, which names no cell; this names it. It reads
/// the text alone, after the parse refused it, and changes nothing about what parses.
fn unknown_cells(text: &str, cells: &[String]) -> Option<String> {
    let bytes = text.as_bytes();
    let mut unknown: Vec<&str> = Vec::new();
    for (at, _) in text.match_indices('<') {
        let start = at + 1 + usize::from(bytes.get(at + 1) == Some(&b'/'));
        let length = bytes[start..]
            .iter()
            .take_while(|byte| byte.is_ascii_alphanumeric() || **byte == b'_' || **byte == b'-')
            .count();
        let name = &text[start..start + length];
        if length > 0
            && bytes.get(start + length) == Some(&b'>')
            && !cells.iter().any(|cell| cell == name)
            && !unknown.contains(&name)
        {
            unknown.push(name);
        }
    }
    if unknown.is_empty() {
        return None;
    }
    let tags = |names: &mut dyn Iterator<Item = &str>| {
        names
            .map(|name| format!("<{name}>"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    Some(format!(
        "the pattern names {}, which {} of the configuration; the configuration declares: {}",
        tags(&mut unknown.iter().copied()),
        if unknown.len() == 1 {
            "is no cell"
        } else {
            "are no cells"
        },
        tags(&mut cells.iter().map(String::as_str)),
    ))
}

/// The source name of a pattern's text in k-rust's messages: a pattern list can come from any
/// file, and the text's positions are its own, not that file's.
pub const PATTERN_SOURCE: &str = "pattern";

/// The source attributes of a pattern's text, as `krun` gives a command-line pattern.
fn pattern_attributes(contents: &str) -> Attributes {
    let (mut end_line, mut end_column) = (1_u32, 1_u32);
    let mut index = 0;
    while index < contents.len() {
        if let Some(terminator) = k_rust::lines::terminator_at(contents, index) {
            end_line += 1;
            end_column = 1;
            index += terminator.len();
        } else {
            let character = contents[index..]
                .chars()
                .next()
                .expect("index is within contents");
            end_column += 1;
            index += character.len_utf8();
        }
    }
    let mut attributes = Attributes::default();
    attributes.set(AttributeKey::Source, json!(PATTERN_SOURCE));
    attributes.set(AttributeKey::SourceId, json!(0));
    attributes.set(AttributeKey::Location, json!([1, 1, end_line, end_column]));
    attributes.set(AttributeKey::ContentStartOffset, json!(0));
    attributes.set(AttributeKey::ContentStartLine, json!(1));
    attributes.set(AttributeKey::ContentStartColumn, json!(1));
    attributes
}

/// What one search found, before the answer rules ([`judge`]).
#[derive(Clone, Debug, PartialEq)]
pub enum SearchOutcome {
    /// A decided match: the witness's facts (`{depth, state, bindings, rules, readings?}`, the
    /// state and the bindings as whole KORE text, [`witness`], [`resting_on`]), which a document
    /// prints through
    /// [`rendered_witness`].
    Hit(Value),
    /// The exploration completed and no state matched: with the undecided solver answers the
    /// search received (its operation record's `unknown_answers`, module docs), always zero
    /// without Z3.
    Complete { smt_unknowns: usize },
    /// The search found no decided answer: the cause.
    Incomplete(String),
    /// The clock (`budget.time_ms`) stopped the search before it found a decided answer: the
    /// watchdog cancelled the search or the stopped run, or the exploration has a cancelled
    /// entry. The cause is the reader's text; this variant is the fact a lock reads: on a faster
    /// host the search could have hit or completed ([`crate::query`]).
    ClockStopped(String),
    /// A chain run's work budget ([`ChainWork`], `[budget] work_factor`) cut the run before it
    /// found a decided answer: the cause. Unlike [`Self::ClockStopped`], where the bound stops
    /// the run is a function of the request and the definition, so the answer is decided, and a
    /// query caches it under the key that names the bound ([`crate::query`]).
    WorkCut(String),
    /// k-rust refused the search: its message.
    Failed(String),
}

/// What the answer rules read besides the search ([`judge`]).
#[derive(Clone, Debug)]
pub struct Facts<'a> {
    /// The definition exclusions of the backend the search ran on.
    pub exclusions: &'a DefinitionExclusions,
    /// The exclusion of the program's initial state, if any.
    pub state: Option<Exclusion>,
    /// The program's baseline result class and cause (the result cache).
    pub baseline_class: Option<&'a str>,
    pub baseline_cause: Option<&'a str>,
    /// The build's solver profile.
    pub profile: SolverProfile,
    /// Why the definition has no data under `[spec] assume_joined` (kink-native
    /// `DataFacts::has_data` is false: its full critical-pair check has a finding no name assumes,
    /// fz26 KINK-BASELINE-FINDINGS, or did not read the whole definition), `None` when it has:
    /// while it has none, no `no` is given ([`no_data`]).
    pub no_data: Option<String>,
    /// How the outcome was found, which names what a `no`'s cause counted.
    pub route: Route,
}

/// [`Facts::no_data`] of `data`: the gate `run` and `coverage` read for an end
/// (kink-native `data_ends`), so a `no` rests on the same facts a kill does (final review K3).
pub fn no_data(data: &kink_native::data::DataFacts) -> Option<String> {
    if data.has_data() {
        return None;
    }
    let unnamed = data.heads().findings().len();
    Some(if unnamed > 0 {
        format!(
            "the definition's full critical-pair check has {unnamed} finding(s) no [spec] \
             assume_joined name assumes (baseline-findings; the document's data lists them)"
        )
    } else {
        format!(
            "the definition's full critical-pair check did not read the whole definition ({}), \
             so a pair it did not read may not join",
            data.incomplete()
                .unwrap_or_else(|| "k-rust does not show it complete".to_owned())
        )
    })
}

/// An answer: `hit`, `no`, `unknown`, `invalid-pattern` or `error`, with its cause (null for a
/// `hit`, and for a `no` without Z3; under Z3 a `no`'s cause names the count of undecided solver
/// answers that licensed it) and its witness (a hit's).
#[derive(Clone, Debug, PartialEq)]
pub struct Answer {
    pub answer: &'static str,
    pub cause: Option<String>,
    pub witness: Option<Value>,
}

impl Answer {
    pub fn unknown(cause: impl Into<String>) -> Self {
        Self {
            answer: "unknown",
            cause: Some(cause.into()),
            witness: None,
        }
    }

    pub fn error(cause: impl Into<String>) -> Self {
        Self {
            answer: "error",
            cause: Some(cause.into()),
            witness: None,
        }
    }
}

/// Why an exclusion makes an answer unknown, in the reader's words.
fn exclusion_cause(exclusion: Exclusion, what: &str) -> String {
    let why = match exclusion {
        Exclusion::LoadStackStop => {
            "the definition's load counted a stop for lack of native stack (load-stack-stop), so \
             the rewrite theory every search runs on is not a function of the definition"
        }
        Exclusion::ImplementationChosenHook => {
            "the definition references a hook whose value the definition leaves open and k-rust \
             chooses (implementation-chosen-hook, decision 1's census): another model of that \
             value could reach the pattern"
        }
        Exclusion::ShortCircuitReading => {
            "a function or operator whose value depends on whether andBool, orBool, impliesBool, \
             #if, andThenBool or orElseBool skip an operand that may be undefined is applied \
             (short-circuit-reading): another reading could reach the pattern"
        }
        Exclusion::EqualsCondition => {
            "a rule or equation has a condition equating two terms (equals-condition), a gap of \
             k-rust's answers"
        }
        Exclusion::StackStop => "the run counted a stop for lack of native stack (stack-stop)",
        Exclusion::ContradictedClaim => {
            "the run contradicts a trusted claim of the definition, on a leaf or on k-rust's \
             list of the run's contradicted claims, its definition's load included \
             (contradicted-claim)"
        }
        Exclusion::AllowanceRefusal => {
            "a Bytes hook refused a result for the memory allowance (allowance-refusal)"
        }
        Exclusion::ImplementationChosenValue => {
            "the run read a value the definition leaves open and k-rust chooses \
             (implementation-chosen-value, k-rust's list of the run's open values)"
        }
        Exclusion::UnsupportedHook => {
            "the run or its definition's load left an application unevaluated as an unsupported \
             hook (unsupported-hook)"
        }
        Exclusion::PassedStop => {
            "the run went on past a step of a stop rule that had another successor (passed-stop)"
        }
        Exclusion::UndecidedText { .. } => {
            "the run's watch refused it at a sentence of the text that k-rust does not decide \
             (undecided-text)"
        }
    };
    format!("{what}: {why}")
}

/// The answer rules (module docs) applied to one search's outcome.
pub fn judge(outcome: &SearchOutcome, facts: &Facts<'_>) -> Answer {
    let exclusions = facts.exclusions;
    // Exclusions that make every answer unknown: a load that is not a function of the
    // definition, and a gap of k-rust's own answers.
    if exclusions.load_stack_stops > 0 {
        return Answer::unknown(exclusion_cause(
            Exclusion::LoadStackStop,
            "no answer is given",
        ));
    }
    if !exclusions.equals_conditions.is_empty() {
        return Answer::unknown(exclusion_cause(
            Exclusion::EqualsCondition,
            "no answer is given",
        ));
    }
    match outcome {
        SearchOutcome::Hit(witness) => Answer {
            answer: "hit",
            cause: None,
            witness: Some(witness.clone()),
        },
        SearchOutcome::Failed(message) => Answer::error(message.clone()),
        SearchOutcome::Incomplete(cause)
        | SearchOutcome::ClockStopped(cause)
        | SearchOutcome::WorkCut(cause) => Answer::unknown(cause.clone()),
        SearchOutcome::Complete { smt_unknowns } => {
            let would = "the exploration completed with no match, but a no is not given";
            // The short-circuit reading is judged on the search's own list ([`outcome`]).
            if let Some(exclusion) = exclusions.definition_exclusion() {
                return Answer::unknown(exclusion_cause(exclusion, would));
            }
            // fz26 KINK-BASELINE-FINDINGS: matching is syntactic, while a pair that does not join
            // can identify a reached state with an instance of the pattern in every model; a hit
            // stays a hit (k-rust reached that configuration).
            if let Some(why) = &facts.no_data {
                return Answer::unknown(format!(
                    "{would}: {why}, so the definition may identify a reached configuration with \
                     an instance of the pattern"
                ));
            }
            if let Some(exclusion) = facts.state {
                return Answer::unknown(exclusion_cause(
                    exclusion,
                    &format!("{would} (the program's initial state)"),
                ));
            }
            // KINK-query-no-z3 (module docs): a no rests on decided answers and failures only.
            if *smt_unknowns > 0 {
                return Answer::unknown(format!(
                    "{would}: the search received {smt_unknowns} undecided solver answer(s) (a \
                     query Z3 did not decide within budget.smt_resource_limit and its retries, \
                     or by its incompleteness), so a decision it took may rest on one"
                ));
            }
            match facts.baseline_class {
                Some("comparable") => Answer {
                    answer: "no",
                    // Under Z3 the count licensed the no; without Z3 no query is ever undecided.
                    cause: (facts.profile == SolverProfile::Z3).then(|| match facts.route {
                        Route::Search => "the exploration completed with no match, and the \
                                          search received 0 undecided solver answers, so no \
                                          solver query it made was left undecided"
                            .to_owned(),
                        Route::StoppedRun => "the stopped run explored the truncated system to \
                                              its ends with no match, and its run, its leaves' \
                                              feasibility questions and its matcher received 0 \
                                              undecided solver answers, so no solver query the \
                                              answer rests on was left undecided"
                            .to_owned(),
                        Route::ChainRun => "the chain run explored every path to its end (its \
                                            last stop event, on a corpus with [stop]) with no \
                                            completion of the chain, and its run, its leaves' \
                                            feasibility questions and its chain matcher received \
                                            0 undecided solver answers, so no solver query the \
                                            answer rests on was left undecided"
                            .to_owned(),
                    }),
                    witness: None,
                },
                class => Answer::unknown(format!(
                    "{would}: a no also needs the program's baseline run to be comparable \
                     (complete, with no stack stop and no exclusion), and it is {}{}",
                    class.unwrap_or("not known"),
                    facts
                        .baseline_cause
                        .map(|cause| format!(" ({cause})"))
                        .unwrap_or_default(),
                )),
            }
        }
    }
}

/// The searches of one command: one baseline backend, the definition it selected and that
/// definition's exclusions, read on this backend (as kink-campaign reads them for every run).
pub struct Searcher {
    kore: Arc<KoreDefinition>,
    backend: Backend,
    definition: Arc<BackendDefinition>,
    exclusions: DefinitionExclusions,
    budget: Budget,
    /// How a witness names each compiled rule: its label, else `file:line` of the authored rule
    /// behind it, else its id.
    rule_names: BTreeMap<String, String>,
    /// The definition tables of `backend`, kept beside it for every stopped run
    /// ([`Self::run_stopped`]; kink-native `DefinitionTables`).
    tables: DefinitionTables,
    /// The compiled definition's collection laws, by which two ground terms are compared
    /// ([`Self::canonical`]) and a collection is told from a function's application
    /// ([`Self::unevaluated`]).
    laws: CollectionLaws,
    /// The compiled definition's cells ([`Cells`]).
    cells: Cells,
}

/// Immutable, `Send + Sync` template extracted from a [`Searcher`] to construct per-worker
/// [`Searcher`] instances on worker threads without sharing `&Searcher` (`Backend` is `!Sync`).
#[derive(Clone)]
pub(crate) struct SearcherTemplate {
    kore: Arc<KoreDefinition>,
    budget: Budget,
    rule_names: BTreeMap<String, String>,
    laws: CollectionLaws,
    cells: Cells,
}

impl SearcherTemplate {
    /// Build a fresh worker-owned [`Searcher`] reusing this template's parsed KORE definition,
    /// rule names, collection laws, and cells, with its own [`Backend`] and [`DefinitionTables`].
    pub(crate) fn build(
        &self,
        spec: &AdmittedSpec,
        main_module: &str,
    ) -> Result<Searcher, String> {
        let mut backend = spec
            .compiled
            .backend(
                (*self.kore).clone(),
                k_rust::kast::identifier::encode(main_module),
                self.budget.backend_options(),
            )
            .map_err(|e| format!("cannot build the search backend: {e}"))?;
        let definition = backend
            .select_definition(None)
            .map_err(|e| format!("cannot select the main module: {e}"))?;
        let exclusions = DefinitionExclusions::of(
            &self.kore,
            &definition,
            &spec.compiled.compile_options().builtin_source_prefixes,
        );
        Ok(Searcher {
            kore: Arc::clone(&self.kore),
            backend,
            definition,
            exclusions,
            budget: self.budget,
            rule_names: self.rule_names.clone(),
            tables: DefinitionTables::new(),
            laws: self.laws.clone(),
            cells: self.cells.clone(),
        })
    }
}

/// Result of evaluating one pattern on one program in a batched or worker call.
#[derive(Clone, Debug)]
pub(crate) struct PatternEval {
    pub outcome: SearchOutcome,
    /// On `Route::StoppedRun` and `Route::ChainRun`, the initial state's exclusion read with the
    /// run's lists; `None` on `Route::Search`.
    pub state_exclusion: Option<Exclusion>,
    pub wall_ms: u64,
    /// True when the evaluation hit a concurrency-determinism hazard (stack stop, load stack
    /// stop, memory allowance refusal, infrastructure failure, or batch timeout) and must be
    /// re-run individually on the calling thread.
    pub retry_individually: bool,
}

/// The cells of a compiled definition: the symbols declared with the `cell` attribute, and the
/// cell sorts, each such symbol's result sort and each of its argument sorts that is a cell
/// collection's (`query::cell_collection_sort`). A variable of a cell sort stands for a whole
/// cell, or a whole collection of cells, as a rule's completion writes one for a cell it omits.
#[derive(Clone, Debug, Default)]
pub struct Cells {
    pub symbols: BTreeSet<String>,
    pub sorts: BTreeSet<Sort>,
}

impl Cells {
    /// The cells `definition` declares.
    #[must_use]
    pub fn of(definition: &KoreDefinition) -> Self {
        let mut cells = Self::default();
        for cell in query::cells(definition) {
            let Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                result_sort,
                ..
            } = cell.located.sentence
            else {
                continue;
            };
            cells.symbols.insert(symbol.name.clone());
            cells.sorts.insert(result_sort.clone());
            for argument in argument_sorts {
                if let Sort::Application { name, arguments } = argument
                    && arguments.is_empty()
                    && query::cell_collection_sort(definition, name)
                {
                    cells.sorts.insert(argument.clone());
                }
            }
        }
        cells
    }
}

/// The name of every compiled rule of `spec` an authored rule is behind (`file:line` of its
/// first author, or its label when it has one).
fn rule_names(spec: &AdmittedSpec) -> BTreeMap<String, String> {
    RuleAuthors::of(&spec.compiled)
        .iter()
        .filter_map(|(id, authors)| {
            let Authorship::Sentences(sentences) = authors else {
                return None;
            };
            let at = sentences.first()?;
            let place = sentence_value(spec, at);
            let name = place["label"].as_str().map(str::to_owned).or_else(|| {
                Some(format!(
                    "{}:{}",
                    place["file"].as_str()?,
                    place["start_line"].as_u64()?
                ))
            })?;
            Some((id.to_owned(), name))
        })
        .collect()
}

impl Searcher {
    /// The searcher of `spec`, whose main module is `main_module`.
    pub fn new(spec: &AdmittedSpec, main_module: &str, budget: Budget) -> Result<Self, String> {
        let kore = parse_definition(&spec.compiled.artifacts().definition_kore)
            .map_err(|e| format!("cannot parse the compiled definition: {e}"))?;
        let mut backend = spec
            .compiled
            .backend(
                kore.clone(),
                k_rust::kast::identifier::encode(main_module),
                budget.backend_options(),
            )
            .map_err(|e| format!("cannot build the search backend: {e}"))?;
        // Selecting the default module loads it; its load counts are then final (as
        // kink-campaign's `Runtime::prepare` reads them).
        let definition = backend
            .select_definition(None)
            .map_err(|e| format!("cannot select the main module: {e}"))?;
        let exclusions = DefinitionExclusions::of(
            &kore,
            &definition,
            &spec.compiled.compile_options().builtin_source_prefixes,
        );
        let laws = CollectionLaws::of(&kore);
        let cells = Cells::of(&kore);
        Ok(Self {
            kore: Arc::new(kore),
            backend,
            definition,
            exclusions,
            budget,
            rule_names: rule_names(spec),
            tables: DefinitionTables::new(),
            laws,
            cells,
        })
    }

    /// Extract a `Send + Sync` template for building worker-owned [`Searcher`] instances.
    pub(crate) fn template(&self) -> SearcherTemplate {
        SearcherTemplate {
            kore: Arc::clone(&self.kore),
            budget: self.budget,
            rule_names: self.rule_names.clone(),
            laws: self.laws.clone(),
            cells: self.cells.clone(),
        }
    }

    /// The compiled definition's cells.
    pub const fn cells(&self) -> &Cells {
        &self.cells
    }

    /// `term` in k-rust's canonical form under the definition's collection laws
    /// (`k_rust::kore::canonical::order_collections`): two ground terms are one term exactly
    /// where their canonical forms are equal, the collections in them compared up to the unit,
    /// associativity and (SET, MAP) commutativity laws the definition's hooks state. There is one
    /// such form, k-rust's; kink writes none of its own.
    #[must_use]
    pub fn canonical(&self, term: &Pattern) -> Pattern {
        let mut term = term.clone();
        order_collections(&mut term, &self.laws);
        term
    }

    /// The first symbol `term` applies, outermost first, that is a function or a plain symbol of
    /// the definition: one declared neither a constructor nor an injection (the backend's
    /// `SymbolAttributes::is_constructed` false: a plain symbol's application is a value only
    /// where a written sentence says so, which no answer reads) and not one of the symbols a
    /// collection of the definition is written with (`CollectionLaws::constructs`, told from the
    /// hooks). Its application is not evaluated, so `term` is no value: such a term is not
    /// compared as one. `None` where `term` applies no function. No symbol is judged by its name.
    #[must_use]
    pub fn unevaluated(&self, term: &Pattern) -> Option<String> {
        let mut pending = vec![term];
        while let Some(node) = pending.pop() {
            if let Pattern::Application { symbol, .. }
            | Pattern::AssociativeApplication { symbol, .. } = node
                && !self.laws.constructs(&symbol.name)
                && self
                    .definition
                    .symbols()
                    .get(symbol.name.as_str())
                    .is_some_and(|declared| !declared.attributes.is_constructed())
            {
                return Some(symbol.name.clone());
            }
            pending.extend(k_rust::kore::walk::children(node).into_iter().rev());
        }
        None
    }

    /// A SET or MAP concatenation in `term` whose operands certainly share an element or a key,
    /// where the term has no value because of it (`CollectionLaws::overlap`): such a
    /// concatenation is undefined (kk:t35-set-concat-overlap for a SET's, kk:t36-map-concat for a
    /// MAP's, even where the shared key is bound to one value), and so is every application it is
    /// an argument of, applications being strict. The search starts at `term` and goes on only
    /// through applications, so that every concatenation it reports is reached from `term`
    /// through applications alone: at each one that is a term (applications, domain values and
    /// element variables only) it asks k-rust's check of that subterm, and it goes no further
    /// than a connective, a binder or a set variable, past which `term` may have a value through
    /// another operand. `None` proves nothing: k-rust reports only the overlaps that are certain,
    /// and this search leaves out those past a connective. It is read only to call a term no
    /// value, never to call one a value.
    #[must_use]
    pub fn overlap(&self, term: &Pattern) -> Option<Overlap> {
        let mut pending = vec![term];
        // Invariant: every pattern in `pending` is `term` or reached from it through
        // applications alone.
        while let Some(node) = pending.pop() {
            let (Pattern::Application { arguments, .. }
            | Pattern::AssociativeApplication { arguments, .. }) = node
            else {
                continue;
            };
            if is_term(node) {
                if let Some(overlap) = self.laws.overlap(node) {
                    return Some(overlap);
                }
            } else {
                pending.extend(arguments.iter().rev());
            }
        }
        None
    }

    /// The definition every search runs on.
    pub fn definition(&self) -> &BackendDefinition {
        &self.definition
    }

    /// The normal form of `term`, a pattern without variables, under the definition: the backend's
    /// simplification of it on the proof route, admitted after the standalone verifier's checks
    /// (a term from outside the definition, such as an answer's, is checked against its
    /// signature). Two ground terms that are one value under the definition (its functions
    /// evaluated, its maps and sets in the backend's one order) have one normal form.
    ///
    /// # Errors
    ///
    /// Why the backend does not simplify the term.
    pub fn simplify(&mut self, term: &Pattern) -> Result<Pattern, String> {
        self.backend
            .simplify_kore(
                None,
                term,
                k_rust::k_rust_backend::definition::Admission::Verified,
            )
            // TODO(readings): the readings the simplification took outside every scope
            // (`Simplified::readings`) have no place in a normal form yet; not shown.
            .map(|simplified| simplified.value)
            .map_err(|error| error.to_string())
    }

    /// The exclusions of that definition.
    pub const fn exclusions(&self) -> &DefinitionExclusions {
        &self.exclusions
    }

    /// The exclusion of a program's initial state on that definition known before it is
    /// searched, if any: it applies a hook whose value the definition leaves open (kink-native
    /// `state_references_implementation_chosen`, as the campaign runner reads it). Whether its
    /// value depends on the short-circuit reading is judged on the search's own list, which holds
    /// the normalization of its start ([`Self::search`]), as the runner judges a run's
    /// (`DefinitionExclusions::state_exclusion`).
    pub fn state_exclusion(&self, initial: &Pattern) -> Option<Exclusion> {
        state_references_implementation_chosen(&self.definition, initial)
            .then_some(Exclusion::ImplementationChosenHook)
    }

    /// The state a search from `state` begins at, and the readings its content rests on
    /// (module docs, "The start"): where `state` is an application of the definition's top cell
    /// initializer, the start a run of it begins at, admitted in kink's reading mode
    /// (kink-native `admitted_start`, [`READING_MODE`]), with the readings of its content as
    /// admission gives them (`AdmittedStart::content_readings`), the readings the program's
    /// assembly took among them (kink-native `RunStart::readings`, the test's
    /// `start_readings`); every other state (a state a run reached, an end) as given, resting
    /// on the readings it is given with, none for a reached state. A search passes them to k-rust
    /// as its request's `start_readings` (kink-native `start_reading_args`); a run route rests its
    /// answer on them as a leaf lists them (kink-native `start_readings`, [`run_rests_on_start`]).
    ///
    /// # Errors
    ///
    /// Admission's refusal, as a run's is (kink-native `ExecutionAdapterFailure::InvalidState`):
    /// a variable an initializer looks up that `state` does not bind. In default mode a start
    /// whose constructor pattern cannot be built is not refused: it is the application, which the
    /// search evaluates, resting on the readings its assembly took only.
    fn start(
        &self,
        state: RunStart<'_>,
    ) -> Result<(Pattern, Vec<k_rust::kompile::ContentReading>), String> {
        state
            .admitted(&self.definition, READING_MODE)
            .map_err(|error| error.to_string())
    }

    /// One search (module docs) and its wall time.
    pub fn search<'s>(
        &mut self,
        initial: impl Into<RunStart<'s>>,
        lowered: &LoweredPattern,
    ) -> (SearchOutcome, u64) {
        let initial = initial.into();
        let started = Instant::now();
        let wall_ms = || u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        // The search starts where the program's run starts (module docs, "The start").
        let (state, content) = match self.start(initial) {
            Ok(start) => start,
            Err(error) => return (not_admitted(&error), wall_ms()),
        };
        let request = SearchPatternRequest {
            state,
            pattern: lowered.target.clone(),
            module_name: None,
            search_type: SearchTypeArg::All,
            max_depth: Some(self.budget.max_depth),
            max_breadth: None,
            max_results: Some(1),
            max_simplification_iterations: SIMPLIFICATION_ITERATIONS,
            // kink's one reading mode (kink-native `READING_MODE`, default): a step on a decided
            // parameter takes its registry default or policy pick and records it, and an answer
            // rests on a reading only where every one the search took, its start's included, is
            // decided (`decided`, `outcome`).
            reading_mode: READING_MODE,
            readings: Vec::new(),
            // The readings the start's content rests on (module docs, "The start"): in default
            // mode k-rust records them on every match's path and on the search's own list.
            start_readings: start_reading_args(&content),
            schema_version: BACKEND_SCHEMA_VERSION,
        };
        let time = Duration::from_millis(self.budget.time_ms);
        let listed = self.backend.capabilities().short_circuit_readings;
        let ground = initial.state.free_variables().is_empty();
        // The search's undecided solver answers are read from its operation record (module docs).
        let ((result, record), fired) = watchdog(time, || {
            with_operation_record(|| self.backend.search_pattern_kore(request))
        });
        let definition = &self.definition;
        let exclusions = &self.exclusions;
        let outcome = outcome(
            result,
            record.unknown_answers,
            fired,
            self.budget,
            lowered,
            &self.rule_names,
            &|state| defined_state(definition, state),
            &|readings| {
                readings_cause(exclusions, readings, listed, ground, &|| {
                    exclusions.state_depends_on_short_circuit(definition, initial.state)
                })
            },
        );
        (outcome, wall_ms())
    }

    /// Single-pattern [`Self::search`], tracking concurrency-determinism hazards when `on_worker`
    /// is true so the caller can re-run any affected item on the calling thread.
    fn search_checked<'s>(
        &mut self,
        initial: RunStart<'s>,
        lowered: &LoweredPattern,
        on_worker: bool,
    ) -> PatternEval {
        if on_worker && self.exclusions.load_stack_stops > 0 {
            return PatternEval {
                outcome: SearchOutcome::Incomplete(
                    "worker load met a stack stop; retrying on calling thread".to_owned(),
                ),
                state_exclusion: None,
                wall_ms: 0,
                retry_individually: true,
            };
        }
        let started = Instant::now();
        let wall_ms = || u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        let (state, content) = match self.start(initial) {
            Ok(start) => start,
            Err(error) => {
                return PatternEval {
                    outcome: not_admitted(&error),
                    state_exclusion: None,
                    wall_ms: wall_ms(),
                    retry_individually: on_worker,
                };
            }
        };
        let request = SearchPatternRequest {
            state,
            pattern: lowered.target.clone(),
            module_name: None,
            search_type: SearchTypeArg::All,
            max_depth: Some(self.budget.max_depth),
            max_breadth: None,
            max_results: Some(1),
            max_simplification_iterations: SIMPLIFICATION_ITERATIONS,
            reading_mode: READING_MODE,
            readings: Vec::new(),
            start_readings: start_reading_args(&content),
            schema_version: BACKEND_SCHEMA_VERSION,
        };
        let time = Duration::from_millis(self.budget.time_ms);
        let listed = self.backend.capabilities().short_circuit_readings;
        let ground = initial.state.free_variables().is_empty();
        let ((result, record), fired) = watchdog(time, || {
            with_operation_record(|| self.backend.search_pattern_kore(request))
        });
        let response_hazard = result.as_ref().is_ok_and(search_response_worker_hazard);
        let definition = &self.definition;
        let exclusions = &self.exclusions;
        let out = outcome(
            result,
            record.unknown_answers,
            fired,
            self.budget,
            lowered,
            &self.rule_names,
            &|state| defined_state(definition, state),
            &|readings| {
                readings_cause(exclusions, readings, listed, ground, &|| {
                    exclusions.state_depends_on_short_circuit(definition, initial.state)
                })
            },
        );
        let retry_individually = on_worker
            && (record.stack_stops > 0
                || response_hazard
                || matches!(out, SearchOutcome::Failed(_)));
        PatternEval {
            outcome: out,
            state_exclusion: None,
            wall_ms: wall_ms(),
            retry_individually,
        }
    }

    /// Multi-pattern [`Self::search`]: evaluates all `lowered` single patterns on `initial` in
    /// one `Backend::search_patterns_kore` traversal.
    ///
    /// Any batch-level or per-pattern hazard (batch timeout, stack stop, allowance refusal,
    /// load stack stop, or backend failure) falls back to individual [`Self::search`] inline on
    /// the calling thread (`!on_worker`), or flags `retry_individually` for calling-thread retry
    /// when `on_worker` is true.
    pub(crate) fn search_many<'s>(
        &mut self,
        initial: impl Into<RunStart<'s>>,
        lowered: &[&LoweredPattern],
        on_worker: bool,
    ) -> Vec<PatternEval> {
        let initial = initial.into();
        if lowered.is_empty() {
            return Vec::new();
        }
        if let [only] = lowered {
            return vec![self.search_checked(initial, only, on_worker)];
        }
        let retry_all = |reason: &str| {
            vec![
                PatternEval {
                    outcome: SearchOutcome::Incomplete(reason.to_owned()),
                    state_exclusion: None,
                    wall_ms: 0,
                    retry_individually: true,
                };
                lowered.len()
            ]
        };
        if on_worker && self.exclusions.load_stack_stops > 0 {
            return retry_all("worker load met a stack stop; retrying on calling thread");
        }
        let started = Instant::now();
        let wall_ms = || u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        let (state, content) = match self.start(initial) {
            Ok(start) => start,
            Err(error) => {
                let elapsed = wall_ms();
                return vec![
                    PatternEval {
                        outcome: not_admitted(&error),
                        state_exclusion: None,
                        wall_ms: elapsed,
                        retry_individually: on_worker,
                    };
                    lowered.len()
                ];
            }
        };
        let request = SearchPatternsRequest {
            state,
            targets: lowered.iter().map(|pat| pat.target.clone()).collect(),
            module_name: None,
            search_type: SearchTypeArg::All,
            max_depth: Some(self.budget.max_depth),
            max_breadth: None,
            max_results: Some(1),
            max_simplification_iterations: SIMPLIFICATION_ITERATIONS,
            reading_mode: READING_MODE,
            readings: Vec::new(),
            start_readings: start_reading_args(&content),
            schema_version: BACKEND_SCHEMA_VERSION,
        };
        let time = Duration::from_millis(self.budget.time_ms);
        let listed = self.backend.capabilities().short_circuit_readings;
        let ground = initial.state.free_variables().is_empty();
        let ((result, record), fired) = watchdog(time, || {
            with_operation_record(|| self.backend.search_patterns_kore(request))
        });
        let elapsed = wall_ms();
        let items = match result {
            Ok(res) if !fired && record.stack_stops == 0 && res.results.len() == lowered.len() => {
                res.results
            }
            _ => {
                if on_worker {
                    return retry_all(
                        "batched search hit a timeout, stack stop, or failure; retrying \
                         individually on calling thread",
                    );
                }
                return lowered
                    .iter()
                    .map(|pat| {
                        let (outcome, wall_ms) = self.search(initial, pat);
                        PatternEval {
                            outcome,
                            state_exclusion: None,
                            wall_ms,
                            retry_individually: false,
                        }
                    })
                    .collect();
            }
        };
        let mut results = Vec::with_capacity(lowered.len());
        let mut retry_indices = Vec::new();
        {
            let definition = &self.definition;
            let exclusions = &self.exclusions;
            for (slot, (item, pat)) in items.into_iter().zip(lowered).enumerate() {
                let item_hazard = search_response_batch_hazard(&item.response);
                let out = outcome(
                    Ok(item.response),
                    item.smt_unknowns,
                    false,
                    self.budget,
                    pat,
                    &self.rule_names,
                    &|state| defined_state(definition, state),
                    &|readings| {
                        readings_cause(exclusions, readings, listed, ground, &|| {
                            exclusions.state_depends_on_short_circuit(definition, initial.state)
                        })
                    },
                );
                let needs_fallback = item_hazard
                    || matches!(out, SearchOutcome::ClockStopped(_) | SearchOutcome::Failed(_));
                if needs_fallback {
                    retry_indices.push(slot);
                }
                results.push(PatternEval {
                    outcome: out,
                    state_exclusion: None,
                    wall_ms: elapsed,
                    retry_individually: on_worker && needs_fallback,
                });
            }
        }
        if !on_worker {
            for slot in retry_indices {
                let (outcome, wall_ms) = self.search(initial, lowered[slot]);
                results[slot] = PatternEval {
                    outcome,
                    state_exclusion: None,
                    wall_ms,
                    retry_individually: false,
                };
            }
        }
        results
    }

    /// Whether `end`, an end of a program's baseline run, matches `lowered` (`crate::expect`,
    /// "Expectations of a K flow"): a search of depth 0 from `end`, read by [`end_outcome`].
    /// `left_out` names the element variables that stand in `end` for content the end does not
    /// state (a cell the second slot leaves out): a match is then a hit only where it holds of
    /// every such content. `refutable` says whether a search without a match is complete: true
    /// where `lowered` matches each such variable by a variable of its own that nothing else
    /// constrains (`crate::expect::ends`), so a failure is decided by the cells it states.
    pub fn match_end(
        &mut self,
        end: &Pattern,
        lowered: &LoweredPattern,
        left_out: &BTreeSet<String>,
        refutable: bool,
    ) -> SearchOutcome {
        // An end is a state a run reached, which admission leaves as given ([`Self::start`]).
        let (state, content) = match self.start(end.into()) {
            Ok(start) => start,
            Err(error) => return not_admitted(&error),
        };
        let request = SearchPatternRequest {
            state,
            pattern: lowered.target.clone(),
            module_name: None,
            search_type: SearchTypeArg::All,
            max_depth: Some(0),
            max_breadth: None,
            max_results: None,
            max_simplification_iterations: SIMPLIFICATION_ITERATIONS,
            // kink's one reading mode (kink-native `READING_MODE`, default): a step on a decided
            // parameter takes its registry default or policy pick and records it, and an answer
            // rests on a reading only where every one the search took, its start's included, is
            // decided (`decided`, `end_outcome`).
            reading_mode: READING_MODE,
            readings: Vec::new(),
            // The readings the start's content rests on, as [`Self::search`] passes them (none
            // for an end, which admission leaves as given).
            start_readings: start_reading_args(&content),
            schema_version: BACKEND_SCHEMA_VERSION,
        };
        let time = Duration::from_millis(self.budget.time_ms);
        let listed = self.backend.capabilities().short_circuit_readings;
        let ground = left_out.is_empty();
        let ((result, record), fired) = watchdog(time, || {
            with_operation_record(|| self.backend.search_pattern_kore(request))
        });
        let definition = &self.definition;
        let exclusions = &self.exclusions;
        end_outcome(
            result,
            record.unknown_answers,
            fired,
            self.budget,
            lowered,
            end,
            (left_out, refutable),
            &|readings| {
                readings_cause(exclusions, readings, listed, ground, &|| {
                    exclusions.state_depends_on_short_circuit(definition, end)
                })
            },
        )
    }

    /// One check of a corpus with `[stop]` (module docs, the stopped route): the run of the
    /// test `test_id` from `initial` as every campaign of the command makes it (`stop`, the
    /// test's count and the stop's condition in one request, under the budget's bounds,
    /// `baseline_max_work` and `baseline_max_polls`, the bounds of a baseline result run, which
    /// it is; a run `baseline_max_polls` cut is [`SearchOutcome::Incomplete`], its cause naming
    /// the bound), matching every state it reaches against `lowered` with proof
    /// agreement (module docs); its outcome, the
    /// exclusion of the initial state read with the run's lists (kink-native
    /// `DefinitionExclusions::state_exclusion`, as the baseline runner reads it), and its wall
    /// time. `exclusions` are the definition exclusions the run is judged with.
    pub fn run_stopped<'s>(
        &mut self,
        stop: kink_campaign::Stop,
        test_id: &str,
        initial: impl Into<RunStart<'s>>,
        lowered: &LoweredPattern,
        exclusions: &DefinitionExclusions,
    ) -> (SearchOutcome, Option<Exclusion>, u64) {
        let started = Instant::now();
        let wall_ms = || u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        // The run starts where a search does (module docs, "The start"); its answer rests on that
        // start's readings ([`run_rests_on_start`]).
        let initial = initial.into();
        let start = match self.start(initial) {
            Ok((_, content)) => start_readings(&content),
            Err(error) => return (not_admitted(&error), None, wall_ms()),
        };
        let matched = stop.execute_result_matching(
            &ExecutionAdapter::with_profile(SolverProfile::BUILD),
            &mut self.backend,
            &mut self.tables,
            test_id,
            initial,
            execution_budget(self.budget),
            // The run is a baseline result run of the program, so the bounds of one bound it.
            ResultRun {
                max_work: self.budget.baseline_max_work,
                max_polls: self.budget.baseline_max_polls,
                ..ResultRun::default()
            },
            // Proof agreement: a refutation in execution mode alone may rest on a value the
            // definition leaves open that nothing records, so a no needs both modes to refute.
            &StateMatchRequest {
                proof_agreement: true,
                ..StateMatchRequest::new(lowered.target.clone())
            },
            exclusions,
        );
        let (outcome, state) = match matched {
            Err(failure) => (
                SearchOutcome::Failed(format!("k-rust refused the stopped run: {failure:?}")),
                None,
            ),
            Ok(matched) => {
                let state = matched.execution.as_ref().and_then(|execution| {
                    exclusions.state_exclusion(&self.definition, initial.state, execution.facts())
                });
                let outcome = match &matched.answer {
                    // The reach rests on the readings its path and match took; the start's are
                    // added with the start's verdict ([`run_rests_on_start`]).
                    MatchAnswer::Hit(reach) => {
                        let (witness, _) = self.stopped_witness(reach, lowered);
                        resting_on(witness, &reach.readings)
                    }
                    MatchAnswer::No => SearchOutcome::Complete { smt_unknowns: 0 },
                    MatchAnswer::Unknown(unknown) => {
                        let clause = self.budget.baseline_max_polls.map(stopped_poll_clause);
                        let words = RunWords {
                            poll: clause.as_deref(),
                            ..STOPPED_WORDS
                        };
                        let cause = run_cause(
                            unknown,
                            matched.execution.as_ref(),
                            self.budget,
                            &words,
                            &|_| lowered.requires_only_note(),
                        );
                        if matches!(unknown, MatchUnknown::Clock) {
                            SearchOutcome::ClockStopped(cause)
                        } else {
                            SearchOutcome::Incomplete(cause)
                        }
                    }
                };
                (outcome, state)
            }
        };
        (run_rests_on_start(outcome, &start), state, wall_ms())
    }

    /// Single-pattern [`Self::run_stopped`], tracking concurrency-determinism hazards when
    /// `on_worker` is true so the caller can re-run any affected item on the calling thread.
    fn run_stopped_checked<'s>(
        &mut self,
        stop: kink_campaign::Stop,
        test_id: &str,
        initial: RunStart<'s>,
        lowered: &LoweredPattern,
        exclusions: &DefinitionExclusions,
        on_worker: bool,
    ) -> PatternEval {
        if on_worker && (self.exclusions.load_stack_stops > 0 || exclusions.load_stack_stops > 0) {
            return PatternEval {
                outcome: SearchOutcome::Incomplete(
                    "worker load met a stack stop; retrying on calling thread".to_owned(),
                ),
                state_exclusion: None,
                wall_ms: 0,
                retry_individually: true,
            };
        }
        let started = Instant::now();
        let wall_ms = || u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        let start = match self.start(initial) {
            Ok((_, content)) => start_readings(&content),
            Err(error) => {
                return PatternEval {
                    outcome: not_admitted(&error),
                    state_exclusion: None,
                    wall_ms: wall_ms(),
                    retry_individually: on_worker,
                };
            }
        };
        let (matched, record) = with_operation_record(|| {
            stop.execute_result_matching(
                &ExecutionAdapter::with_profile(SolverProfile::BUILD),
                &mut self.backend,
                &mut self.tables,
                test_id,
                initial,
                execution_budget(self.budget),
                ResultRun {
                    max_work: self.budget.baseline_max_work,
                    max_polls: self.budget.baseline_max_polls,
                    ..ResultRun::default()
                },
                &StateMatchRequest {
                    proof_agreement: true,
                    ..StateMatchRequest::new(lowered.target.clone())
                },
                exclusions,
            )
        });
        let (outcome, state, hazard) = match matched {
            Err(failure) => (
                SearchOutcome::Failed(format!("k-rust refused the stopped run: {failure:?}")),
                None,
                true,
            ),
            Ok(matched) => {
                let exec_hazard = matched.execution.as_ref().is_none_or(execution_worker_hazard);
                let answer_hazard = match_answer_worker_hazard(&matched.answer);
                let state = matched.execution.as_ref().and_then(|execution| {
                    exclusions.state_exclusion(&self.definition, initial.state, execution.facts())
                });
                let (outcome, witness_stack_stop) = self.stopped_answer_outcome(
                    &matched.answer,
                    matched.execution.as_ref(),
                    lowered,
                );
                (
                    outcome,
                    state,
                    exec_hazard || answer_hazard || witness_stack_stop,
                )
            }
        };
        let retry_individually = on_worker && (hazard || record.stack_stops > 0);
        PatternEval {
            outcome: run_rests_on_start(outcome, &start),
            state_exclusion: state,
            wall_ms: wall_ms(),
            retry_individually,
        }
    }

    /// Multi-pattern [`Self::run_stopped`]: evaluates all `lowered` single patterns on `initial`
    /// in one `Stop::execute_result_matching_many` (`match_states` + `extra_match_states`) run.
    ///
    /// If the batched execution fails (e.g., an extra target introduces an out-of-range MInt
    /// literal), times out, or hits a stack stop / allowance refusal, affected patterns fall back
    /// cleanly to individual [`Self::run_stopped`] (inline on the calling thread, or flagged
    /// `retry_individually` on a worker thread).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn run_stopped_many<'s>(
        &mut self,
        stop: kink_campaign::Stop,
        test_id: &str,
        initial: impl Into<RunStart<'s>>,
        lowered: &[&LoweredPattern],
        exclusions: &DefinitionExclusions,
        on_worker: bool,
    ) -> Vec<PatternEval> {
        let initial = initial.into();
        if lowered.is_empty() {
            return Vec::new();
        }
        if let [only] = lowered {
            return vec![self.run_stopped_checked(
                stop,
                test_id,
                initial,
                only,
                exclusions,
                on_worker,
            )];
        }
        let retry_all = |reason: &str| {
            vec![
                PatternEval {
                    outcome: SearchOutcome::Incomplete(reason.to_owned()),
                    state_exclusion: None,
                    wall_ms: 0,
                    retry_individually: true,
                };
                lowered.len()
            ]
        };
        if on_worker && (self.exclusions.load_stack_stops > 0 || exclusions.load_stack_stops > 0) {
            return retry_all("worker load met a stack stop; retrying on calling thread");
        }
        let started = Instant::now();
        let wall_ms = || u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        let start = match self.start(initial) {
            Ok((_, content)) => start_readings(&content),
            Err(error) => {
                let elapsed = wall_ms();
                return vec![
                    PatternEval {
                        outcome: not_admitted(&error),
                        state_exclusion: None,
                        wall_ms: elapsed,
                        retry_individually: on_worker,
                    };
                    lowered.len()
                ];
            }
        };
        let targets = lowered
            .iter()
            .map(|pat| StateMatchRequest {
                proof_agreement: true,
                ..StateMatchRequest::new(pat.target.clone())
            })
            .collect::<Vec<_>>();
        let (matched, record) = with_operation_record(|| {
            stop.execute_result_matching_many(
                &ExecutionAdapter::with_profile(SolverProfile::BUILD),
                &mut self.backend,
                &mut self.tables,
                test_id,
                initial,
                execution_budget(self.budget),
                ResultRun {
                    max_work: self.budget.baseline_max_work,
                    max_polls: self.budget.baseline_max_polls,
                    ..ResultRun::default()
                },
                &targets,
                exclusions,
            )
        });
        let elapsed = wall_ms();
        let matched = match matched {
            Ok(matched)
                if record.stack_stops == 0
                    && matched.answers.len() == lowered.len()
                    && matched.execution.as_ref().is_some_and(|exec| {
                        !exec.timed_out() && !execution_worker_hazard(exec)
                    }) =>
            {
                matched
            }
            _ => {
                if on_worker {
                    return retry_all(
                        "batched stopped run hit a timeout, stack stop, or failure; retrying \
                         individually on calling thread",
                    );
                }
                return lowered
                    .iter()
                    .map(|pat| {
                        let (outcome, state, wall_ms) =
                            self.run_stopped(stop, test_id, initial, pat, exclusions);
                        PatternEval {
                            outcome,
                            state_exclusion: state,
                            wall_ms,
                            retry_individually: false,
                        }
                    })
                    .collect();
            }
        };
        let state = matched.execution.as_ref().and_then(|execution| {
            exclusions.state_exclusion(&self.definition, initial.state, execution.facts())
        });
        let mut results = Vec::with_capacity(lowered.len());
        let mut retry_indices = Vec::new();
        for (slot, (answer, pat)) in matched.answers.iter().zip(lowered).enumerate() {
            let answer_hazard = match_answer_batch_hazard(answer);
            let (outcome, witness_stack_stop) = if answer_hazard {
                (
                    SearchOutcome::Incomplete(
                        "batched stopped-run match hit a hazard; retrying individually".to_owned(),
                    ),
                    false,
                )
            } else {
                self.stopped_answer_outcome(answer, matched.execution.as_ref(), pat)
            };
            let needs_fallback = answer_hazard || witness_stack_stop;
            if needs_fallback {
                retry_indices.push(slot);
            }
            results.push(PatternEval {
                outcome: run_rests_on_start(outcome, &start),
                state_exclusion: state,
                wall_ms: elapsed,
                retry_individually: on_worker && needs_fallback,
            });
        }
        if !on_worker {
            for slot in retry_indices {
                let (outcome, state, wall_ms) =
                    self.run_stopped(stop, test_id, initial, lowered[slot], exclusions);
                results[slot] = PatternEval {
                    outcome,
                    state_exclusion: state,
                    wall_ms,
                    retry_individually: false,
                };
            }
        }
        results
    }

    fn stopped_answer_outcome(
        &mut self,
        answer: &MatchAnswer,
        execution: Option<&AdaptedExecution>,
        lowered: &LoweredPattern,
    ) -> (SearchOutcome, bool) {
        match answer {
            MatchAnswer::Hit(reach) => {
                let ((witness, bindings_hazard), record) =
                    with_operation_record(|| self.stopped_witness(reach, lowered));
                (
                    resting_on(witness, &reach.readings),
                    bindings_hazard || record.stack_stops > 0,
                )
            }
            MatchAnswer::No => (SearchOutcome::Complete { smt_unknowns: 0 }, false),
            MatchAnswer::Unknown(unknown) => {
                let clause = self.budget.baseline_max_polls.map(stopped_poll_clause);
                let words = RunWords {
                    poll: clause.as_deref(),
                    ..STOPPED_WORDS
                };
                let cause = run_cause(
                    unknown,
                    execution,
                    self.budget,
                    &words,
                    &|_| lowered.requires_only_note(),
                );
                let out = if matches!(unknown, MatchUnknown::Clock) {
                    SearchOutcome::ClockStopped(cause)
                } else {
                    SearchOutcome::Incomplete(cause)
                };
                (out, false)
            }
        }
    }

    /// The facts of a stopped run's witness (module docs, the stopped route; [`witness`]): its
    /// depth and state as the run reported them, `rules` null, and the bindings of an unconditional match
    /// of the pattern against the reached state ([`Self::stopped_bindings`]).
    fn stopped_witness(&mut self, reach: &MatchedState, lowered: &LoweredPattern) -> (Value, bool) {
        // A hit is never a reach k-rust marks `unwritable` (kink-campaign `MatchUnknown::
        // Unwritable`), so the state printed and matched again here is the state.
        debug_assert!(reach.unwritable.is_none(), "a marked reach is no hit");
        let (bindings, hazard) = self.stopped_bindings(&reach.state, lowered);
        (
            json!({
                "depth": reach.depth,
                "state": reach.state.to_string(),
                "bindings": bindings,
                "rules": null,
            }),
            hazard,
        )
    }

    /// One check of a chain (module docs, the chain route): the run of the test `test_id` from
    /// `initial` as [`Self::run_stopped`] makes it, under `stop` ([`kink_campaign::Stop::NONE`] on
    /// a corpus without `[stop]`), matching `chain` along its paths with proof agreement on every
    /// part and at most `partial_cap` partial occurrences per path; its outcome, the exclusion of
    /// the initial state read with the run's lists, and its wall time. The run is bounded by
    /// `work`, its bound of polls ([`ChainWork`]), and by `baseline_max_work` where the manifest
    /// sets it, the bound of a run of the baseline's definition, whichever it reaches first; both
    /// are counted. A run `work` cut is [`SearchOutcome::WorkCut`]. Unlike the stopped run it
    /// takes no `baseline_max_polls`: `work` is its bound of polls, derived from baseline runs
    /// that `baseline_max_polls` bounds, and a chain run is no baseline run.
    #[allow(clippy::too_many_arguments)]
    pub fn run_chain<'s>(
        &mut self,
        stop: kink_campaign::Stop,
        test_id: &str,
        initial: impl Into<RunStart<'s>>,
        chain: &LoweredChain,
        partial_cap: usize,
        work: ChainWork,
        exclusions: &DefinitionExclusions,
    ) -> (SearchOutcome, Option<Exclusion>, u64) {
        let started = Instant::now();
        let wall_ms = || u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        // The run starts where a search does, and its answer rests on that start's readings, as
        // the stopped route's does.
        let initial = initial.into();
        let start = match self.start(initial) {
            Ok((_, content)) => start_readings(&content),
            Err(error) => return (not_admitted(&error), None, wall_ms()),
        };
        let matched = stop.execute_result_chain_matching(
            &ExecutionAdapter::with_profile(SolverProfile::BUILD),
            &mut self.backend,
            &mut self.tables,
            test_id,
            initial,
            execution_budget(self.budget),
            ResultRun {
                max_work: self.budget.baseline_max_work,
                max_polls: Some(work.bound),
                ..ResultRun::default()
            },
            chain.request(partial_cap),
            // Proof agreement on every part, for the reason the stopped route gives.
            true,
            exclusions,
        );
        let (outcome, state) = match matched {
            Err(failure) => (
                SearchOutcome::Failed(format!("k-rust refused the chain run: {failure:?}")),
                None,
            ),
            Ok(matched) => {
                let state = matched.execution.as_ref().and_then(|execution| {
                    exclusions.state_exclusion(&self.definition, initial.state, execution.facts())
                });
                let outcome = match &matched.answer {
                    // The completion rests on the readings its path's steps took (a chain's
                    // match takes none); the start's are added with the start's verdict.
                    MatchAnswer::Hit(completion) => {
                        resting_on(chain_witness(completion, chain), &completion.readings)
                    }
                    MatchAnswer::No => SearchOutcome::Complete { smt_unknowns: 0 },
                    MatchAnswer::Unknown(unknown) => {
                        let clause = work.clause();
                        let words = RunWords {
                            system: if stop.is_none() {
                                "the system without a stop"
                            } else {
                                "the truncated system"
                            },
                            cap: Some(partial_cap),
                            poll: Some(&clause),
                            ..CHAIN_WORDS
                        };
                        let cause = run_cause(
                            unknown,
                            matched.execution.as_ref(),
                            self.budget,
                            &words,
                            &|undecided| chain_notes(chain, undecided),
                        );
                        if matches!(unknown, MatchUnknown::Clock) {
                            SearchOutcome::ClockStopped(cause)
                        } else if matches!(unknown, MatchUnknown::Incomplete { .. })
                            && matched.execution.as_ref().is_some_and(poll_cut)
                        {
                            SearchOutcome::WorkCut(cause)
                        } else {
                            SearchOutcome::Incomplete(cause)
                        }
                    }
                };
                (outcome, state)
            }
        };
        (run_rests_on_start(outcome, &start), state, wall_ms())
    }

    /// [`Self::run_chain`], tracking concurrency-determinism hazards when `on_worker` is true so
    /// the caller can re-run any affected chain on the calling thread.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn run_chain_checked<'s>(
        &mut self,
        stop: kink_campaign::Stop,
        test_id: &str,
        initial: impl Into<RunStart<'s>>,
        chain: &LoweredChain,
        partial_cap: usize,
        work: ChainWork,
        exclusions: &DefinitionExclusions,
        on_worker: bool,
    ) -> PatternEval {
        if on_worker && (self.exclusions.load_stack_stops > 0 || exclusions.load_stack_stops > 0) {
            return PatternEval {
                outcome: SearchOutcome::Incomplete(
                    "worker load met a stack stop; retrying on calling thread".to_owned(),
                ),
                state_exclusion: None,
                wall_ms: 0,
                retry_individually: true,
            };
        }
        let started = Instant::now();
        let wall_ms = || u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
        let initial = initial.into();
        let start = match self.start(initial) {
            Ok((_, content)) => start_readings(&content),
            Err(error) => {
                return PatternEval {
                    outcome: not_admitted(&error),
                    state_exclusion: None,
                    wall_ms: wall_ms(),
                    retry_individually: on_worker,
                };
            }
        };
        let (matched, record) = with_operation_record(|| {
            stop.execute_result_chain_matching(
                &ExecutionAdapter::with_profile(SolverProfile::BUILD),
                &mut self.backend,
                &mut self.tables,
                test_id,
                initial,
                execution_budget(self.budget),
                ResultRun {
                    max_work: self.budget.baseline_max_work,
                    max_polls: Some(work.bound),
                    ..ResultRun::default()
                },
                chain.request(partial_cap),
                true,
                exclusions,
            )
        });
        let (outcome, state, hazard) = match matched {
            Err(failure) => (
                SearchOutcome::Failed(format!("k-rust refused the chain run: {failure:?}")),
                None,
                true,
            ),
            Ok(matched) => {
                let exec_hazard = matched.execution.as_ref().is_none_or(execution_worker_hazard);
                let answer_hazard = match_answer_worker_hazard(&matched.answer);
                let state = matched.execution.as_ref().and_then(|execution| {
                    exclusions.state_exclusion(&self.definition, initial.state, execution.facts())
                });
                let outcome = match &matched.answer {
                    MatchAnswer::Hit(completion) => {
                        resting_on(chain_witness(completion, chain), &completion.readings)
                    }
                    MatchAnswer::No => SearchOutcome::Complete { smt_unknowns: 0 },
                    MatchAnswer::Unknown(unknown) => {
                        let clause = work.clause();
                        let words = RunWords {
                            system: if stop.is_none() {
                                "the system without a stop"
                            } else {
                                "the truncated system"
                            },
                            cap: Some(partial_cap),
                            poll: Some(&clause),
                            ..CHAIN_WORDS
                        };
                        let cause = run_cause(
                            unknown,
                            matched.execution.as_ref(),
                            self.budget,
                            &words,
                            &|undecided| chain_notes(chain, undecided),
                        );
                        if matches!(unknown, MatchUnknown::Clock) {
                            SearchOutcome::ClockStopped(cause)
                        } else if matches!(unknown, MatchUnknown::Incomplete { .. })
                            && matched.execution.as_ref().is_some_and(poll_cut)
                        {
                            SearchOutcome::WorkCut(cause)
                        } else {
                            SearchOutcome::Incomplete(cause)
                        }
                    }
                };
                (outcome, state, exec_hazard || answer_hazard)
            }
        };
        let retry_individually = on_worker && (hazard || record.stack_stops > 0);
        PatternEval {
            outcome: run_rests_on_start(outcome, &start),
            state_exclusion: state,
            wall_ms: wall_ms(),
            retry_individually,
        }
    }

    /// The bindings of the author's variables in a match of `lowered` against `state`, a state
    /// the stopped run reached: a search of depth 0 from `state`, every match it gives, and the
    /// first of them without a condition, which is the kind of match the run's matcher reached
    /// (a reach is matched with empty constraints). The work is bounded by itself, not by a
    /// clock: one normalization of a state already in normal form within the simplification
    /// bound, and one match, whose solver queries are bounded by the manifest's resource units.
    /// So with no watchdog to fire, the bindings are a function of the state, the pattern and the
    /// definition, as the answer they explain is. Where the search fails or gives no match
    /// without a condition, the bindings are absent, `{absent: reason}`, which no array of
    /// bindings is (an empty array says the author wrote no variable). The bindings are for the
    /// reader only: no answer reads them. The request passes the readings its start rests on
    /// ([`Self::start`]; none for a reached state, which admission leaves as given), as every
    /// search's does, so it states its start truly; in default mode they change no binding.
    fn stopped_bindings(&mut self, state: &Pattern, lowered: &LoweredPattern) -> (Value, bool) {
        let absent = |reason: String| json!({ "absent": reason });
        let (state, content) = match self.start(state.into()) {
            Ok(start) => start,
            Err(error) => {
                return (
                    absent(format!(
                        "the reached state is not admitted as a search's start: {error}"
                    )),
                    false,
                );
            }
        };
        let request = SearchPatternRequest {
            state,
            pattern: lowered.target.clone(),
            module_name: None,
            search_type: SearchTypeArg::All,
            max_depth: Some(0),
            max_breadth: None,
            max_results: None,
            max_simplification_iterations: SIMPLIFICATION_ITERATIONS,
            // kink's one reading mode (kink-native `READING_MODE`, default): a step on a decided
            // parameter takes its registry default or policy pick and records it, and an answer
            // rests on a reading only where every one the search took is decided (`decided`,
            // `outcome`).
            reading_mode: READING_MODE,
            readings: Vec::new(),
            start_readings: start_reading_args(&content),
            schema_version: BACKEND_SCHEMA_VERSION,
        };
        match self.backend.search_pattern_kore(request) {
            Err(error) => (
                absent(format!(
                    "matching the reached state against the pattern again failed: {error}"
                )),
                true,
            ),
            Ok(response) => {
                let hazard = search_response_worker_hazard(&response);
                let value = response
                    .matches
                    .iter()
                    .find(|found| found.constraints.is_empty())
                    .map_or_else(
                        || {
                            absent(
                                "matching the reached state against the pattern again gave no match \
                                 without a condition"
                                    .to_owned(),
                            )
                        },
                        // A binding is written with the matched state's symbols, so where the
                        // state's KORE is not its writing ([`unwritable`]) the bindings are refused.
                        // The converse does not hold: a match may bind a value the state does not
                        // hold as such (a list's rest), which may have no writing in a state that
                        // has one, and k-rust's search matches carry no mark of their bindings
                        // (k-rust `SearchMatchOutput`), so such a binding is printed unmarked here.
                        // The bindings are for the reader only (no answer reads them).
                        |found| match unwritable(&found.state) {
                            Some(why) => absent(format!(
                                "matching the reached state against the pattern again gave a match \
                                 whose state has no writing: {why}"
                            )),
                            None => witness(found, lowered, &self.rule_names)["bindings"].take(),
                        },
                    );
                (value, hazard)
            }
        }
    }
}

/// Whether a single-pattern search response on a worker thread falls outside k-rust's
/// concurrency-determinism promise (allowance refusal or stack exhaustion).
fn search_response_worker_hazard(response: &KorePatternSearchResponse) -> bool {
    !response.allowance_refusals.is_empty()
        || response.incomplete.iter().any(|entry| {
            matches!(
                entry,
                IncompleteSearchOutput::Indeterminate {
                    reason: SearchFailureOutput::StackExhausted,
                    ..
                } | IncompleteSearchOutput::Simplification {
                    error: SearchFailureOutput::StackExhausted,
                    ..
                }
            )
        })
}

/// Whether a batched multi-pattern search response item requires individual fallback (worker
/// hazards plus batch-induced cancellation).
fn search_response_batch_hazard(response: &KorePatternSearchResponse) -> bool {
    search_response_worker_hazard(response)
        || response
            .incomplete
            .iter()
            .any(|entry| matches!(entry, IncompleteSearchOutput::Cancelled { .. }))
}

/// Whether a stopped/chain execution on a worker thread falls outside k-rust's concurrency
/// determinism promise (stack stop or memory allowance refusal).
fn execution_worker_hazard(execution: &AdaptedExecution) -> bool {
    execution.stack_stops() > 0 || !execution.facts().allowance_refusals.is_empty()
}

/// Whether a single-target [`MatchAnswer`] on a worker thread falls outside the concurrency
/// determinism promise.
fn match_answer_worker_hazard<R>(answer: &MatchAnswer<R>) -> bool {
    matches!(
        answer,
        MatchAnswer::Unknown(
            MatchUnknown::MatcherStackStop(_)
                | MatchUnknown::StopConditionRefused(_)
                | MatchUnknown::Exclusion(
                    Exclusion::StackStop | Exclusion::LoadStackStop | Exclusion::AllowanceRefusal
                )
        )
    )
}

/// Whether a batched multi-target [`MatchAnswer`] requires individual fallback (worker hazards
/// plus batch-induced clock stop).
fn match_answer_batch_hazard<R>(answer: &MatchAnswer<R>) -> bool {
    match_answer_worker_hazard(answer) || matches!(answer, MatchAnswer::Unknown(MatchUnknown::Clock))
}

/// The note of a witness on the search route ([`rendered_witness`]).
const SEARCH_WITNESS_NOTE: &str = "the state is listed by its cells: a cell the pattern names is \
     printed in full, every other cell shortened (a collection of more than a few elements by its \
     length and its last elements for a list, its first entries for a map or a set; any other \
     content cut), each value as K text or, where the K printer refused it, as KORE; a binding is \
     printed in full, a long collection shortened likewise; rules name the rewrite steps of one \
     path from the initial state to the matching state, each by its label, else by the file and \
     line of the rule written for it, else by its compiled id; the cache record keeps the state \
     and the bindings whole, as KORE";

/// The note of a stopped run's witness ([`Searcher::stopped_witness`], [`rendered_witness`]).
const STOPPED_WITNESS_NOTE: &str = "the state and the bindings are printed as a search's witness \
     prints them; rules is null: the stopped run reports the depth and the state of the first state it reached that matches, not \
     the rewrite steps of the path to it, and a search for that path could find another path, \
     past a stop; the bindings are those of a match of the pattern against that state without a \
     condition, or {absent: reason} where none was produced";

/// The note of a chain's witness ([`chain_witness`], [`rendered_chain_witness`]).
const CHAIN_WITNESS_NOTE: &str = "the witness is a completion of the chain on one path of the \
     run: depth and state are its last step's, bindings the values of every variable of the \
     chain's steps you wrote, once each, and steps each step's depth, state and the bindings of \
     its own variables (a variable an earlier step bound is that step's); each state is printed as \
     a search's witness prints it, the cells that step names in full; rules is null: the run \
     reports the states of the completion, not the rewrite steps between them";

/// A completed chain's witness as facts (module docs, the chain route): `{depth, state, bindings,
/// rules, steps}`, `depth` and `state` the last step's, `rules` null, `steps` each step's
/// `{step, depth, state, bindings}` in step order, and `bindings` every binding of the steps'
/// in step order, once per variable. A step's bindings are those the run reports for the step's
/// own variables, without those the compiler minted for its part ([`generated`]); the states
/// and values are whole KORE text, as a single pattern's witness keeps them. A hit adds the
/// readings it rests on ([`resting_on`]).
fn chain_witness(
    completion: &kink_native::execution::ChainCompletion,
    chain: &LoweredChain,
) -> Value {
    // A hit is never a completion with a step state or binding k-rust marks `unwritable`
    // (kink-campaign `MatchUnknown::Unwritable`), so each state and value printed here is its own.
    debug_assert!(
        completion
            .steps
            .iter()
            .all(|step| step.unwritable_step().is_none()),
        "a marked completion is no hit"
    );
    let mut all = Vec::new();
    let mut seen = BTreeSet::new();
    let steps = completion
        .steps
        .iter()
        .map(|matched| {
            let lowered = matched
                .step
                .checked_sub(1)
                .and_then(|index| chain.steps.get(index))
                .map(|step| &step.pattern);
            let bindings = matched
                .bindings
                .iter()
                .filter(|binding| {
                    !matches!((&binding.variable, lowered), (Pattern::Variable(variable), Some(lowered))
                        if generated(lowered, &variable.name))
                })
                .map(|binding| {
                    json!({
                        "variable": binding.variable.to_string(),
                        "value": binding.value.to_string(),
                    })
                })
                .collect::<Vec<_>>();
            for binding in &bindings {
                if seen.insert(binding["variable"].to_string()) {
                    all.push(binding.clone());
                }
            }
            json!({
                "step": matched.step,
                "depth": matched.depth,
                "state": matched.state.to_string(),
                "bindings": bindings,
            })
        })
        .collect::<Vec<_>>();
    let last = completion.steps.last();
    json!({
        "depth": last.map(|matched| matched.depth),
        "state": last.map(|matched| matched.state.to_string()),
        "bindings": all,
        "rules": null,
        "steps": steps,
    })
}

/// The notes of an undecided chain's cause: for each part whose match was left undecided
/// (`undecided`) and whose `requires` names a variable that neither its cell patterns bind nor an
/// earlier step binds (its imports), the note [`LoweredPattern::requires_only_note`] gives of
/// those variables, naming the part, in the order the parts are listed.
fn chain_notes(chain: &LoweredChain, undecided: &[(UndecidedReason, u64)]) -> String {
    let mut parts = Vec::new();
    for (reason, _) in undecided {
        let part = match *reason {
            UndecidedReason::State(_) => continue,
            UndecidedReason::Step { step, .. } => (step, false),
            UndecidedReason::Unless { step, .. } => (step, true),
        };
        if !parts.contains(&part) {
            parts.push(part);
        }
    }
    parts
        .into_iter()
        .filter_map(|(step, unless)| {
            let at = chain.steps.get(step.checked_sub(1)?)?;
            let (lowered, imports, name) = if unless {
                let unless = at.unless.as_ref()?;
                (
                    &unless.pattern,
                    &unless.imports,
                    format!("step {step}'s unless"),
                )
            } else {
                (&at.pattern, &at.imports, format!("step {step}"))
            };
            // An imported variable is bound by an earlier step and substituted before the match.
            let requires_only = lowered
                .requires_only
                .iter()
                .filter(|name| !imports.iter().any(|import| &import.name == *name))
                .cloned()
                .collect();
            let note = requires_only_note(&requires_only);
            (!note.is_empty()).then(|| format!("; {name}: {}", note.trim_start_matches("; ")))
        })
        .collect()
}

/// How the causes of a run's `unknown` name the run and what it found ([`run_cause`]).
#[derive(Clone, Copy)]
struct RunWords<'a> {
    /// The run, as a cause names it.
    run: &'a str,
    /// The lead of every cause that withholds a `no`.
    would: &'a str,
    /// What a run whose leaf ended where its system goes on did not explore to its ends.
    system: &'a str,
    /// The lead of the cause of a hit refused for an application left unevaluated.
    matched: &'a str,
    /// What the matcher left undecided.
    undecided: &'a str,
    /// The lead of the cause of a run that did not match.
    unmatched: &'a str,
    /// Added to the cause of a run the work bound cut.
    work: &'a str,
    /// A chain's cap of partial occurrences per path.
    cap: Option<usize>,
    /// What a cause says of a run its bound of polls cut ([`ChainWork::clause`]).
    poll: Option<&'a str>,
}

/// Whether the bound of polls cut `execution`: a leaf of it is `poll-bound` (k-rust: its last,
/// the state the run was expanding when the bound stopped it).
fn poll_cut(execution: &kink_native::execution::AdaptedExecution) -> bool {
    execution
        .leaves()
        .iter()
        .any(|leaf| leaf.halt == HaltClass::PollBound)
}

/// What a cause says of a stopped run that `[budget] baseline_max_polls`, `bound`, cut
/// ([`Searcher::run_stopped`]): the bound of a baseline result run, which the stopped run is. The
/// count is a function of the request and the definition, so the clause names no clock.
fn stopped_poll_clause(bound: u64) -> String {
    format!(
        "the stopped run reached its bound of polls, [budget] baseline_max_polls = {bound}, the \
         bound of a baseline result run of the program, which the stopped run is"
    )
}

/// The words of a single pattern's stopped run; [`Searcher::run_stopped`] sets `poll` where
/// `[budget] baseline_max_polls` is set.
const STOPPED_WORDS: RunWords<'static> = RunWords {
    run: "the stopped run",
    would: "the stopped run reached no state that matches, but a no is not given",
    system: "the truncated system",
    matched: "a state the stopped run reached matches",
    undecided: "the matcher left the verdict of some reached state undecided",
    unmatched: "the stopped run reports no state matches",
    work: "",
    cap: None,
    poll: None,
};

/// The words of a chain's run; [`Searcher::run_chain`] sets `system` and `cap`.
const CHAIN_WORDS: RunWords<'static> = RunWords {
    run: "the chain run",
    would: "the chain run completed the chain on no path, but a no is not given",
    system: "the truncated system",
    matched: "a path of the chain run completes the chain",
    undecided: "the chain's matcher left matches of its parts undecided",
    unmatched: "the chain run reports no chain matching",
    work: "; a run that matches a chain merges two states only where their paths' chain progress \
           agrees, so it can explore more states than the program's run without the chain under \
           the same bound: the work bound cut it, not the chain",
    cap: None,
    poll: None,
};

/// What a hit is read from, as a cause names it.
trait Reach {
    /// The diagnostics of the path up to it.
    fn diagnostics(&self) -> &[k_rust::backend::BackendDiagnosticOutput<Pattern>];
    /// The cause's subject.
    fn lead(&self, words: &RunWords<'_>) -> String;
}

impl Reach for MatchedState {
    fn diagnostics(&self) -> &[k_rust::backend::BackendDiagnosticOutput<Pattern>] {
        &self.diagnostics
    }

    fn lead(&self, words: &RunWords<'_>) -> String {
        format!(
            "the first state {} reached that matches (depth {})",
            words.run, self.depth
        )
    }
}

impl Reach for kink_native::execution::ChainCompletion {
    fn diagnostics(&self) -> &[k_rust::backend::BackendDiagnosticOutput<Pattern>] {
        &self.diagnostics
    }

    fn lead(&self, words: &RunWords<'_>) -> String {
        format!(
            "the first completion of the chain on a path of {} (its last step at depth {})",
            words.run,
            self.steps.last().map_or(0, |step| step.depth)
        )
    }
}

/// The note an undecided match's cause carries, given the run's undecided matches by reason and
/// count ([`run_cause`]).
type UndecidedNote<'a> = &'a dyn Fn(&[(UndecidedReason, u64)]) -> String;

/// The cause of a run's `unknown` (kink-campaign `MatchUnknown`), in the reader's words
/// (`words`), each naming its cause; `execution` is the run, when it has a result, and `note`
/// gives the note an undecided match's cause carries.
fn run_cause<R: Reach>(
    unknown: &MatchUnknown<R>,
    execution: Option<&kink_native::execution::AdaptedExecution>,
    budget: Budget,
    words: &RunWords<'_>,
    note: UndecidedNote<'_>,
) -> String {
    let name = unknown.name();
    let reach = |what: &str, reached: &R| format!("{} {what} ({name})", reached.lead(words));
    let would = words.would;
    match unknown {
        MatchUnknown::Clock => format!(
            "{} did not finish within time_ms = {}, so its states are not read \
             ({name}: the clock is no answer)",
            words.run, budget.time_ms
        ),
        MatchUnknown::StopConditionRefused(reason) => format!(
            "the stop's condition refused at an arrival or could not be asked ({reason}), so the \
             stop is not defined on this run, nor is the system it truncates ({name})"
        ),
        MatchUnknown::PassedStop(passed) => format!(
            "{} went on past a step of a stop rule that had another successor \
             ({name}: {}), so on that branch its states need not be states of the truncated \
             system, and neither a match nor its lack is an answer",
            words.run,
            passed
                .iter()
                .map(|stop| format!("{} at depth {}", stop.rule, stop.depth))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        MatchUnknown::DirtyReach(state) => reach(
            &format!(
                "rests on its path's diagnostics ({}), so the path may not exist",
                state
                    .diagnostics()
                    .iter()
                    .map(diagnostic_kind)
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            state,
        ),
        MatchUnknown::TermConjunction(state) => reach(
            "holds a term-level \\and, which denotes a configuration only where its sides are \
             equal, which kink does not decide",
            state,
        ),
        MatchUnknown::UndecidedReading { reach, reading } => format!(
            "{} would be a hit, but {} ({name})",
            reach.lead(words),
            undecided_reading_note(reading)
        ),
        MatchUnknown::UndecidedRefutation(reading) => format!(
            "the run found no match, but a refutation {} ({name})",
            undecided_reading_note(reading)
        ),
        MatchUnknown::UnevaluatedHook => {
            let hooks = execution
                .map(|execution| {
                    let facts = execution.facts();
                    facts
                        .unsupported_hooks
                        .iter()
                        .chain(&facts.allowance_refusals)
                        .map(|entry| entry.hook.clone())
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .collect::<Vec<_>>()
                        .join(", ")
                })
                .unwrap_or_default();
            format!(
                "{}, but the run left applications \
                 unevaluated ({UNSUPPORTED_HOOK}: {hooks}; a hook it does not evaluate, or a \
                 result its memory allowance refused), and a state holding one denotes a \
                 configuration only where the hook is defined at its arguments, which k-rust did \
                 not compute",
                words.matched
            )
        }
        MatchUnknown::UndecidedMatch(undecided) => format!(
            "{would}: {} ({name}: {}){}",
            words.undecided,
            undecided
                .iter()
                .map(|(reason, count)| match reason {
                    UndecidedReason::State(_) => format!("{} {count}", undecided_reason(*reason)),
                    UndecidedReason::Step { .. } | UndecidedReason::Unless { .. } => {
                        format!("{}: {count}", undecided_reason(*reason))
                    }
                })
                .collect::<Vec<_>>()
                .join(", "),
            note(undecided)
        ),
        MatchUnknown::ChainPartialCap(paths) => format!(
            "{would}: the chain's matcher evicted partial occurrences beyond its cap{} on \
             {paths} path(s) ({name}), so a completion may have been missed there",
            words
                .cap
                .map(|cap| format!(" of {cap} per path"))
                .unwrap_or_default()
        ),
        MatchUnknown::StopConditionUndecided(reason) => format!(
            "{would}: a path ended at an arrival at a stop where the condition was left \
             undecided (stop-undecided{}), which is no end of the truncated system ({name})",
            reason
                .as_deref()
                .map(|reason| format!(": {reason}"))
                .unwrap_or_default()
        ),
        MatchUnknown::Incomplete { halt, leaves } => {
            let first = match halt {
                HaltClass::DepthBound => format!("a path reached max_depth = {}", budget.max_depth),
                HaltClass::WorkBound => format!(
                    "the run reached baseline_max_work = {}",
                    budget
                        .baseline_max_work
                        .map_or_else(|| "unset".to_owned(), |work| work.to_string())
                ),
                HaltClass::PollBound => format!(
                    "a poll-bound leaf: {}",
                    words.poll.unwrap_or("the run reached its bound of polls")
                ),
                halt => format!("a {} leaf", crate::results::kebab(&format!("{halt:?}"))),
            };
            // The bound of polls ends the run, so its leaf is the last: where another leaf is
            // the first, the cause also names the cut.
            let polls = match (words.poll, execution) {
                (Some(clause), Some(execution))
                    if *halt != HaltClass::PollBound && poll_cut(execution) =>
                {
                    format!("; the run then ended at a poll-bound leaf: {clause}")
                }
                _ => String::new(),
            };
            let cut =
                matches!(halt, HaltClass::WorkBound | HaltClass::PollBound) || !polls.is_empty();
            format!(
                "{would}: the run did not explore {} to its ends ({name}: \
                 {leaves} leaf/leaves ended where the system goes on, the first: {first}{polls}){}",
                words.system,
                if cut { words.work } else { "" }
            )
        }
        MatchUnknown::DiagnosedLeaf { halt, leaves } => format!(
            "{would}: {leaves} leaf/leaves of the run carry a diagnostic of their path, the first a \
             {} leaf ({name}): a rule whose condition was left unsimplified, failed to simplify \
             or exhausted the simplification budget may have been left unapplied there, so the \
             leaf need not be an end of {}",
            crate::results::kebab(&format!("{halt:?}")),
            words.system
        ),
        MatchUnknown::ExecutionModeRefutation => format!(
            "{would}: the run's states were refuted in execution mode alone ({name}), where the \
             matcher may read a value the definition leaves open without the run recording it"
        ),
        MatchUnknown::Exclusion(exclusion) => exclusion_cause(*exclusion, would),
        MatchUnknown::Unwritable(why) => format!(
            "{}: a state its answer would be read from is not its KORE ({name}): {why}, so \
             neither a witness printed from that state nor a refutation resting on it is of the \
             run",
            words.run
        ),
        MatchUnknown::MatcherStackStop(stops) => format!(
            "{would}: the matcher stopped {stops} time(s) for lack of native stack ({name}), \
             which leaves its match undecided"
        ),
        MatchUnknown::UndecidedAnswers {
            run,
            feasibility,
            matcher,
        } => format!(
            "{would}: the run received {run}, its leaves' feasibility questions {feasibility} \
             and its matcher {matcher} undecided solver answer(s) ({name}: a query Z3 did not \
             decide within budget.smt_resource_limit and its retries, or by its \
             incompleteness), so a decision the answer rests on may rest on one"
        ),
        MatchUnknown::Unmatched => {
            format!("{} ({name}), so it answers nothing", words.unmatched)
        }
    }
}

/// The kind of a path diagnostic, as k-rust's wire `kind` spells it (kebab case of its variant).
fn diagnostic_kind(diagnostic: &k_rust::backend::BackendDiagnosticOutput<Pattern>) -> String {
    let debug = format!("{diagnostic:?}");
    let variant = debug
        .split(|c: char| !c.is_alphanumeric())
        .next()
        .unwrap_or_default();
    crate::results::kebab(variant)
}

/// The name of an undecided match's reason: k-rust's for a state's verdict; for a chain's
/// part, the part's, with k-rust's reason and the step.
fn undecided_reason(reason: UndecidedReason) -> String {
    let named = |reason: UndecidedMatchReasonOutput| {
        serde_json::to_value(reason)
            .ok()
            .and_then(|value| value.as_str().map(str::to_owned))
            .unwrap_or_else(|| format!("{reason:?}"))
    };
    match reason {
        UndecidedReason::State(inner) => named(inner),
        UndecidedReason::Step {
            step,
            reason: inner,
        }
        | UndecidedReason::Unless {
            step,
            reason: inner,
        } => {
            format!("{} at step {step} ({})", reason.name(), named(inner))
        }
    }
}

/// Run `body` under a watchdog that cancels it after `time`; whether the watchdog fired.
fn watchdog<T>(time: Duration, body: impl FnOnce() -> T) -> (T, bool) {
    let token = CancellationToken::new();
    let fired = Arc::new(AtomicBool::new(false));
    if time.is_zero() {
        fired.store(true, Ordering::Release);
        token.cancel();
    }
    let (done, finished) = mpsc::channel::<()>();
    let guard = {
        let token = token.clone();
        let fired = Arc::clone(&fired);
        thread::spawn(move || {
            if finished.recv_timeout(time) == Err(mpsc::RecvTimeoutError::Timeout) {
                fired.store(true, Ordering::Release);
                token.cancel();
            }
        })
    };
    let value = token.scope(body);
    drop(done);
    guard.join().expect("the watchdog thread does not panic");
    (value, fired.load(Ordering::Acquire))
}

/// The tag KORE JSON writes for the root of `pattern` (`App`, `And`, `DV`, ...), which names
/// its construct in a refusal.
fn kore_tag(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::String(_) => "String",
        Pattern::Variable(variable) => match variable.kind {
            k_rust::kore::ast::VariableKind::Element => "EVar",
            k_rust::kore::ast::VariableKind::Set => "SVar",
        },
        Pattern::Application { .. } => "App",
        Pattern::Top { .. } => "Top",
        Pattern::Bottom { .. } => "Bottom",
        Pattern::And { .. } => "And",
        Pattern::Or { .. } => "Or",
        Pattern::Not { .. } => "Not",
        Pattern::Next { .. } => "Next",
        Pattern::Implies { .. } => "Implies",
        Pattern::Iff { .. } => "Iff",
        Pattern::Rewrites { .. } => "Rewrites",
        Pattern::Exists { .. } => "Exists",
        Pattern::Forall { .. } => "Forall",
        Pattern::Mu { .. } => "Mu",
        Pattern::Nu { .. } => "Nu",
        Pattern::Ceil { .. } => "Ceil",
        Pattern::Floor { .. } => "Floor",
        Pattern::Equals { .. } => "Equals",
        Pattern::In { .. } => "In",
        Pattern::DomainValue { .. } => "DV",
        Pattern::AssociativeApplication {
            associativity: Associativity::Left,
            ..
        } => "LeftAssoc",
        Pattern::AssociativeApplication { .. } => "RightAssoc",
    }
}

/// The cause a hit is refused for when its state is not shown defined (module docs).
const UNDEFINED_STATE: &str = "undefined-state";

/// Runs the internalization of a matched state on a stack sized for its pattern:
/// `BackendDefinition::with_stack_for` itself in [`defined_state`] (its `Err` is a refused
/// stack). The unit tests' seam for a k-rust panic and a stack refusal, which no fixture
/// provokes (a refusal needs a state about a million levels deep, or a host that refuses to map
/// the segment).
type StackFor<'a> = &'a dyn Fn(
    &Pattern,
    &dyn Fn() -> Result<bool, String>,
) -> Result<Result<bool, String>, DefinitionError>;

/// Whether the term of a matched state (`state`) is defined: k-rust's `ground_defined` of the
/// state internalized on `definition`, the definition the search ran on (module docs).
/// `Err` says why the state is not shown defined, or why kink could not tell.
fn defined_state(definition: &BackendDefinition, state: &Pattern) -> Result<(), String> {
    defined_state_with(definition, state, &|pattern, work| {
        definition.with_stack_for(&[pattern], work)
    })
}

/// [`defined_state`] whose internalization runs under `stack_for` ([`StackFor`]). Only an
/// internalized term that k-rust shows `ground_defined` is `Ok`: a state that holds a term-level
/// `\and`, does not verify or internalize, a refused stack and a k-rust panic are each `Err` (the
/// answer is then unknown, never a hit).
fn defined_state_with(
    definition: &BackendDefinition,
    pattern: &Pattern,
    stack_for: StackFor<'_>,
) -> Result<(), String> {
    if holds_conjunction(pattern) {
        return Err(format!(
            "it holds a term-level \\and ({UNDEFINED_STATE}): a conjunction of different sides \
             denotes a configuration only where its sides are equal, which kink does not decide, \
             so the state may denote none"
        ));
    }
    let unknown = |why: String| format!("{why}, so its definedness is not known");
    // The internalized term is dropped inside the work, on the stack k-rust sizes for it.
    let work = || {
        stack_for(pattern, &|| {
            definition
                .verify_standalone_pattern(pattern, &[])
                .and_then(|admitted| admitted.internalize_term())
                // Asked under the decided readings, as kink's runs read (`ground_defined_in_scope`
                // in a default-mode request): `ground_defined` takes no reading, so it leaves owed
                // a definedness that rests on one (a `functional`-alone symbol's one value,
                // kk:t397's `functional-axiom`).
                .map(|term| {
                    kink_native::execution::under_decided_readings(definition, || {
                        definition.ground_defined_in_scope(&term)
                    })
                })
                .map_err(|e| format!("it does not internalize on the searched definition ({e})"))
                .and_then(|decided| {
                    decided.ok_or_else(|| {
                        "k-rust shows its definedness only under a reading that is not decided"
                            .to_owned()
                    })
                })
        })
    };
    let free = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work))
        .map_err(|_| unknown("k-rust panicked while internalizing it".to_owned()))?
        .map_err(|e| unknown(format!("k-rust provides no stack to internalize it ({e})")))?
        .map_err(unknown)?;
    if free {
        Ok(())
    } else {
        Err(format!(
            "k-rust does not show its term defined ({UNDEFINED_STATE}): it holds an application \
             of a function the definition does not declare total that no equation reduced (such \
             as `f(3)` for a function with an equation for `f(0)` only, or an application an \
             `anywhere` rule of its head still matches), or a map or set whose keys k-rust does \
             not show apart, so the state may denote no configuration"
        ))
    }
}

/// Whether `pattern` holds a term-level `\and`, at its root or below: k-rust's definedness walk
/// owes nothing for `\and(a, a)`, and `\and(a, b)` is empty when `a` and `b` differ, which kink
/// does not decide, so a state holding one is not shown defined (module docs). An associative application of `\and`
/// counts too. The walk keeps its pending nodes on k-rust's explicit stack.
fn holds_conjunction(pattern: &Pattern) -> bool {
    let mut found = false;
    k_rust::kore::walk::for_each_post_order(pattern, |node| {
        found |= match node {
            Pattern::And { .. } => true,
            Pattern::AssociativeApplication { symbol, .. } => symbol.name == "\\and",
            _ => false,
        };
    });
    found
}

/// The outcome of a search whose start the definition does not admit (`error`, the reason
/// admission gives; [`Searcher::start`]): no run of the program starts there, so the search has
/// nothing to explore, as a program that is not admitted has no run.
fn not_admitted(reason: &str) -> SearchOutcome {
    SearchOutcome::Failed(format!(
        "the program's start is not admitted (k-rust KompiledStart::admit): {reason}"
    ))
}

/// `outcome`, the answer of a run from a start whose content rests on `start`
/// ([`Searcher::start`]; the stopped and chain routes, [`Searcher::run_stopped`],
/// [`Searcher::run_chain`]), resting on those readings as a search's answer does (module docs,
/// "The start"): a hit and a `no` hold under every reading their computation took, the
/// start's included, so one no choice of KCore's registry takes makes either open, with the
/// cause a search gives ([`undecided_reading_note`]). A reach's readings, which the run's judge
/// reads (kink-campaign `MatchUnknown::UndecidedReading`), are those its path and match took and
/// not the start's (kink-native `MatchedState`), so without this a hit would stand on its start
/// unread; a `no` is open there already, since every leaf lists the start's readings (k-rust
/// records them, kink-native `start_reading_args`) and a leaf that lists an undecided one is no
/// end. Every other
/// outcome is no answer and keeps its own cause. Where every start reading is decided a `no`
/// stays as it is and a hit's witness lists the start's readings beside its reach's
/// ([`resting_on`]), since the hit holds under both.
fn run_rests_on_start(outcome: SearchOutcome, start: &[ReadingOutput]) -> SearchOutcome {
    let Some(reading) = undecided_reading(start) else {
        return match outcome {
            SearchOutcome::Hit(facts) => resting_on(facts, start),
            other => other,
        };
    };
    match outcome {
        SearchOutcome::Hit(facts) => SearchOutcome::Incomplete(format!(
            "the run reached a match (depth {}), but {}",
            facts["depth"],
            undecided_reading_note(reading)
        )),
        SearchOutcome::Complete { .. } => SearchOutcome::Incomplete(format!(
            "the run found no match, but {}",
            undecided_reading_note(reading)
        )),
        other => other,
    }
}

/// The search's outcome (module docs: what makes a match decided and an exploration complete);
/// `smt_unknowns` is the undecided solver answers the search received, which a completed
/// exploration carries.
/// `defined` decides whether a decided match's state is defined ([`defined_state`] on the
/// searcher's definition; the unit tests pass their own); `readings` says why the search's
/// `shortCircuitReadings` list keeps a completed exploration from being complete, or `None`
/// ([`readings_cause`] on the searcher's definition).
#[allow(clippy::too_many_arguments)]
fn outcome(
    result: Result<KorePatternSearchResponse, BackendError>,
    smt_unknowns: usize,
    fired: bool,
    budget: Budget,
    lowered: &LoweredPattern,
    rule_names: &BTreeMap<String, String>,
    defined: &dyn Fn(&Pattern) -> Result<(), String>,
    readings: &dyn Fn(Vec<ShortCircuitReadingOutput<Pattern>>) -> Option<String>,
) -> SearchOutcome {
    let clock = || {
        SearchOutcome::ClockStopped(format!(
            "the search did not finish within time_ms = {} (a search has no work budget at this \
             k-rust pin, so the clock bounds it)",
            budget.time_ms
        ))
    };
    let response = match result {
        Ok(response) => response,
        Err(_) if fired => return clock(),
        Err(error) if matches!(error.stop_cause(), Some(StopCause::Cancelled)) => return clock(),
        Err(error) => return SearchOutcome::Failed(format!("k-rust refused the search: {error}")),
    };
    // A token cancelled before the call returned can leave a state unsimplified (k-rust's
    // Execute promise excludes it), so nothing a cancelled search returned is an answer.
    if fired {
        return clock();
    }
    if response.initial_bottom {
        return SearchOutcome::Incomplete(
            "the initial state has no instance (k-rust's initial_bottom), so no run starts"
                .to_owned(),
        );
    }
    if let Some(found) = response.matches.first() {
        if let Some(why) = unevaluated(&response) {
            return SearchOutcome::Incomplete(format!(
                "the first matching state the search found (depth {}) is not shown to be a \
                 configuration: {why}; the search stops at its first match, so no other state was \
                 asked",
                found.state.depth
            ));
        }
        return match decided(found).and_then(|()| defined(&found.state.state)) {
            Ok(()) => resting_on(
                witness(found, lowered, rule_names),
                found.state.readings.iter().chain(&found.readings),
            ),
            Err(why) => SearchOutcome::Incomplete(format!(
                "the first matching state the search found (depth {}) is not a decided match: \
                 {why}; the search stops at its first match, so no other state was asked{}",
                found.state.depth,
                lowered.requires_only_note()
            )),
        };
    }
    if !response.incomplete.is_empty() {
        let cause = incomplete_cause(&response.incomplete, budget, lowered);
        // A cancelled entry is the clock's: without it the exploration could have completed.
        return if response
            .incomplete
            .iter()
            .any(|entry| matches!(entry, IncompleteSearchOutput::Cancelled { .. }))
        {
            SearchOutcome::ClockStopped(cause)
        } else {
            SearchOutcome::Incomplete(cause)
        };
    }
    // KINK-R4 review N2: an exploration that left a hook application unevaluated is not shown to
    // have explored the reachable configurations. Where the hook is undefined at its arguments
    // the step to that state has no successor, and where it is defined its value can let a rule
    // apply that the unevaluated application did not; k-rust computed neither. So no `no` rests
    // on it, whether or not the program's separate baseline run met the same hook.
    if let Some(why) = unevaluated(&response) {
        return SearchOutcome::Incomplete(format!(
            "the exploration found no match, but its states are not shown to be the reachable \
             configurations: {why}, nor which successors the hook's value would give"
        ));
    }
    // A `no` is of the states' values; a state whose KORE is not its writing ([`unwritable`])
    // is not shown by that KORE, so no `no` rests on a response holding one. Here every state
    // the response carries is a match or an incomplete entry's, both answered above, so this
    // refuses only a state a later wire carries elsewhere.
    if let Some(why) = unwritable_in(&response) {
        return SearchOutcome::Incomplete(format!(
            "the exploration found no match, but {why}, and that state's value may match"
        ));
    }
    // kink27 R3-CENSUS-RUNLEVEL (gap G1): k-rust's classes are judged per run, not by the census.
    // A search lists every class value it took, on any branch, a vanished candidate and the
    // pattern's matching included, and only a search whose list is empty has the same results and
    // end in every model of the definition (compat "Marks in executions"). So no `no` rests on a
    // search that read one: another model of the value may reach the pattern. A hit is unchanged:
    // a decided match carries no diagnostic, so no mark is on its own path, and it matches there in
    // every such model.
    if let Some(hooks) = chosen_values(&response) {
        return SearchOutcome::Incomplete(format!(
            "the exploration found no match, but the search read values the definition leaves \
             open ({IMPLEMENTATION_CHOSEN_VALUE}: {hooks}), so another model of the definition \
             may reach the pattern"
        ));
    }
    // A hit is unchanged by the list (module docs): a decided match is one model's reached
    // configuration, and the claim is existential.
    if let Some(why) = readings(response.short_circuit_readings) {
        return SearchOutcome::Incomplete(format!(
            "the exploration found no match, but {why}, so a backend that skips that operand may \
             reach the pattern"
        ));
    }
    // A `no` holds under the readings the search took (its `readings`, every path's and the work
    // that decided no further result exists), so only where each is decided.
    if let Some(reading) = undecided_reading(&response.readings) {
        return SearchOutcome::Incomplete(format!(
            "the exploration found no match, but {}",
            undecided_reading_note(reading)
        ));
    }
    SearchOutcome::Complete { smt_unknowns }
}

/// The outcome of a search of depth 0 from `end`, an end of a baseline run, for the match of
/// `lowered` against `end` alone ([`Searcher::match_end`]). It reads the response by the rules of
/// [`outcome`], with three differences that follow from asking of one state rather than of the
/// states a run reaches:
/// - a decided match is a hit without the definedness check of a reached state: `end` is an end
///   of a comparable baseline run, which that run showed is data, so it is a configuration;
/// - the depth bound leaves no state unasked: the question is of `end`, the state at depth 0,
///   which the search matches before the bound stops it from expanding `end` (an end under
///   `[stop]` can have successors), so a `DepthBound` entry is no incompleteness here, unless
///   it carries an open point (`open`): the entry then says the term its state reached rests on
///   a point the search took no reading of (kk:t400-ctor-functional's count, which a strict
///   search asks of the term a depth-bound state reports), so that state is not shown to be the
///   configurations the term writes, and the entry leaves the match undecided ([`open_cause`]);
/// - where `left_out` names variables standing for content `end` does not state, a match is a hit
///   only where it holds of every content: no condition (the match constrains no such variable),
///   and the state matched is `end` itself, not an instance of it, so it fixes none of them; and
///   a search with no match is complete only where `refutable` says the pattern matches each such
///   variable by an unconstrained variable of its own, since elsewhere a match failure may be at
///   such a variable, which says nothing of the content it stands for.
#[allow(clippy::too_many_arguments)]
fn end_outcome(
    result: Result<KorePatternSearchResponse, BackendError>,
    smt_unknowns: usize,
    fired: bool,
    budget: Budget,
    lowered: &LoweredPattern,
    end: &Pattern,
    (left_out, refutable): (&BTreeSet<String>, bool),
    readings: &dyn Fn(Vec<ShortCircuitReadingOutput<Pattern>>) -> Option<String>,
) -> SearchOutcome {
    let clock = || {
        SearchOutcome::ClockStopped(format!(
            "matching the end did not finish within time_ms = {}",
            budget.time_ms
        ))
    };
    let response = match result {
        Ok(response) => response,
        Err(_) if fired => return clock(),
        Err(error) if matches!(error.stop_cause(), Some(StopCause::Cancelled)) => return clock(),
        Err(error) => {
            return SearchOutcome::Failed(format!("k-rust refused to match the end: {error}"));
        }
    };
    if fired {
        return clock();
    }
    if response.initial_bottom {
        return SearchOutcome::Incomplete(
            "the end has no instance (k-rust's initial_bottom)".to_owned(),
        );
    }
    let unevaluated = unevaluated(&response);
    let free = |pattern: &Pattern| {
        pattern
            .free_variables()
            .into_iter()
            .map(|variable| variable.name)
            .collect::<BTreeSet<_>>()
    };
    let mut undecided = None;
    for found in &response.matches {
        let checked = decided(found)
            .and_then(|()| unevaluated.clone().map_or(Ok(()), Err))
            .and_then(|()| {
                if left_out.is_empty()
                    || (found.state.depth == 0 && free(&found.state.state) == free(end))
                {
                    Ok(())
                } else {
                    Err(
                        "it matches an instance of the end, which fixes the content of a cell \
                         the end leaves out"
                            .to_owned(),
                    )
                }
            });
        match checked {
            Ok(()) => {
                return resting_on(
                    witness(found, lowered, &BTreeMap::new()),
                    found.state.readings.iter().chain(&found.readings),
                );
            }
            Err(why) => {
                undecided.get_or_insert(why);
            }
        }
    }
    if let Some(why) = undecided {
        return SearchOutcome::Incomplete(format!(
            "the end matches the pattern only by a match that is not decided: {why}{}",
            lowered.requires_only_note()
        ));
    }
    let incomplete = response
        .incomplete
        .iter()
        .filter(|entry| !matches!(entry, IncompleteSearchOutput::DepthBound { open: None, .. }))
        .cloned()
        .collect::<Vec<_>>();
    if !incomplete.is_empty() {
        let cause = incomplete_cause(&incomplete, budget, lowered).replacen(
            "the exploration did not complete",
            "matching the end was not decided",
            1,
        );
        return if incomplete
            .iter()
            .any(|entry| matches!(entry, IncompleteSearchOutput::Cancelled { .. }))
        {
            SearchOutcome::ClockStopped(cause)
        } else {
            SearchOutcome::Incomplete(cause)
        };
    }
    // The `DepthBound` entry left out above (one with no open point) holds the end as k-rust
    // holds it; where its KORE is
    // not its writing ([`unwritable`]), the end's value is not the one written, and it may match.
    if let Some(why) = unwritable_in(&response) {
        return SearchOutcome::Incomplete(format!(
            "no match of the end, but {why}, and the end's value may match"
        ));
    }
    if let Some(why) = unevaluated {
        return SearchOutcome::Incomplete(format!(
            "no match of the end, but the end is not shown to be a configuration: {why}"
        ));
    }
    if let Some(hooks) = chosen_values(&response) {
        return SearchOutcome::Incomplete(format!(
            "no match of the end, but matching it read values the definition leaves open \
             ({IMPLEMENTATION_CHOSEN_VALUE}: {hooks}), so in another model of the definition the \
             end may match"
        ));
    }
    if let Some(why) = readings(response.short_circuit_readings) {
        return SearchOutcome::Incomplete(format!(
            "no match of the end, but {why}, so under a backend that skips that operand the end \
             may match"
        ));
    }
    if let Some(reading) = undecided_reading(&response.readings) {
        return SearchOutcome::Incomplete(format!(
            "no match of the end, but {}",
            undecided_reading_note(reading)
        ));
    }
    if !left_out.is_empty() && !refutable {
        return SearchOutcome::Incomplete(
            "no match of the end, but the end leaves out the content of cells the second slot \
             does not compare, which the pattern states, and it may fail to match only there"
                .to_owned(),
        );
    }
    SearchOutcome::Complete { smt_unknowns }
}

/// The cause a `no` is refused for when the search read an operand a short-circuiting backend
/// may skip.
const SHORT_CIRCUIT_READING: &str = "short-circuit-reading";

/// Why a search's `shortCircuitReadings` list (`readings`; `listed`: whether the searching
/// backend lists them, its `short_circuit_readings` capability; `ground`: whether the search
/// started from a state without free variables) keeps its completed exploration from a `no` on
/// the definition whose exclusions are `exclusions`, or `None`: the list is judged as
/// kink-campaign judges a run's (kink-native `DefinitionExclusions::short_circuit_excludes`, and
/// for an initial state that applies a reading-dependent function, which `state` tells and is
/// asked only when the list leaves the question open, `DefinitionExclusions::state_exclusion`),
/// so the search is excluded exactly where a run of it would be.
fn readings_cause(
    exclusions: &DefinitionExclusions,
    readings: Vec<ShortCircuitReadingOutput<Pattern>>,
    listed: bool,
    ground: bool,
    state: &dyn Fn() -> bool,
) -> Option<String> {
    let facts = RunFacts {
        short_circuit_readings: listed.then_some(readings),
        ground,
        ..RunFacts::default()
    };
    let (counting, of_state) = if exclusions.short_circuit_excludes(&facts) {
        (exclusions.counting_short_circuit_readings(&facts), false)
    } else {
        let counting = exclusions.state_short_circuit_readings(&facts);
        if (listed && counting.is_empty()) || !state() {
            return None;
        }
        (counting, true)
    };
    let counting = counting.into_iter().cloned().collect::<Vec<_>>();
    let flagged = if of_state {
        "the program's initial state applies a function or operator whose value depends on the \
         short-circuit reading"
    } else {
        "the definition's short-circuit analysis flags a rule"
    };
    Some(if counting.is_empty() {
        format!(
            "{flagged} and the backend lists no short-circuit readings ({SHORT_CIRCUIT_READING}), \
             so kink cannot tell whether the search read an operand a short-circuiting backend \
             may skip"
        )
    } else if of_state {
        format!(
            "{flagged}, and the search read the definedness of an operand a short-circuiting \
             backend may skip ({SHORT_CIRCUIT_READING}: {})",
            crate::exclusion::readings_text(&counting)
        )
    } else {
        format!(
            "the search read the definedness of an operand a short-circuiting backend may skip \
             ({SHORT_CIRCUIT_READING}: {})",
            crate::exclusion::readings_text(&counting)
        )
    })
}

/// The cause a `no` is refused for when the search read a value the definition leaves open.
const IMPLEMENTATION_CHOSEN_VALUE: &str = "implementation-chosen-value";

/// The hooks of the search response's `implementationChosenValues` list, each with its class, or
/// `None` when the list is empty.
fn chosen_values(response: &KorePatternSearchResponse) -> Option<String> {
    let marks = response
        .implementation_chosen_values
        .iter()
        .map(|mark| format!("{} ({})", mark.hook, mark.class))
        .collect::<BTreeSet<_>>();
    (!marks.is_empty()).then(|| marks.into_iter().collect::<Vec<_>>().join(", "))
}

/// The cause a hit is refused for when the search left a hook application unevaluated.
const UNSUPPORTED_HOOK: &str = "unsupported-hook";

/// Whether `pattern` is built from applications, domain values and element variables alone
/// ([`Searcher::overlap`]): such a pattern denotes at most one value under each valuation of its
/// variables, and is undefined wherever one of its subterms is.
fn is_term(pattern: &Pattern) -> bool {
    let mut pending = vec![pattern];
    // Invariant: every pattern visited and not in `pending` is an application, a domain value or
    // an element variable.
    while let Some(node) = pending.pop() {
        match node {
            Pattern::Application { arguments, .. }
            | Pattern::AssociativeApplication { arguments, .. } => pending.extend(arguments),
            Pattern::DomainValue { .. } => {}
            Pattern::Variable(variable)
                if variable.kind == k_rust::kore::ast::VariableKind::Element => {}
            _ => return false,
        }
    }
    true
}

/// Why the search's states are not shown to be configurations because k-rust left a hook
/// application unevaluated, or `None` (module docs, KINK-HOOKED-VP-QUERY-HIT): the response's
/// `unsupportedHooks` (a hook k-rust does not evaluate) and `allowanceRefusals` (a `Bytes` result
/// the memory allowance refused) lists. Such an application stays in the state as written, and
/// `ground_defined` counts an irreducible application of a `value-production` symbol as a value
/// from its declaration alone, hooked or not; but where the hook is undefined at its arguments the
/// state denotes no configuration and the step to it has no successor, which k-rust did not
/// compute. No path diagnostic records it, and the lists are the search's as a whole, so any entry
/// refuses the hit (a fail-closed loss when the entry is on another branch) and makes a completed
/// exploration incomplete (review N2).
fn unevaluated(response: &KorePatternSearchResponse) -> Option<String> {
    let hooks = response
        .unsupported_hooks
        .iter()
        .chain(&response.allowance_refusals)
        .map(|entry| entry.hook.clone())
        .collect::<BTreeSet<_>>();
    (!hooks.is_empty()).then(|| {
        format!(
            "k-rust left applications of {} unevaluated in the search ({UNSUPPORTED_HOOK}: a hook \
             it does not evaluate, or a result its memory allowance refused), and a state holding \
             one denotes a configuration only where the hook is defined at its arguments, which \
             k-rust did not compute",
            hooks.into_iter().collect::<Vec<_>>().join(", ")
        )
    })
}

/// Why `state`'s KORE is not the state, or `None`: k-rust's `unwritable` mark
/// ([`SearchStateOutput::unwritable`]) says the state holds a collection value whose writing
/// needs a role of its sort that no symbol of the signature plays, since a symbol plays a role
/// only by the role's hook (the mark's entry, kk:t794-collection-sort-keys). The KORE writes that
/// value with the plain symbol the sort's key names for the role, which states another value, so
/// the term is a wrong writing: a match read from it, a witness printed from it and a value
/// compared with it are all of that other value. A state without the mark is its KORE.
/// The words are kink-native's [`unwritable_reason`], which an execute state's mark is read by.
fn unwritable(state: &SearchStateOutput<Pattern>) -> Option<String> {
    state
        .unwritable
        .as_ref()
        .map(kink_native::execution::unwritable_reason)
}

/// Why some state `response` carries is not its KORE ([`unwritable`]), the first in the order the
/// response lists them (its matches, then its incomplete entries), or `None`.
fn unwritable_in(response: &KorePatternSearchResponse) -> Option<String> {
    use IncompleteSearchOutput as I;
    let incomplete = response.incomplete.iter().flat_map(|entry| match entry {
        I::DepthBound { state, .. }
        | I::Indeterminate { state, .. }
        | I::Cancelled { state }
        | I::Simplification { state, .. }
        | I::Match { state, .. }
        | I::PlacementBound { state, .. }
        | I::Smt { state, .. } => std::slice::from_ref(state),
        I::BreadthBound { states, .. } => states.as_slice(),
        I::ResultBound => &[],
    });
    response
        .matches
        .iter()
        .map(|found| &found.state)
        .chain(incomplete)
        .find_map(unwritable)
}

/// Why a match is not a decided hit, or `Ok`. A state whose KORE is not its writing
/// ([`unwritable`]) is refused before anything reads that KORE: its definedness, its free
/// variables and the witness kink records would all be of another value.
fn decided(found: &SearchMatchOutput<Pattern>) -> Result<(), String> {
    if let Some(why) = unwritable(&found.state) {
        return Err(why);
    }
    if !found.constraints.is_empty() {
        return Err("it holds under a condition k-rust did not decide".to_owned());
    }
    if let Some(reading) =
        undecided_reading(&found.state.readings).or_else(|| undecided_reading(&found.readings))
    {
        return Err(undecided_reading_note(reading));
    }
    if kink_native::execution::any_bearing(&found.diagnostics) {
        return Err("matching it emitted a backend diagnostic".to_owned());
    }
    if kink_native::execution::any_bearing(&found.state.diagnostics) {
        return Err(
            "its path emitted a backend diagnostic (the state may not be the normal form, a \
             condition on the path was left undecided, or a hook was refused)"
                .to_owned(),
        );
    }
    let state = &found.state.state;
    if !matches!(state, Pattern::Application { .. }) {
        return Err(format!(
            "the state is a {} pattern, not a configuration without predicates",
            kore_tag(state)
        ));
    }
    Ok(())
}

/// Why an answer does not rest on `reading`, a reading no choice of KCore's registry takes
/// (kink-native `reading_decided`): what follows from it is an answer under a reading that is
/// not decided, a kore.k mutant's, not the definition's, so it is open.
fn undecided_reading_note(reading: &ReadingOutput) -> String {
    format!(
        "it rests on the reading `{}` of `{}`, which no choice of KCore's registry takes, so it \
         is open",
        reading.reading, reading.parameter
    )
}

/// Whether the KORE variable `name` is one k-rust's pattern compiler minted, by the compiler's
/// own record ([`LoweredPattern::minted`]), never by its spelling: a variable the author wrote is
/// the author's whatever its name. A witness's bindings leave such a variable out, and a chain
/// does not share it between its parts ([`chain`]): each part's minted variables are its own.
pub(crate) fn generated(lowered: &LoweredPattern, name: &str) -> bool {
    lowered.minted.contains(name)
}

/// A hit's witness as facts (module docs): `{depth, state, bindings, rules}`, the state and each
/// binding's variable and value as whole KORE text, which the cache record keeps and `--verify`
/// compares, and to which a hit adds the readings it rests on ([`resting_on`]);
/// [`rendered_witness`] prints it for the reader.
fn witness(
    found: &SearchMatchOutput<Pattern>,
    lowered: &LoweredPattern,
    rule_names: &BTreeMap<String, String>,
) -> Value {
    let state = &found.state;
    let bindings = found
        .bindings
        .iter()
        .filter(|binding| {
            !matches!(&binding.variable, Pattern::Variable(variable)
                if generated(lowered, &variable.name))
        })
        .map(|binding| {
            json!({
                "variable": binding.variable.to_string(),
                "value": binding.value.to_string(),
            })
        })
        .collect::<Vec<_>>();
    let rules = state
        .trace
        .iter()
        .filter(|entry| entry.kind == "rewrite")
        .map(|entry| {
            let name = entry.label.as_deref().unwrap_or_else(|| {
                rule_names
                    .get(&entry.unique_id)
                    .map_or(entry.unique_id.as_str(), String::as_str)
            });
            json!(name)
        })
        .collect::<Vec<_>>();
    json!({
        "depth": state.depth,
        "state": state.state.to_string(),
        "bindings": bindings,
        "rules": rules,
    })
}

/// `facts`, the witness of a hit that rests on `taken` (module docs, "A witness"): its `readings`
/// lists the ids (`<entry>#<reading>`, kink-native `reading_id`) of the readings it already
/// lists and of `taken`, sorted by id and each once, and is left out where both are empty, so
/// the witness of a hit that took no reading keeps its bytes. Each reading of a hit is decided
/// (every route gates a hit on that), so a registry row holds it and it has an id; one without
/// (a result not of this build's backend) leaves no hit with part of its readings listed, but
/// the `error` it names.
fn resting_on<'a>(
    mut facts: Value,
    taken: impl IntoIterator<Item = &'a ReadingOutput>,
) -> SearchOutcome {
    let mut ids = facts
        .get("readings")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    for reading in taken {
        match reading_id(reading) {
            Ok(id) => ids.insert(id),
            Err(error) => return SearchOutcome::Failed(format!("a hit's witness: {error}")),
        };
    }
    if !ids.is_empty() {
        facts["readings"] = json!(ids);
    }
    SearchOutcome::Hit(facts)
}

/// A hit's witness for the reader (module docs), derived from its facts `facts` (the form a
/// search gives and the cache record keeps, [`witness`]) when a document is written, so a cached
/// hit is printed as a live one is: `{depth, state, bindings, rules, rendering, note, readings?}`,
/// `readings` the facts' as they are ([`with_readings_of`]), the state
/// listed by its cells and each binding printed (`crate::evidence`, "A query witness"), the cells
/// `lowered` names printed in full. A KORE text of the facts that does not parse (a forged
/// record) is shown as KORE, cut at [`VALUE_CAP`], with the parser's error.
pub fn rendered_witness(facts: &Value, lowered: &LoweredPattern, reader: &EndReader) -> Value {
    let named = reader.named_cells(&lowered.target, &|name| generated(lowered, name));
    with_readings_of(
        facts,
        json!({
            "depth": facts["depth"],
            "state": rendered_state(&facts["state"], &named, reader),
            "bindings": rendered_bindings(&facts["bindings"], reader),
            "rules": facts["rules"],
            "rendering": "k",
            "note": if facts["rules"].is_null() { STOPPED_WITNESS_NOTE } else { SEARCH_WITNESS_NOTE },
        }),
    )
}

/// `rendered`, a witness printed for the reader, with the `readings` of its facts `facts` as they
/// are, where the facts list some ([`resting_on`]): ids are printed as kept.
fn with_readings_of(facts: &Value, mut rendered: Value) -> Value {
    if let Some(readings) = facts.get("readings") {
        rendered["readings"] = readings.clone();
    }
    rendered
}

/// A chain's witness for the reader (module docs), derived from its facts `facts`
/// ([`chain_witness`]) as [`rendered_witness`] derives a single pattern's: `{depth, state,
/// bindings, rules, rendering, note, steps, readings?}`, each step `{step, depth, state, bindings,
/// rendering}`. Each step's state is printed with the cells that step of `chain` names in full,
/// and the top level, the last step's state, with the cells the last step names.
pub fn rendered_chain_witness(facts: &Value, chain: &LoweredChain, reader: &EndReader) -> Value {
    let named = |step: Option<&LoweredStep>| {
        step.map(|step| {
            reader.named_cells(&step.pattern.target, &|name| generated(&step.pattern, name))
        })
        .unwrap_or_default()
    };
    let steps = match &facts["steps"] {
        Value::Array(steps) => Value::Array(
            steps
                .iter()
                .map(|step| {
                    let lowered = step["step"]
                        .as_u64()
                        .and_then(|number| usize::try_from(number).ok()?.checked_sub(1))
                        .and_then(|index| chain.steps.get(index));
                    json!({
                        "step": step["step"],
                        "depth": step["depth"],
                        "state": rendered_state(&step["state"], &named(lowered), reader),
                        "bindings": rendered_bindings(&step["bindings"], reader),
                        "rendering": "k",
                    })
                })
                .collect(),
        ),
        other => other.clone(),
    };
    with_readings_of(
        facts,
        json!({
            "depth": facts["depth"],
            "state": rendered_state(&facts["state"], &named(chain.steps.last()), reader),
            "bindings": rendered_bindings(&facts["bindings"], reader),
            "rules": facts["rules"],
            "rendering": "k",
            "note": CHAIN_WITNESS_NOTE,
            "steps": steps,
        }),
    )
}

/// A witness's KORE text `text` parsed, or, where it does not parse (a forged record), the text
/// as KORE cut at [`VALUE_CAP`] with the parser's error.
pub(crate) fn parsed_witness_text(text: &Value) -> Result<Pattern, Value> {
    let text = text.as_str().unwrap_or_default();
    parse_pattern(text).map_err(|error| {
        json!({
            "text": text.chars().take(VALUE_CAP).collect::<String>(),
            "rendering": "kore",
            "truncated": text.chars().count() > VALUE_CAP,
            "note": format!("the witness's KORE text does not parse: {error}"),
        })
    })
}

/// A witness's state, its KORE text `text`, listed by its cells, those in `named` in full.
fn rendered_state(text: &Value, named: &BTreeSet<String>, reader: &EndReader) -> Value {
    parsed_witness_text(text).map_or_else(
        |unreadable| json!({ "unreadable": unreadable }),
        |state| reader.witness_state(&state, named),
    )
}

/// A witness's bindings `bindings` printed, each variable by its name; `{absent: reason}` as it
/// is.
pub(crate) fn rendered_bindings(bindings: &Value, reader: &EndReader) -> Value {
    match bindings {
        Value::Array(bindings) => Value::Array(
            bindings
                .iter()
                .map(|binding| {
                    json!({
                        "variable": variable_name(&binding["variable"]),
                        "value": parsed_witness_text(&binding["value"])
                            .map_or_else(|unreadable| unreadable, |value| reader.witness_value(&value)),
                    })
                })
                .collect(),
        ),
        absent => absent.clone(),
    }
}

/// The name the author wrote for a binding's variable, its KORE text `variable`
/// (`VarN:SortInt{}` is `N`, a set variable keeps its `@`); the text itself where it is no
/// variable whose name decodes.
fn variable_name(variable: &Value) -> Value {
    let text = variable.as_str().unwrap_or_default();
    let name = parse_pattern(text).ok().and_then(|pattern| match &pattern {
        Pattern::Variable(variable) => {
            let (kind, decoded) = k_rust::kast::identifier::decode_variable(&variable.name);
            decoded.ok().map(|name| match kind {
                k_rust::kore::ast::VariableKind::Set => format!("@{name}"),
                k_rust::kore::ast::VariableKind::Element => name,
            })
        }
        _ => None,
    });
    json!(name.unwrap_or_else(|| text.to_owned()))
}

/// The cause of an incomplete exploration, from k-rust's incomplete entries.
fn incomplete_cause(
    incomplete: &[IncompleteSearchOutput<Pattern>],
    budget: Budget,
    lowered: &LoweredPattern,
) -> String {
    use IncompleteSearchOutput as I;
    let mut kinds = BTreeSet::new();
    for entry in incomplete {
        kinds.insert(match entry {
            I::DepthBound { open: None, .. } => {
                format!("a path reached max_depth = {}", budget.max_depth)
            }
            I::DepthBound {
                open: Some(open), ..
            } => format!("a depth-bound state open at {}", open_cause(open)),
            I::BreadthBound { open, .. } if open.is_empty() => {
                "the frontier exceeded the breadth bound".to_owned()
            }
            I::BreadthBound { open, .. } => format!(
                "the frontier exceeded the breadth bound, frontier states open at {}",
                open.iter()
                    .map(|(_, reason)| open_cause(reason))
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            I::Cancelled { .. } => format!(
                "the search did not finish within time_ms = {}",
                budget.time_ms
            ),
            I::Indeterminate {
                reason:
                    SearchFailureOutput::OpenPoint {
                        parameter,
                        parameters,
                        points_kind,
                        ..
                    },
                ..
            }
            | I::Simplification {
                error:
                    SearchFailureOutput::OpenPoint {
                        parameter,
                        parameters,
                        points_kind,
                        ..
                    },
                ..
            } => format!(
                "a step depending on {}, taking no reading of it (open-point)",
                kink_native::execution::open_point_names(
                    parameter.as_ref(),
                    parameters.as_ref(),
                    *points_kind,
                )
            ),
            I::Indeterminate { .. } => "a step k-rust could not decide (indeterminate)".to_owned(),
            I::Simplification {
                error: SearchFailureOutput::StackExhausted,
                ..
            } => "a state's simplification stopped for lack of native stack (stack-exhausted)"
                .to_owned(),
            I::Simplification { .. } => "a state's simplification failed".to_owned(),
            I::Match { .. } => format!(
                "a state's match against the pattern was left undecided{}",
                lowered.requires_only_note()
            ),
            I::PlacementBound { bound, .. } => format!(
                "a state's match against the pattern placed a list pattern's items on the \
                 state's list and stopped at its bound of {bound} placements tried \
                 (placement-bound)"
            ),
            I::Smt { .. } => format!(
                "a solver query failed or was undecided{}",
                lowered.requires_only_note()
            ),
            I::ResultBound => "the search stopped at its result bound".to_owned(),
        });
    }
    format!(
        "the exploration did not complete: {}",
        kinds.into_iter().collect::<Vec<_>>().join("; ")
    )
}

/// The open point a bound's state rests on, in plain words: the `open` of a `DepthBound` or
/// `BreadthBound` entry, the point at which a strict search stopped the claim that the state is
/// the configurations its term writes (k-rust's ruling a8: that claim rests on
/// kk:t400-ctor-functional's count the state's path owes, and the entry stays the user's bound,
/// carrying the point). Such a state is neither shown reached as written nor shown not to be, so
/// nothing kink answers rests on it as decided.
/// The words are kink-native's `open_point_cause`, which an execution leaf's open point is read
/// by.
fn open_cause(open: &SearchFailureOutput<Pattern>) -> String {
    kink_native::execution::open_point_cause(open)
}

#[cfg(test)]
mod tests {
    //! The outcome of hand-built k-rust search responses (F-18 fix 1): what makes a match a
    //! decided hit and an exploration complete, one condition at a time.
    use super::*;
    use k_rust::backend::CollectionRoleOutput;

    /// The name a refused state's cause carries (kink-native `unwritable_reason`).
    const UNWRITABLE: &str = "unwritable";
    use k_rust::{
        backend::{
            BackendDiagnosticOutput, BudgetSubjectOutput, ChosenValueOutput, ObservedInOutput,
            ReadingOutcomeOutput, ResultModalityOutput, SearchStateOutput, UNWRITABLE_ENTRY,
            UnevaluatedHookOutput, UnwritableOutput,
        },
        kore::{codec::from_value, parser::parse_pattern},
    };
    use std::cell::Cell;

    fn kore(text: &str) -> Pattern {
        parse_pattern(text).unwrap()
    }

    fn lowered() -> LoweredPattern {
        LoweredPattern {
            target: kore(r"\top{SortInt{}}()"),
            generated: BTreeSet::new(),
            minted: BTreeSet::new(),
            split: BTreeSet::new(),
            digest: payload_digest(PATTERN_DOMAIN, b"test"),
            requires_only: BTreeSet::new(),
        }
    }

    /// A configuration term without predicates.
    fn configuration() -> Pattern {
        kore("Lbl'-LT-'k'-GT-'{}()")
    }

    /// A search state at `depth`, without diagnostics, trace or observations.
    fn reached(state: Pattern, depth: u64) -> SearchStateOutput<Pattern> {
        SearchStateOutput {
            state,
            diagnostics: Vec::new(),
            readings: Vec::new(),
            depth,
            trace: Vec::new(),
            branch: Vec::new(),
            observations: Vec::new(),
            unwritable: None,
        }
    }

    /// A decided match at depth 2: no condition, no diagnostic, a term state.
    fn decided_match() -> SearchMatchOutput<Pattern> {
        SearchMatchOutput {
            bindings: Vec::new(),
            constraints: Vec::new(),
            state: reached(configuration(), 2),
            diagnostics: Vec::new(),
            readings: Vec::new(),
        }
    }

    fn response(
        matches: Vec<SearchMatchOutput<Pattern>>,
        incomplete: Vec<IncompleteSearchOutput<Pattern>>,
    ) -> KorePatternSearchResponse {
        KorePatternSearchResponse {
            schema_version: BACKEND_SCHEMA_VERSION,
            modality: ResultModalityOutput::StateSet,
            matches,
            effects: Vec::new(),
            incomplete,
            initial_bottom: false,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: Vec::new(),
            readings: Vec::new(),
            picks: Vec::new(),
        }
    }

    fn run(
        response: KorePatternSearchResponse,
        defined: &dyn Fn(&Pattern) -> Result<(), String>,
    ) -> SearchOutcome {
        outcome(
            Ok(response),
            0,
            false,
            Budget::default(),
            &lowered(),
            &BTreeMap::new(),
            defined,
            &|_| None,
        )
    }

    fn always(_: &Pattern) -> Result<(), String> {
        Ok(())
    }

    #[track_caller]
    fn incomplete(outcome: &SearchOutcome, cause: &str) {
        match outcome {
            SearchOutcome::Incomplete(why)
            | SearchOutcome::ClockStopped(why)
            | SearchOutcome::WorkCut(why) => {
                assert!(why.contains(cause), "{why}");
            }
            other => panic!("expected an unknown with {cause:?}, got {other:?}"),
        }
    }

    /// A search from an admitted start passes the readings its content rests on (module docs
    /// "The start"), and k-rust's response rests every answer on them: in default mode on each
    /// match's path and on the search's own list, so a decided one leaves a hit and a `no` as
    /// they are, and one no registry choice takes makes both open, as the search's own reading
    /// would; where k-rust takes no reading of the start it stops there, at
    /// `open(start-counter)`, and the answer is open, naming the point.
    #[test]
    fn every_answer_rests_on_the_readings_of_its_start() {
        let reading = |parameter: &str, reading: &str| ReadingOutput {
            parameter: parameter.to_owned(),
            reading: reading.to_owned(),
        };
        let decided = reading("start-counter", "initializer-value");
        let open = reading("start-counter", "counter-unstated");
        // The response k-rust gives of a search whose start rests on `start`.
        let resting = |found: Vec<SearchMatchOutput<Pattern>>, start: &ReadingOutput| {
            let mut response = response(found, vec![]);
            response.readings = vec![start.clone()];
            for found in &mut response.matches {
                found.state.readings = vec![start.clone()];
            }
            response
        };
        assert!(matches!(
            run(resting(vec![decided_match()], &decided), &always),
            SearchOutcome::Hit(_)
        ));
        assert_eq!(
            run(resting(vec![], &decided), &always),
            SearchOutcome::Complete { smt_unknowns: 0 }
        );
        incomplete(
            &run(resting(vec![decided_match()], &open), &always),
            "counter-unstated",
        );
        incomplete(&run(resting(vec![], &open), &always), "counter-unstated");
        let stopped = IncompleteSearchOutput::Simplification {
            state: reached(configuration(), 0),
            error: SearchFailureOutput::OpenPoint {
                parameter: Some("start-counter".into()),
                parameters: None,
                points_kind: None,
                rule: None,
                term: None,
                at: None,
            },
        };
        incomplete(
            &run(response(vec![], vec![stopped]), &always),
            "a step depending on start-counter, taking no reading of it (open-point)",
        );
    }

    /// A stopped or chain run's answer rests on the readings of its start as a search's does
    /// (`run_rests_on_start`): a decided one leaves a `no` as it is and a hit (either route's
    /// witness) a hit whose witness lists it, no start reading leaves the hit's bytes as they
    /// are, one no registry choice takes makes both open, never a hit or a `no`, and an outcome
    /// that is no answer keeps its own cause.
    #[test]
    fn every_run_answer_rests_on_the_readings_of_its_start() {
        let reading = |parameter: &str, reading: &str| ReadingOutput {
            parameter: parameter.to_owned(),
            reading: reading.to_owned(),
        };
        let decided = [reading("start-counter", "initializer-value")];
        let open = [
            reading("start-counter", "initializer-value"),
            reading("start-counter", "counter-unstated"),
        ];
        let stopped = json!({"depth": 3, "state": "s", "bindings": [], "rules": null});
        let chain = json!({
            "depth": 5,
            "state": "s",
            "bindings": [],
            "rules": null,
            "steps": [{"step": 1, "depth": 5, "state": "s", "bindings": []}],
        });
        let complete = SearchOutcome::Complete { smt_unknowns: 0 };
        for witness in [&stopped, &chain] {
            let hit = SearchOutcome::Hit(witness.clone());
            let mut listed = witness.clone();
            listed["readings"] = json!(["kk:t439-kompiled-start#initializer-value"]);
            assert_eq!(
                run_rests_on_start(hit.clone(), &decided),
                SearchOutcome::Hit(listed)
            );
            assert_eq!(run_rests_on_start(hit.clone(), &[]), hit);
            let opened = run_rests_on_start(hit, &open);
            incomplete(&opened, "counter-unstated");
            incomplete(&opened, &format!("depth {}", witness["depth"]));
        }
        assert_eq!(run_rests_on_start(complete.clone(), &decided), complete);
        incomplete(&run_rests_on_start(complete, &open), "counter-unstated");
        for other in [
            SearchOutcome::Incomplete("a cut".to_owned()),
            SearchOutcome::ClockStopped("a clock".to_owned()),
            SearchOutcome::WorkCut("a bound".to_owned()),
            SearchOutcome::Failed("a refusal".to_owned()),
        ] {
            assert_eq!(run_rests_on_start(other.clone(), &open), other);
        }
    }

    #[test]
    fn a_decided_match_on_a_defined_state_is_a_hit() {
        let asked = Cell::new(0);
        let outcome = run(response(vec![decided_match()], vec![]), &|state| {
            asked.set(asked.get() + 1);
            assert_eq!(*state, configuration());
            Ok(())
        });
        assert!(
            matches!(&outcome, SearchOutcome::Hit(w) if w["depth"] == 2),
            "{outcome:?}"
        );
        assert_eq!(asked.get(), 1, "the state's definedness is asked once");
    }

    /// A hit's witness keeps the state and the bindings as whole KORE text (its facts) and names
    /// the path's rewrite steps by label, else by the rule name kink knows for the id, else by
    /// the id; a binding of a generated variable is left out.
    #[test]
    fn a_hit_witness_prints_the_state_bindings_and_rules() {
        use k_rust::backend::{BindingOutput, TraceEntry};
        let mut found = decided_match();
        found.bindings = vec![
            BindingOutput {
                variable: kore("VarN:SortInt{}"),
                value: kore(r#"\dv{SortInt{}}("3")"#),
            },
            BindingOutput {
                variable: kore("VarHidden:SortInt{}"),
                value: kore(r#"\dv{SortInt{}}("4")"#),
            },
        ];
        let entry = |kind: &str, label: Option<&str>, id: &str| TraceEntry {
            depth: 0,
            kind: kind.to_owned(),
            label: label.map(str::to_owned),
            unique_id: id.to_owned(),
        };
        found.state.trace = vec![
            entry("rewrite", Some("M.labelled"), "a"),
            entry("simplification", None, "s"),
            entry("rewrite", None, "b"),
            entry("rewrite", None, "c"),
        ];
        let names = BTreeMap::from([("b".to_owned(), "lib.rs:7".to_owned())]);
        let mut lowered = lowered();
        lowered.generated.insert("VarHidden".to_owned());
        lowered.minted.insert("VarHidden".to_owned());
        let outcome = outcome(
            Ok(response(vec![found], vec![])),
            0,
            false,
            Budget::default(),
            &lowered,
            &names,
            &always,
            &|_| None,
        );
        let SearchOutcome::Hit(witness) = outcome else {
            panic!("a hit: {outcome:?}");
        };
        assert_eq!(witness["depth"], 2);
        assert_eq!(witness["state"], json!("Lbl'-LT-'k'-GT-'{}()"));
        assert_eq!(
            witness["bindings"],
            json!([{"variable": "VarN:SortInt{}", "value": r#"\dv{SortInt{}}("3")"#}])
        );
        assert_eq!(witness["rules"], json!(["M.labelled", "lib.rs:7", "c"]));
        assert_eq!(witness.get("rendering"), None, "facts carry no rendering");
    }

    /// FB-53: a pattern that does not parse and writes a tag naming no cell of the configuration
    /// names it and the configuration's cells; a known tag, a closing tag of a known cell and a
    /// `<` that opens no tag name nothing.
    #[test]
    fn an_unknown_cell_tag_is_named_with_the_declared_cells() {
        let cells = ["k".to_owned(), "regs".to_owned()];
        assert_eq!(
            unknown_cells("<IF> 5 </IF> <k> X <Int 3 </k> <JP>", &cells).as_deref(),
            Some(
                "the pattern names <IF>, <JP>, which are no cells of the configuration; the \
                 configuration declares: <k>, <regs>"
            )
        );
        assert_eq!(
            unknown_cells("</IF>", &cells).as_deref(),
            Some(
                "the pattern names <IF>, which is no cell of the configuration; the configuration \
                 declares: <k>, <regs>"
            )
        );
        assert_eq!(
            unknown_cells("<k> 1 +* </k> <regs> R </regs>", &cells),
            None
        );
    }

    /// FB-51: the rendered witness names the author's variables by name, keeps depth and rules,
    /// says it is printed (`rendering`), and shows a forged KORE text that does not parse as
    /// KORE with the parser's error rather than refusing the document.
    #[test]
    fn a_rendered_witness_prints_its_facts() {
        let k = "Lbl'-LT-'k'-GT-'";
        let reader = EndReader::with_symbols(
            &[k],
            &[k],
            [
                "Lbl'Unds'Map'Unds'",
                "Lbl'UndsPipe'-'-GT-Unds'",
                "Lbl'Stop'Map",
            ],
            ["Lbl'Unds'List'Unds'", "LblListItem", "Lbl'Stop'List"],
        );
        let facts = json!({
            "depth": 2,
            "state": "Lbl'-LT-'k'-GT-'{}(\\dv{SortInt{}}(\"1\"))",
            "bindings": [{"variable": "VarN:SortInt{}", "value": "not kore ("}],
            "rules": ["M.labelled"],
        });
        let rendered = rendered_witness(&facts, &lowered(), &reader);
        assert_eq!(rendered.get("readings"), None, "{rendered:#}");
        let mut resting = facts.clone();
        resting["readings"] = json!(["kk:t439-kompiled-start#initializer-value"]);
        assert_eq!(
            rendered_witness(&resting, &lowered(), &reader)["readings"],
            resting["readings"]
        );
        assert_eq!(rendered["depth"], 2);
        assert_eq!(rendered["rules"], json!(["M.labelled"]));
        assert_eq!(rendered["rendering"], "k");
        assert_eq!(rendered["note"], SEARCH_WITNESS_NOTE);
        assert_eq!(rendered["bindings"][0]["variable"], "N");
        let value = &rendered["bindings"][0]["value"];
        assert_eq!(value["rendering"], "kore", "{rendered:#}");
        assert!(
            value["note"].as_str().unwrap().contains("does not parse"),
            "{rendered:#}"
        );
        let cells = rendered["state"]["cells"].as_array().unwrap();
        assert_eq!(cells.len(), 1, "{rendered:#}");
        assert_eq!(cells[0]["path"], json!(["<k>"]));
        let absent = json!({"absent": "why"});
        let stopped = rendered_witness(
            &json!({"depth": 0, "state": "Lbl'-LT-'k'-GT-'{}()", "bindings": absent, "rules": null}),
            &lowered(),
            &reader,
        );
        assert_eq!(stopped["bindings"], absent);
        assert_eq!(stopped["note"], STOPPED_WITNESS_NOTE);
    }

    /// A hit's witness lists the decided readings the hit rests on, by id, sorted by id and each
    /// once, and leaves `readings` out where it took none, so such a witness keeps its bytes: on
    /// the search route the matched state's (its path's and its start's, k-rust records both) and the match's
    /// own; on the stopped and chain routes the reach's or the completion's and the start's.
    #[test]
    fn a_hit_witness_lists_the_readings_it_rests_on() {
        let reading = |parameter: &str, reading: &str| ReadingOutput {
            parameter: parameter.to_owned(),
            reading: reading.to_owned(),
        };
        // Sorted as readings, `hookless-token-literal` comes first; by id, kk:t439 does.
        let token = reading("hookless-token-literal", "distinct-elements");
        let counter = reading("start-counter", "initializer-value");
        let both = json!([
            "kk:t439-kompiled-start#initializer-value",
            "kk:t440-hookless-token-dv#distinct-elements",
        ]);
        let hit = |outcome: SearchOutcome| match outcome {
            SearchOutcome::Hit(facts) => facts,
            other => panic!("not a hit: {other:?}"),
        };

        // The search route.
        let bare = hit(run(response(vec![decided_match()], vec![]), &always));
        assert_eq!(bare.get("readings"), None, "{bare:#}");
        assert_eq!(
            bare,
            witness(&decided_match(), &lowered(), &BTreeMap::new()),
            "a hit that took no reading keeps its witness's bytes"
        );
        let mut found = decided_match();
        found.state.readings = vec![token.clone()];
        found.readings = vec![counter.clone(), token.clone()];
        let facts = hit(run(response(vec![found], vec![]), &always));
        assert_eq!(facts["readings"], both, "{facts:#}");
        let mut matched_only = decided_match();
        matched_only.readings = vec![token.clone()];
        let facts = hit(run(response(vec![matched_only], vec![]), &always));
        assert_eq!(
            facts["readings"],
            json!(["kk:t440-hookless-token-dv#distinct-elements"])
        );
        // A matched state whose path took a reading and whose start rests on another, as k-rust
        // gives it from a request that passes the start's (sorted as readings, each once).
        let mut started = decided_match();
        started.state.readings = vec![token.clone(), counter.clone()];
        let mut resting = response(vec![started], vec![]);
        resting.readings = vec![token.clone(), counter.clone()];
        assert_eq!(hit(run(resting, &always))["readings"], both);

        // The stopped and chain routes: the reach's, or the completion's, then the start's.
        let stopped = json!({"depth": 3, "state": "s", "bindings": [], "rules": null});
        let chain = json!({
            "depth": 5,
            "state": "s",
            "bindings": [],
            "rules": null,
            "steps": [{"step": 1, "depth": 5, "state": "s", "bindings": []}],
        });
        for facts in [&stopped, &chain] {
            let reached = resting_on(facts.clone(), std::slice::from_ref(&token));
            let started = hit(run_rests_on_start(
                reached,
                &[counter.clone(), token.clone()],
            ));
            assert_eq!(started["readings"], both, "{started:#}");
            let start_only = hit(run_rests_on_start(
                resting_on(facts.clone(), &[]),
                std::slice::from_ref(&counter),
            ));
            assert_eq!(
                start_only["readings"],
                json!(["kk:t439-kompiled-start#initializer-value"])
            );
            let none = hit(run_rests_on_start(resting_on(facts.clone(), &[]), &[]));
            assert_eq!(&none, facts, "no reading leaves the witness's bytes");
        }
    }

    #[test]
    fn a_match_on_a_state_not_shown_defined_is_not_a_hit() {
        let outcome = run(response(vec![decided_match()], vec![]), &|_| {
            Err(format!(
                "k-rust does not show its term defined ({UNDEFINED_STATE})"
            ))
        });
        incomplete(&outcome, UNDEFINED_STATE);
        incomplete(&outcome, "is not a decided match");
    }

    #[test]
    fn a_conditional_or_diagnosed_match_is_not_a_hit() {
        let diagnostic = || BackendDiagnosticOutput::SimplificationBudgetExhausted {
            limit: 3,
            subject: BudgetSubjectOutput::Predicates,
        };
        let mut constrained = decided_match();
        constrained.constraints = vec![kore(r"\top{SortBool{}}()")];
        let mut diagnosed = decided_match();
        diagnosed.diagnostics = vec![diagnostic()];
        let mut path = decided_match();
        path.state.diagnostics = vec![diagnostic()];
        let mut predicate = decided_match();
        predicate.state.state = kore(
            r"\and{SortGeneratedTopCell{}}(Lbl'-LT-'k'-GT-'{}(), \top{SortGeneratedTopCell{}}())",
        );
        for (found, cause) in [
            (constrained, "under a condition k-rust did not decide"),
            (diagnosed, "matching it emitted a backend diagnostic"),
            (path, "its path emitted a backend diagnostic"),
            (predicate, "the state is a And pattern"),
        ] {
            // The definedness check is not what refuses these.
            incomplete(&run(response(vec![found], vec![]), &always), cause);
        }
    }

    /// KINK-HOOKED-VP-QUERY-HIT (final review S2): a match beside a hook application k-rust
    /// left unevaluated is not a hit, whatever list names it, and a completed exploration beside
    /// one gives no `no` (review N2). Before the fix both matches were hits and both explorations
    /// `Complete`.
    #[test]
    fn a_match_beside_an_unevaluated_hook_is_not_a_hit() {
        let record = || UnevaluatedHookOutput {
            hook: "FOO.bar".into(),
            reason: "unsupported".into(),
            resource_bound: false,
            observed_in: ObservedInOutput::Run,
        };
        let lists: [fn(&mut KorePatternSearchResponse) -> &mut Vec<UnevaluatedHookOutput>; 2] = [
            |response| &mut response.unsupported_hooks,
            |response| &mut response.allowance_refusals,
        ];
        for list in lists {
            let mut hooked = response(vec![decided_match()], vec![]);
            list(&mut hooked).push(record());
            let outcome = run(hooked, &always);
            incomplete(&outcome, UNSUPPORTED_HOOK);
            incomplete(&outcome, "FOO.bar");
            // Review N2: a completed exploration beside such a hook is not complete either, so it
            // gives no `no` whatever the program's baseline run met (before: `Complete`).
            let mut complete = response(vec![], vec![]);
            list(&mut complete).push(record());
            let outcome = run(complete, &always);
            incomplete(&outcome, UNSUPPORTED_HOOK);
            incomplete(&outcome, "FOO.bar");
        }
        assert_eq!(
            run(response(vec![], vec![]), &always),
            SearchOutcome::Complete { smt_unknowns: 0 }
        );
    }

    /// SEARCHUNWRIT: a state k-rust marks `unwritable` is not its KORE (kk:t794: the KORE writes
    /// a value no symbol of the signature can write with a plain symbol that states another
    /// value), so a match of it is no hit on either route even where its printed term would
    /// match, and an end the response holds so marked gives no `no`, since its value may match.
    /// The same responses without the mark keep their hit and their `no`.
    #[test]
    fn a_state_whose_kore_is_not_its_writing_gives_no_answer() {
        let mark = || UnwritableOutput {
            sort: "SortMap{}".into(),
            role: CollectionRoleOutput::Unit,
            entry: UNWRITABLE_ENTRY.into(),
        };
        let marked = |mut state: SearchStateOutput<Pattern>| {
            state.unwritable = Some(mark());
            state
        };
        let mut found = decided_match();
        found.state = marked(found.state);
        let end_run = |response: KorePatternSearchResponse| {
            end_outcome(
                Ok(response),
                0,
                false,
                Budget::default(),
                &lowered(),
                &configuration(),
                (&BTreeSet::new(), true),
                &|_| None,
            )
        };
        // The search route: the first match is refused, naming the mark and its entry.
        let outcome = run(response(vec![found.clone()], vec![]), &always);
        incomplete(&outcome, UNWRITABLE);
        incomplete(&outcome, UNWRITABLE_ENTRY);
        incomplete(&outcome, "SortMap{}");
        assert!(matches!(
            run(response(vec![decided_match()], vec![]), &always),
            SearchOutcome::Hit(_)
        ));
        // The end route: a marked match is refused, and the end k-rust holds marked at the
        // depth bound leaves the `no` open.
        incomplete(&end_run(response(vec![found], vec![])), UNWRITABLE);
        assert!(matches!(
            end_run(response(vec![decided_match()], vec![])),
            SearchOutcome::Hit(_)
        ));
        let bound = |state| IncompleteSearchOutput::DepthBound { state, open: None };
        let outcome = end_run(response(
            vec![],
            vec![bound(marked(reached(configuration(), 0)))],
        ));
        incomplete(&outcome, UNWRITABLE);
        incomplete(&outcome, "the end's value may match");
        assert_eq!(
            end_run(response(vec![], vec![bound(reached(configuration(), 0))])),
            SearchOutcome::Complete { smt_unknowns: 0 }
        );
        // Every state a response carries is read for the mark, a breadth bound's frontier
        // included.
        let frontier = IncompleteSearchOutput::BreadthBound {
            open: Vec::new(),
            states: vec![
                reached(configuration(), 1),
                marked(reached(configuration(), 1)),
            ],
        };
        assert!(unwritable_in(&response(vec![], vec![frontier])).is_some());
        assert!(unwritable_in(&response(vec![decided_match()], vec![])).is_none());
    }

    /// kink27 R3-CENSUS-RUNLEVEL (gap G1): a completed exploration whose response lists a value
    /// the definition leaves open gives no `no`, since another model of that value may reach the
    /// pattern; a decided match is still a hit, as a match without a mark on its own path matches
    /// on that path in every such model. Before the fix the exploration was `Complete`.
    #[test]
    fn a_search_that_read_an_open_value_gives_no_no() {
        let mark = || {
            vec![ChosenValueOutput {
                hook: "MAP.keys_list".into(),
                class: "order".into(),
                row: None,
            }]
        };
        let mut complete = response(vec![], vec![]);
        complete.implementation_chosen_values = mark();
        let outcome = run(complete, &always);
        incomplete(&outcome, IMPLEMENTATION_CHOSEN_VALUE);
        incomplete(&outcome, "MAP.keys_list");
        let mut matched = response(vec![decided_match()], vec![]);
        matched.implementation_chosen_values = mark();
        assert!(
            matches!(run(matched, &always), SearchOutcome::Hit(_)),
            "a decided match is a hit"
        );
        // An empty list is no mark.
        assert_eq!(
            run(response(vec![], vec![]), &always),
            SearchOutcome::Complete { smt_unknowns: 0 }
        );
    }

    #[test]
    fn an_initial_state_without_instance_gives_no_answer() {
        let mut bottom = response(vec![], vec![]);
        bottom.initial_bottom = true;
        incomplete(&run(bottom, &always), "initial_bottom");
        // Even beside a match (k-rust gives none then), it is not a hit.
        let mut both = response(vec![decided_match()], vec![]);
        both.initial_bottom = true;
        incomplete(&run(both, &always), "initial_bottom");
    }

    /// KINK-query-no-z3: a completed exploration carries the undecided solver answers the search
    /// received, which [`judge`] reads; an incomplete one and a hit are what they are without it.
    #[test]
    fn a_complete_exploration_carries_the_searchs_undecided_answers() {
        let counted = |response, smt_unknowns| {
            outcome(
                Ok(response),
                smt_unknowns,
                false,
                Budget::default(),
                &lowered(),
                &BTreeMap::new(),
                &always,
                &|_| None,
            )
        };
        assert_eq!(
            counted(response(vec![], vec![]), 3),
            SearchOutcome::Complete { smt_unknowns: 3 }
        );
        assert!(matches!(
            counted(response(vec![decided_match()], vec![]), 3),
            SearchOutcome::Hit(_)
        ));
        incomplete(
            &counted(
                response(
                    vec![],
                    vec![IncompleteSearchOutput::DepthBound {
                        state: reached(configuration(), 3),
                        open: None,
                    }],
                ),
                3,
            ),
            "max_depth",
        );
    }

    /// An exploration is complete only when its incomplete list is empty; each entry names its
    /// cause, a simplification that stopped for lack of stack apart from one that failed
    /// otherwise.
    #[test]
    fn a_complete_exploration_has_no_incomplete_entry() {
        assert_eq!(
            run(response(vec![], vec![]), &always),
            SearchOutcome::Complete { smt_unknowns: 0 }
        );
        incomplete(
            &run(
                response(
                    vec![],
                    vec![IncompleteSearchOutput::DepthBound {
                        state: reached(configuration(), 3),
                        open: None,
                    }],
                ),
                &always,
            ),
            "max_depth",
        );
        let simplification = |error| IncompleteSearchOutput::Simplification {
            state: reached(configuration(), 1),
            error,
        };
        incomplete(
            &run(
                response(
                    vec![],
                    vec![simplification(SearchFailureOutput::StackExhausted)],
                ),
                &always,
            ),
            "stopped for lack of native stack (stack-exhausted)",
        );
        let failed = run(
            response(
                vec![],
                vec![simplification(SearchFailureOutput::ConflictingResults {
                    rules: vec!["r".into()],
                })],
            ),
            &always,
        );
        incomplete(&failed, "a state's simplification failed");
        assert!(
            !matches!(&failed, SearchOutcome::Incomplete(why) if why.contains("stack-exhausted")),
            "{failed:?}"
        );
        // A strict search that stopped at an open point, at a step or in a state's
        // simplification, names the parameter it took no reading of.
        let open = || SearchFailureOutput::OpenPoint {
            parameter: Some("mint-literal-out-of-range".into()),
            parameters: None,
            points_kind: None,
            rule: None,
            term: None,
            at: None,
        };
        for entry in [
            IncompleteSearchOutput::Indeterminate {
                state: reached(configuration(), 1),
                reason: open(),
            },
            simplification(open()),
        ] {
            incomplete(
                &run(response(vec![], vec![entry]), &always),
                "a step depending on mint-literal-out-of-range, taking no reading of it \
                 (open-point)",
            );
        }
    }

    /// e1's T400-END: a strict search's depth-bound entry carries the open point the claim of
    /// its state's term stopped at (`open`, kk:t400-ctor-functional's count; ruling a8: a strict
    /// answer is open on t400), and a breadth bound lists its frontier's. Matching the end, where
    /// a depth-bound entry without one is the end itself and no incompleteness, an entry with one
    /// leaves the match undecided, naming the point; both routes name it beside the bound.
    #[test]
    fn a_bound_state_open_at_a_point_names_it_and_decides_nothing() {
        let open = || SearchFailureOutput::OpenPoint {
            parameter: Some("constructor-term-value-count".into()),
            parameters: None,
            points_kind: None,
            rule: Some("rule-id".into()),
            term: None,
            at: Some(k_rust::backend::OpenPointAtOutput::End),
        };
        const NAMED: &str = "constructor-term-value-count, taking no reading of it (open-point)";
        let end_run = |matches, entries| {
            end_outcome(
                Ok(response(matches, entries)),
                0,
                false,
                Budget::default(),
                &lowered(),
                &configuration(),
                (&BTreeSet::new(), true),
                &|_| None,
            )
        };
        let depth = |open| IncompleteSearchOutput::DepthBound {
            state: reached(configuration(), 0),
            open,
        };
        // Without an open point the end route reads the entry as the end itself: complete.
        assert_eq!(
            end_run(vec![], vec![depth(None)]),
            SearchOutcome::Complete { smt_unknowns: 0 }
        );
        // With one, the `no` is undecided, and the cause names the point.
        let outcome = end_run(vec![], vec![depth(Some(open()))]);
        incomplete(&outcome, "matching the end was not decided");
        incomplete(&outcome, &format!("a depth-bound state open at {NAMED}"));
        // The search route names it beside the bound.
        incomplete(
            &run(response(vec![], vec![depth(Some(open()))]), &always),
            &format!("a depth-bound state open at {NAMED}"),
        );
        incomplete(
            &run(response(vec![], vec![depth(None)]), &always),
            "a path reached max_depth",
        );
        // A breadth bound names its frontier's open points, each distinct one once.
        let breadth = |open| IncompleteSearchOutput::BreadthBound {
            states: vec![reached(configuration(), 1), reached(configuration(), 1)],
            open,
        };
        let outcome = run(
            response(vec![], vec![breadth(vec![(0, open()), (1, open())])]),
            &always,
        );
        incomplete(
            &outcome,
            &format!("the frontier exceeded the breadth bound, frontier states open at {NAMED}"),
        );
        assert!(
            !matches!(&outcome, SearchOutcome::Incomplete(why) if why.matches(NAMED).count() > 1),
            "{outcome:?}"
        );
        let outcome = run(response(vec![], vec![breadth(Vec::new())]), &always);
        incomplete(&outcome, "the frontier exceeded the breadth bound");
        assert!(
            !matches!(&outcome, SearchOutcome::Incomplete(why) if why.contains("open at")),
            "{outcome:?}"
        );
        // The end route reads a breadth bound as incomplete, open points named.
        incomplete(
            &end_run(vec![], vec![breadth(vec![(1, open())])]),
            &format!("frontier states open at {NAMED}"),
        );
    }

    #[test]
    fn a_fired_watchdog_leaves_no_answer() {
        let fired = outcome(
            Ok(response(vec![decided_match()], vec![])),
            0,
            true,
            Budget::default(),
            &lowered(),
            &BTreeMap::new(),
            &always,
            &|_| None,
        );
        incomplete(&fired, "time_ms");
        // The clock's stop is stated as such, not read from the cause's words.
        assert!(matches!(fired, SearchOutcome::ClockStopped(_)), "{fired:?}");
    }

    /// CF-03: a completed exploration of a definition whose short-circuit analysis flags a rule
    /// gives a `no` exactly when the search's `shortCircuitReadings` list holds no entry that
    /// counts, as kink-campaign judges a run's list: an entry of a flagged rule's work, or of no
    /// rule's, keeps it incomplete with the entry named (rule, operator, outcome, operand); an
    /// entry of an unflagged rule's work on a ground search does not; a backend that lists no
    /// readings gives none; a definition the analysis clears ignores the list, unless the
    /// program's initial state applies a reading-dependent function, whose search is judged by
    /// the same entries on every definition; and a decided match is a hit whatever the list
    /// holds.
    #[test]
    fn a_search_that_read_a_skipped_operand_gives_no_no() {
        let flagged = DefinitionExclusions {
            short_circuit_rules: std::iter::once("at".to_owned()).collect(),
            short_circuit_results: vec!["at".to_owned()],
            ..DefinitionExclusions::default()
        };
        let clear = DefinitionExclusions::default();
        let entry = |rule: Option<&str>| ShortCircuitReadingOutput {
            operator: Some("BOOL.andThen".into()),
            outcome: ReadingOutcomeOutput::Undefined,
            head: Some("Lbl'Unds-GT-'Int'Unds'".into()),
            operand: kore("VarX:SortBool{}"),
            written: None,
            open_atom: None,
            rewrite_rule_id: rule.map(str::to_owned),
            rewrite_rule_label: rule.map(|rule| format!("M.{rule}")),
            rewrite_rule_origin: None,
            observed_in: ObservedInOutput::Run,
        };
        let judged_with = |exclusions: &DefinitionExclusions,
                           list: Vec<ShortCircuitReadingOutput<Pattern>>,
                           listed: bool,
                           ground: bool,
                           state: bool,
                           matches| {
            let mut response = response(matches, vec![]);
            response.short_circuit_readings = list;
            outcome(
                Ok(response),
                0,
                false,
                Budget::default(),
                &lowered(),
                &BTreeMap::new(),
                &always,
                &|readings| readings_cause(exclusions, readings, listed, ground, &|| state),
            )
        };
        let judged = |exclusions: &DefinitionExclusions, list, listed, ground, matches| {
            judged_with(exclusions, list, listed, ground, false, matches)
        };
        let counted = judged(&flagged, vec![entry(Some("at"))], true, true, vec![]);
        incomplete(&counted, SHORT_CIRCUIT_READING);
        incomplete(&counted, "the work of rule M.at");
        incomplete(
            &counted,
            "the operand of BOOL.andThen after its deciding one",
        );
        incomplete(&counted, "undefined");
        incomplete(
            &judged(&flagged, vec![entry(None)], true, true, vec![]),
            "work of no rule",
        );
        assert_eq!(
            judged(&flagged, vec![entry(Some("other"))], true, true, vec![]),
            SearchOutcome::Complete { smt_unknowns: 0 },
            "an unflagged rule's entry on a ground search counts not"
        );
        incomplete(
            &judged(&flagged, vec![entry(Some("other"))], true, false, vec![]),
            "the work of rule M.other",
        );
        assert_eq!(
            judged(&flagged, vec![], true, true, vec![]),
            SearchOutcome::Complete { smt_unknowns: 0 },
            "an empty list on a backend that lists readings"
        );
        incomplete(
            &judged(&flagged, vec![], false, true, vec![]),
            "lists no short-circuit readings",
        );
        assert_eq!(
            judged(&clear, vec![entry(None)], true, true, vec![]),
            SearchOutcome::Complete { smt_unknowns: 0 },
            "a definition the analysis clears does not read the list"
        );
        assert!(matches!(
            judged(
                &flagged,
                vec![entry(Some("at"))],
                true,
                true,
                vec![decided_match()]
            ),
            SearchOutcome::Hit(_)
        ));
        // An initial state that applies a reading-dependent function is judged by the same
        // entries, whatever the analysis flags elsewhere.
        let of_state = judged_with(&clear, vec![entry(None)], true, true, true, vec![]);
        incomplete(&of_state, "the program's initial state applies");
        incomplete(&of_state, "work of no rule");
        for exclusions in [&clear, &flagged] {
            assert_eq!(
                judged_with(exclusions, vec![], true, true, true, vec![]),
                SearchOutcome::Complete { smt_unknowns: 0 },
                "a state whose search lists nothing is judged"
            );
            assert_eq!(
                judged_with(
                    exclusions,
                    vec![entry(Some("other"))],
                    true,
                    true,
                    true,
                    vec![]
                ),
                SearchOutcome::Complete { smt_unknowns: 0 },
                "an unflagged rule's entry on a ground search counts not against the state"
            );
            incomplete(
                &judged_with(exclusions, vec![], false, true, true, vec![]),
                "lists no short-circuit readings",
            );
        }
    }

    /// A state's KORE JSON envelope, which the tests below edit.
    fn json_of(pattern: &Pattern) -> Value {
        kore_json::to_value(pattern).unwrap()
    }

    /// The pattern of a KORE JSON term, in its envelope or not.
    fn pattern_of(value: &Value) -> Pattern {
        let envelope = if value.get("format").is_some() {
            value.clone()
        } else {
            json!({"format": "KORE", "version": 1, "term": value})
        };
        from_value(&envelope).unwrap()
    }

    /// The KORE term of a state's JSON, without its envelope.
    fn term(value: &Value) -> &Value {
        value.get("term").unwrap_or(value)
    }

    /// calc's searcher and the state its search for `<k> 3 </k>` reached from `add` (a real
    /// defined configuration), given to `body` on a thread with the command's stack.
    fn on_calc(body: impl FnOnce(&Searcher, Pattern) + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
            .spawn(move || {
                let dir = kink_patch::repo::kink_root().join("testdata/flow/calc");
                let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                let (_, admitted) = crate::admit::admit_spec(&manifest);
                let (spec, mut inputs) = admitted.expect("calc is admitted");
                let main = &manifest.spec.main_module;
                let mut searcher = Searcher::new(&spec, main, manifest.budget).unwrap();
                let lowered = Lowering::new(&spec, main)
                    .unwrap()
                    .lower("<k> 3 </k>", searcher.definition())
                    .unwrap();
                let program = manifest.programs.iter().find(|p| p.id == "add").unwrap();
                let mut inputs = inputs.session(&spec);
                let case = inputs.read(program).unwrap();
                let test = inputs.test_case(program, &case).unwrap();
                let mut response = searcher
                    .backend
                    .search_pattern_kore(SearchPatternRequest {
                        state: test.initial_state.clone(),
                        pattern: lowered.target.clone(),
                        module_name: None,
                        search_type: SearchTypeArg::All,
                        max_depth: Some(manifest.budget.max_depth),
                        max_breadth: None,
                        max_results: Some(1),
                        max_simplification_iterations: SIMPLIFICATION_ITERATIONS,
                        reading_mode: kink_native::execution::READING_MODE,
                        readings: Vec::new(),
                        start_readings: Vec::new(),
                        schema_version: BACKEND_SCHEMA_VERSION,
                    })
                    .unwrap();
                let state = response.matches.swap_remove(0).state.state;
                assert!(matches!(state, Pattern::Application { .. }), "{state}");
                body(&searcher, state);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// `state` with the symbol of every application named `from` renamed `to`.
    fn rename(state: &Value, from: &str, to: &str) -> Value {
        match state {
            Value::Object(object) => Value::Object(
                object
                    .iter()
                    .map(|(key, value)| {
                        let value = if key == "name" && value == from && object["tag"] == "App" {
                            json!(to)
                        } else {
                            rename(value, from, to)
                        };
                        (key.clone(), value)
                    })
                    .collect(),
            ),
            Value::Array(items) => {
                Value::Array(items.iter().map(|v| rename(v, from, to)).collect())
            }
            other => other.clone(),
        }
    }

    /// The first argument of the state's top cell: calc's `<k>` cell.
    fn k_cell(state: &mut Value) -> &mut Value {
        let root = if state.get("format").is_some() {
            &mut state["term"]
        } else {
            state
        };
        assert_eq!(root["name"], "Lbl'-LT-'generatedTop'-GT-'", "{root:#}");
        let cell = &mut root["args"][0];
        assert_eq!(cell["name"], "Lbl'-LT-'k'-GT-'", "{cell:#}");
        cell
    }

    #[track_caller]
    fn not_defined(result: Result<(), String>, cause: &str) {
        match result {
            Err(why) => assert!(why.contains(cause), "{why}"),
            Ok(()) => panic!("expected a state not shown defined ({cause:?}), got Ok"),
        }
    }

    /// The seam run on the caller's stack.
    fn here(
        _: &Pattern,
        work: &dyn Fn() -> Result<bool, String>,
    ) -> Result<Result<bool, String>, DefinitionError> {
        Ok(work())
    }

    /// F-18 tail: every failure arm of `defined_state` is not-defined, never defined. A state
    /// naming a symbol calc does not declare does not verify; a k-rust panic and a refused stack
    /// (the seam, on calc's real defined state and on the unverifiable one) are each `Err`; and
    /// through `outcome` each is an unknown, while the real defined state is a hit.
    #[test]
    fn a_state_whose_definedness_kink_cannot_read_is_not_a_hit() {
        on_calc(|searcher, state| {
            let definition = searcher.definition();
            // The control: calc's reached state is defined, on the real stack and on the seam's.
            assert_eq!(defined_state(definition, &state), Ok(()));
            assert_eq!(defined_state_with(definition, &state, &here), Ok(()));
            let undeclared = pattern_of(&rename(
                &json_of(&state),
                "Lbl'-LT-'k'-GT-'",
                "Lblundeclared'Unds'symbol",
            ));
            assert_ne!(undeclared, state);
            not_defined(
                defined_state(definition, &undeclared),
                "does not internalize",
            );
            let panics: StackFor<'_> = &|_, _| panic!("a k-rust panic (test)");
            let refuses: StackFor<'_> = &|_, _| {
                Err(DefinitionError::InsufficientStack {
                    depth: 1 << 20,
                    required: 8 << 30,
                    limit: 4 << 30,
                })
            };
            let cases: [(&str, StackFor<'_>, &Pattern, Option<&str>); 6] = [
                ("defined", &here, &state, None),
                (
                    "undeclared",
                    &here,
                    &undeclared,
                    Some("does not internalize"),
                ),
                ("panic", panics, &state, Some("panicked")),
                ("panic, undeclared", panics, &undeclared, Some("panicked")),
                ("no stack", refuses, &state, Some("no stack")),
                (
                    "no stack, undeclared",
                    refuses,
                    &undeclared,
                    Some("no stack"),
                ),
            ];
            for (name, stack_for, subject, cause) in cases {
                let result = defined_state_with(definition, subject, stack_for);
                let mut found = decided_match();
                found.state.state = subject.clone();
                let outcome = run(response(vec![found], vec![]), &|s| {
                    defined_state_with(definition, s, stack_for)
                });
                match cause {
                    None => {
                        assert_eq!(result, Ok(()), "{name}");
                        assert!(
                            matches!(outcome, SearchOutcome::Hit(_)),
                            "{name}: {outcome:?}"
                        );
                    }
                    Some(cause) => {
                        not_defined(result, cause);
                        incomplete(&outcome, cause);
                        incomplete(&outcome, "so its definedness is not known");
                    }
                }
            }
        });
    }

    /// F-18 tail: a term-level `\and` anywhere in the state, below the root included, is not
    /// shown defined (`undefined-state`), although k-rust's `ground_defined` alone accepts it.
    #[test]
    fn a_state_holding_a_conjunction_is_not_a_hit() {
        on_calc(|searcher, state| {
            let definition = searcher.definition();
            let state = json_of(&state);
            let mut nested = state.clone();
            let cell = k_cell(&mut nested);
            let conjunct = cell.clone();
            *cell = json!({
                "tag": "And",
                "sort": {"tag": "SortApp", "name": "SortKCell", "args": []},
                "patterns": [conjunct.clone(), conjunct],
            });
            let nested = pattern_of(&nested);
            not_defined(defined_state(definition, &nested), "term-level \\and");
            not_defined(defined_state(definition, &nested), UNDEFINED_STATE);
            // What the refusal adds: the conjunction verifies, internalizes and is ground_defined.
            let free = definition.with_stack_for(&[&nested], || {
                definition
                    .verify_standalone_pattern(&nested, &[])
                    .and_then(|admitted| admitted.internalize_term())
                    .map(|term| definition.ground_defined(&term))
                    .map_err(|e| e.to_string())
            });
            assert_eq!(free.map_err(|e| e.to_string()), Ok(Ok(true)));
            // The same conjunction at the root.
            let root = term(&state).clone();
            let top = json!({"tag": "SortApp", "name": "SortGeneratedTopCell", "args": []});
            let at_root = json!({"tag": "And", "sort": top, "patterns": [root.clone(), root]});
            not_defined(
                defined_state(definition, &pattern_of(&at_root)),
                "term-level \\and",
            );
            // An associative application of `\and` below the root.
            let mut assoc = state.clone();
            let cell = k_cell(&mut assoc);
            let conjunct = cell.clone();
            *cell = json!({
                "tag": "LeftAssoc",
                "symbol": "\\and",
                "sorts": [{"tag": "SortApp", "name": "SortKCell", "args": []}],
                "argss": [conjunct.clone(), conjunct],
            });
            not_defined(
                defined_state(definition, &pattern_of(&assoc)),
                "term-level \\and",
            );
            // Through `outcome`: an unknown with undefined-state, not a hit.
            let mut found = decided_match();
            found.state.state = nested.clone();
            let outcome = run(response(vec![found], vec![]), &|s| {
                defined_state(definition, s)
            });
            incomplete(&outcome, UNDEFINED_STATE);
        });
    }

    /// The KORE names of `target`'s variables, free or bound, that are spelled as k-rust's
    /// fresh-name passes spell a variable they mint (`_Gen<n>`, `?_Gen<n>`, `!_Gen<n>`,
    /// `@_Gen<n>`, `_DotVar<n>`: k-rust `kompile::fresh_names`).
    fn fresh_spelled(target: &Pattern) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        let mut pending = vec![target];
        while let Some(pattern) = pending.pop() {
            let variable = match pattern {
                Pattern::Variable(variable) => Some(variable),
                Pattern::Exists { variable, .. } | Pattern::Forall { variable, .. } => {
                    Some(&**variable)
                }
                _ => None,
            };
            if let Some(variable) = variable {
                let (_, decoded) = k_rust::kast::identifier::decode_variable(&variable.name);
                let fresh = decoded.is_ok_and(|decoded| {
                    ["_Gen", "?_Gen", "!_Gen", "@_Gen", "_DotVar"]
                        .iter()
                        .any(|prefix| {
                            decoded.strip_prefix(prefix).is_some_and(|suffix| {
                                !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
                            })
                        })
                });
                if fresh {
                    names.insert(variable.name.clone());
                }
            }
            pending.extend(k_rust::kore::walk::children(pattern));
        }
        names
    }

    /// The compiler's record of what it minted ([`LoweredPattern::minted`]) names every variable
    /// it mints: anonymous variables, a `...` rest, the cells a pattern omits beside the cells it
    /// names (also inside a nested cell, where one omitted fragment stands for several cells),
    /// and the sort tests of casts. A chain's parts share variables by that record alone
    /// ([`chain`]), so a variable an author writes is never taken for a minted one by its
    /// spelling. A variable the text writes for several cells is recorded as split.
    #[test]
    fn the_generated_list_names_every_minted_variable() {
        let dir = std::env::temp_dir().join(format!("kink-flow-generated-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("cells.k"),
            "module CELLS-SYNTAX\n  imports INT-SYNTAX\n  syntax Exp ::= Int | \"tick\" \"(\" Int \
             \")\" [symbol(tick)]\nendmodule\nmodule CELLS\n  imports CELLS-SYNTAX\n  imports \
             INT\n  imports LIST\n  configuration <T> <k> $PGM:Exp </k> <out> .List </out> \
             <count> 0 </count> </T> <log> .List </log>\n  rule <k> tick(I) => tick(I -Int 1) \
             </k> <out> ... .List => ListItem(I) </out> <count> C => C +Int 1 </count> requires \
             I >Int 0\n  rule <k> tick(0) => 0 </k>\nendmodule\n",
        )
        .unwrap();
        fs::write(
            dir.join("FLOW.toml"),
            "[spec]\nentry = \"cells.k\"\nmain_module = \"CELLS\"\nsyntax_module = \
             \"CELLS-SYNTAX\"\n\n[[program]]\nid = \"three\"\ntext = \"tick(3)\"\n",
        )
        .unwrap();
        let cells = [
            "<count> N:Int </count> requires N >Int 1",
            "<out> _ ListItem(I) </out>",
            "<k> tick(_) ... </k> <log> L </log>",
            "<T> <k> _ </k> ... </T>",
            "<log> _:List </log> <count> C </count> requires C >Int 0",
            "<T> X <count> C </count> </T>",
        ];
        let dirs = [
            (
                "calc",
                kink_patch::repo::kink_root().join("testdata/flow/calc"),
            ),
            (
                "loop",
                kink_patch::repo::kink_root().join("testdata/flow/loop"),
            ),
            ("cells", dir.clone()),
        ];
        std::thread::Builder::new()
            .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
            .spawn(move || {
                let mut minted = 0;
                for (fixture, dir) in dirs {
                    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                    let texts = if fixture == "cells" {
                        cells
                            .iter()
                            .map(|text| (*text).to_owned())
                            .collect::<Vec<_>>()
                    } else {
                        PatternList::read(&dir.join("PATTERNS.toml"))
                            .unwrap()
                            .patterns
                            .iter()
                            .map(|entry| entry.single().unwrap().to_owned())
                            .collect()
                    };
                    let (_, admitted) = crate::admit::admit_spec(&manifest);
                    let (spec, _) = admitted.expect("the fixture is admitted");
                    let main = &manifest.spec.main_module;
                    let searcher = Searcher::new(&spec, main, manifest.budget).unwrap();
                    let lowering = Lowering::new(&spec, main).unwrap();
                    for text in texts {
                        let lowered = lowering.lower(&text, searcher.definition()).unwrap();
                        let spelled = fresh_spelled(&lowered.target);
                        minted += spelled.difference(&lowered.generated).count();
                        let missing = spelled.difference(&lowered.minted).collect::<Vec<_>>();
                        assert!(
                            missing.is_empty(),
                            "{fixture} {text}: {missing:?} not in {:?}: {}",
                            lowered.minted,
                            lowered.kore()
                        );
                        assert!(lowered.generated.is_subset(&lowered.minted), "{text}");
                        let split = if text.contains(" X ") {
                            BTreeSet::from(["VarX".to_owned()])
                        } else {
                            BTreeSet::new()
                        };
                        assert_eq!(lowered.split, split, "{fixture} {text}");
                    }
                }
                // The cells that complete a nested cell's omitted siblings are minted beside the
                // compiler's list, which leaves them out.
                assert!(minted > 0, "the list leaves out the split cells' variables");
            })
            .unwrap()
            .join()
            .unwrap();
        fs::remove_dir_all(&dir).unwrap();
    }

    /// The digests of the calc and loop fixtures' patterns, as every cached answer's key names
    /// them: a change to how a single pattern is decoded, lowered or digested moves them, and
    /// every record cached under them with it.
    #[test]
    fn the_fixture_pattern_digests_are_pinned() {
        const PINNED: [(&str, &str, &str); 7] = [
            (
                "calc",
                "result-three",
                "a585d2cf629504e1272931036566d3324ffd48219377fa22ad71569f1c4800cb",
            ),
            (
                "calc",
                "result-four",
                "ace32289902c3f9dc876da649c5c6eccf24a1bafe317aedff6b8bdfa10d23846",
            ),
            (
                "calc",
                "result-above-five",
                "02f22d51e1cc4d2ef97f4cc7ad04ea9ad73310f361718c5302a9fecc1c09cf3f",
            ),
            (
                "calc",
                "adding-one-and-two",
                "8465d1ac59de5e8e4d8beb7cf04be9e1d6bab4520cc6056c62afaa57bdbe0467",
            ),
            (
                "loop",
                "countdown-starts",
                "0dfeff8f745a06e62a566e64e4cce1d4f9298c5428ce9a9b21cf5115d2d56ea3",
            ),
            (
                "loop",
                "zero",
                "c4a7081c857f2d94092eae80b2724b2e7688da4ddd4a3c1b446f4725b2abeaa6",
            ),
            (
                "loop",
                "spin-five",
                "7e5ae33ee0d2260b5c9389a99f0691e2e9de279bc816adafc06f907f96e9e15e",
            ),
        ];
        std::thread::Builder::new()
            .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
            .spawn(|| {
                for fixture in ["calc", "loop"] {
                    let dir = kink_patch::repo::kink_root()
                        .join("testdata/flow")
                        .join(fixture);
                    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                    let list = PatternList::read(&dir.join("PATTERNS.toml")).unwrap();
                    let (_, admitted) = crate::admit::admit_spec(&manifest);
                    let (spec, _) = admitted.expect("the fixture is admitted");
                    let main = &manifest.spec.main_module;
                    let searcher = Searcher::new(&spec, main, manifest.budget).unwrap();
                    let lowering = Lowering::new(&spec, main).unwrap();
                    for entry in &list.patterns {
                        let lowered = lowering
                            .lower(entry.single().unwrap(), searcher.definition())
                            .unwrap();
                        let pinned = PINNED
                            .iter()
                            .find(|(at, id, _)| *at == fixture && *id == entry.id)
                            .unwrap_or_else(|| panic!("{fixture} {} is pinned", entry.id));
                        assert_eq!(
                            lowered.digest.to_string(),
                            pinned.2,
                            "{fixture} {}",
                            entry.id
                        );
                    }
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// A pattern is lowered to the target the search reads, and admitted as the search admits
    /// it (`Admitted::as_match_target`): `@_` compiles to a set variable matching binds, so
    /// `<k> @_ </k>` lowers and finds the state `add` reaches; a set variable written twice is
    /// refused by the lowering as the search refuses it.
    #[test]
    fn a_pattern_is_admitted_as_its_search_admits_it() {
        std::thread::Builder::new()
            .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
            .spawn(|| {
                let dir = kink_patch::repo::kink_root().join("testdata/flow/calc");
                let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                let (_, admitted) = crate::admit::admit_spec(&manifest);
                let (spec, mut inputs) = admitted.expect("calc is admitted");
                let main = &manifest.spec.main_module;
                let mut searcher = Searcher::new(&spec, main, manifest.budget).unwrap();
                let lowering = Lowering::new(&spec, main).unwrap();
                let lowered = lowering
                    .lower("<k> @_ </k>", searcher.definition())
                    .expect("a once-occurring set variable is a match target's");
                assert!(
                    !lowered.generated.is_empty(),
                    "`@_` is a generated variable"
                );
                let program = manifest.programs.iter().find(|p| p.id == "add").unwrap();
                let mut inputs = inputs.session(&spec);
                let case = inputs.read(program).unwrap();
                let test = inputs.test_case(program, &case).unwrap();
                let (outcome, _) = searcher.search(&test.initial_state, &lowered);
                assert!(
                    matches!(outcome, SearchOutcome::Hit(_)),
                    "`<k> @_ </k>` matches a state of `add`: {outcome:?}"
                );
                let refused = lowering
                    .lower("<k> @X ~> @X </k>", searcher.definition())
                    .expect_err("a set variable written twice is no match target");
                assert!(refused.contains("SetVariable"), "{refused}");
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// Two plain symbols, one with `anywhere{}()`, beside a constructor of the same signature;
    /// no sentence states a value of either plain symbol.
    const PLAIN: &str = r"[]
        module MAIN
            sort SortNat{} []
            symbol Lblz{}() : SortNat{} [constructor{}()]
            symbol Lblpair{}(SortNat{}, SortNat{}) : SortNat{} [constructor{}()]
            symbol Lblplain{}(SortNat{}) : SortNat{} []
            symbol Lblplainanywhere{}(SortNat{}) : SortNat{} [anywhere{}()]
            symbol Lblcons{}(SortNat{}) : SortNat{} [constructor{}()]
        endmodule []";

    /// The searcher of [`PLAIN`], built from its KORE as [`Searcher::new`] builds one from a
    /// compiled specification's.
    fn plain_searcher() -> Searcher {
        let kore = Arc::new(parse_definition(PLAIN).expect("KORE"));
        let budget = Budget::default();
        let mut backend =
            Backend::new(PLAIN, "MAIN", budget.backend_options()).expect("the backend loads");
        let definition = backend
            .select_definition(None)
            .expect("the main module loads");
        Searcher {
            backend,
            exclusions: DefinitionExclusions::of(&kore, &definition, &[]),
            definition,
            budget,
            rule_names: BTreeMap::new(),
            tables: DefinitionTables::new(),
            laws: CollectionLaws::of(&kore),
            cells: Cells::of(&kore),
            kore,
        }
    }

    /// [`PLAIN`] has no sentence at a hooked symbol, no algebraic sentence and no no-junk
    /// sentence, so k-rust's whole-text answer about it, read from the text its backend loaded,
    /// is `"none"` (`crate::whole_text`): no row is marked and no line printed.
    #[test]
    fn a_text_with_no_sentence_the_check_reads_answers_none() {
        let backend = Backend::new(PLAIN, "MAIN", Budget::default().backend_options())
            .expect("the backend loads");
        let answer = crate::whole_text::WholeText::of(&backend);
        assert_eq!(answer.value(), "none", "{answer:?}");
        assert!(!answer.no_model());
    }

    /// A plain application left in an answer makes the answer unevaluated: a plain symbol's
    /// application is a value only where a written sentence says so, which no answer reads, so
    /// the answer is not compared by its spelling, even against itself. The contrast is a
    /// constructor application in the same position: nothing is unevaluated, and the answer is
    /// compared by its canonical form.
    #[test]
    fn a_plain_application_in_an_answer_is_unevaluated() {
        let searcher = plain_searcher();
        let symbols = searcher.definition().symbols();
        let constructor = symbols.get("Lblcons").expect("Lblcons is declared");
        assert!(constructor.attributes.is_constructed());
        let answer = kore("Lblpair{}(Lblcons{}(Lblz{}()), Lblz{}())");
        assert_eq!(searcher.unevaluated(&answer), None);
        assert_eq!(
            searcher.canonical(&answer),
            searcher.canonical(&kore("Lblpair{}(Lblcons{}(Lblz{}()), Lblz{}())")),
            "the constructor answer is one term with its own spelling"
        );
        for (name, answer) in [
            ("Lblplain", "Lblpair{}(Lblplain{}(Lblz{}()), Lblz{}())"),
            (
                "Lblplainanywhere",
                "Lblpair{}(Lblplainanywhere{}(Lblz{}()), Lblz{}())",
            ),
        ] {
            let plain = symbols.get(name).expect("declared");
            assert!(plain.attributes.is_plain(), "{name} is plain");
            assert_eq!(
                searcher.unevaluated(&kore(answer)),
                Some(name.to_owned()),
                "{answer}"
            );
        }
    }
}
