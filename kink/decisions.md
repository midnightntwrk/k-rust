# Decision register (settled — do not re-litigate)

This register collects kink's settled design decisions as they are recorded, starting with M1, each stated as a rule an implementer can follow.
Decisions settled before the register began stay stated where they apply, in kink's READMEs and its trust document ([`trust.md`](trust.md)).
Each entry states its reasons from first principles and summarizes the measured evidence it rests on, so the entry is complete without any other record.
**This register is the normative statement.**
A proposal to change an entry must answer the entry's reasons and meet its reopening condition; a proposal that only restates a rejected alternative is not a reason to reopen it.

## M. Mutation input

- **M1 — Mutations of a KRS specification are K patches anchored by KRS item names, not Rust edits.**
  A mutation kink stores and runs is a set of text edits of the K definition KRS emits (`krs emit-k`'s `definition.k`), each addressed to one rule sentence by its label.
  Every rule sentence KRS emits carries a label that names its KRS item: the label its author wrote, or one derived from the item's stable identity, so it does not change when the sentence's text changes.
  The equations of an if/else or match body are named by their branch's position: adding a branch at the end keeps every name, but inserting or removing a branch renames the branches after it, and a patch anchored to one of those then resolves against whichever branch bears its name now and is refused unless its text occurs there; a branch whose mutations should survive such edits carries `#[k::label(..)]`.
  On every run each patch is resolved against the current K, all or nothing: an edit whose anchored sentence is gone, or whose text no longer occurs in it exactly, refuses the mutation and names the anchor.
  A Rust edit is not a mutation format, and no Rust-to-K translation step is built.
  [Sebastien, 2026-11-03]
  1. *What kink judges is a patch either way.*
     Every route ends at the same object, a kink-patch `Patch` over the K definition's sentences, and kink's verdicts, its soundness argument and its caches are about that patch and the definition it edits.
     The format is therefore only a question of what the author writes and how it becomes the patch.
  2. *Staleness is exact, with no cache argument.*
     A K patch states the text it replaces in the definition it applies to.
     After any edit of the specification the K is emitted again and every patch either still matches its anchor exactly, and is then exactly the stated edit of the current definition, or is refused.
     Freshness is a text comparison against the current definition; nothing needs to be argued about which parts of the specification an edit could affect.
  3. *No build per mutant or per specification edit.*
     kink loads the edited K in process; a Rust edit becomes a patch through today's build of the whole specification (a cargo build of KRS's collector, a run of it that re-parses the source, lowering and rendering of the whole definition, and a K diff).
     Measured on Foldiboy's SM83 specification at k-rust `40a359bcd` (the desktop host at its ordinary load average of 27-172, warm build directory), that build costs 17-61 s per mutant (median 31.6 s), against kink's own median of 0.92 s per mutant (mean 2.26 s; Foldiboy's 79 mutations over 17 programs, fresh cache).
     Without cargo at all, lowering and rendering the whole definition alone took 2-14 s per mutant.
     Parallel builds need one warm build directory per worker, about 2.3 GB each, because a copy at another path builds cold (about 132 s).
  4. *Rust-derived patches cannot be kept fresh cheaply or safely.*
     The K a Rust edit gives depends on every input of the lowering, not only on the edited item: after a specification edit adds a new use of a mutated constant, the patch derived earlier misses that use, and its text may still match.
     Rebuilding every Rust-derived mutation after every specification edit costs about 40 minutes for Foldiboy's 79 mutations; rejected.
     Rebuilding only the mutations whose lowering dependencies changed needs a dependency analysis covering every input of the lowering, whose gaps are silent: nothing compares the cached patch with what a build would give now; rejected as a staleness risk.
  5. *Writing K is as accurate.*
     In an experiment, one agent per arm expressed the same ten SM83 misunderstandings, given in prose, as K patches over the emitted K and as Rust edits, and each result was compared with a reference mutant built from a hand-written Rust edit.
     The K patches were as accurate as the Rust edits on the first attempt (every edit applied; 9 or 10 of 10 identical to the reference, the remaining one an equivalent form), including a constant used in five places and the edits spanning two sentences.
     The Rust arm used the fewest tokens and was the fastest (77k tokens and 61 s, against 115k and 121 s for plain K and 116k and 92 s for annotated K), but each of its edits still needs reason 3's build before kink can run it.
     The experiment's limits: one agent per arm, one model, a 993-line K definition, and misunderstandings given to the agents rather than invented by them.
     On that evidence a Rust-to-K translation step buys no accuracy, so it is not built.
     The agent whose comments named each sentence's Rust item, file and lines needed half the tool calls; it reported using them to map a sentence to its item, find shared constants and tell explicit `requires` clauses from generated ones, which needs the item and file, so the emitted K should carry that mapping.

  Accepted cost: a misunderstanding that spans several sentences (a constant used in several places, a bit template expanded into several conjuncts) is written out in K, every affected sentence edited.
  A patch that still matches after a specification edit is a sound mutant of the current definition, but it may express a different misunderstanding than its author meant (the new use of a constant above); keeping a mutation meaningful is the author's judgement, as keeping a test meaningful is.
  A K edit can also give a definition no KRS source emits, so the front end must refuse an edit that changes only nodes KRS inserted on its own (definedness tests, key guards, implicit frames, generated binders), and one whose derived nodes are not what KRS derives from the edited authored node.
  Text that renders authored syntax stays editable: a `k::bits!` template's fixed-bit tests and field reads, an if/else chain's repeated negated conditions, a `..` frame the author wrote.
  A mutant then stays a misunderstanding an author could have written.
  Rejected: Rust edits built through `krs emit-k` (above); Rust edits re-collected in process (they still lower the whole definition, 2-14 s per mutant, and keep reason 4's staleness); edits of KRS's intermediate representation (it has no authored text form other than its K rendering, so an edit of it is a K patch or a Rust re-collection in another form).
  Reopen the canonical format only on a Rust route measured close to kink's own cost per mutant, such as lowering a single item in process or compiling all mutants in one build, that keeps staleness an exact comparison.
  Reopen the no-translation clause alone, leaving K patches the canonical format, on new accuracy evidence: agents writing K patches measurably less accurately than Rust edits on a larger specification justify a one-off translation of a Rust edit into a K patch, which is then stored and checked as any other K patch.

## U. User surface

- **U1 — kink has one user tool; kink-corpus's manifest, binary and summary are kink's harness.**
  A user describes a corpus in kink-flow's `FLOW.toml` (directly, or through the krs front end, `krs kink`, for a KRS package) and reads kink-flow's statuses.
  A capability of kink-corpus's harness manifest reaches users only as a form of `FLOW.toml` stated in the specification's own terms: its declared inputs, its cell names, K text edits of it.
  kink-corpus stays the admission-and-input library both front ends build on, and its binary, manifest, store and summary stay kink's harness, used by kink's tests and its maintainers (`crates/kink-corpus/README.md` maps each harness capability to the user tool's form or states why users have none).
  [settled from first principles, 2026-11-04]
  1. *A second user format adds no verdict.*
     Every user-facing verdict, cache and soundness argument is kink-flow's: its kill definition, its outcome cache and `--verify`, its documents.
     A second manifest a user could write would double what a user must learn and keep consistent while deciding nothing kink-flow does not decide.
  2. *The harness's KORE-state inputs and term paths name the compiled configuration, not the specification.*
     A test is an input whose expected result is what the specification computes, and that computation starts at the configuration the specification's initializer builds from the inputs.
     A KORE state bypasses the initializer: it can be a configuration no input produces, so a kill from it can be a difference only on configurations the specification never reaches, a fact about the rewrite relation rather than about the specification's behavior; and it names compiled symbols, so a corpus written that way breaks whenever the way the specification compiles changes.
     A term path names a child-index position of the compiled configuration: it depends on the compiled cell layout, a path an end lacks makes the slot an error rather than a value, and a term-path slot gives no one-sided kill.
     Typed inputs name the specification's declared configuration variables and the constructors of their declared types, so they are stable under compilation and every one is a start the initializer builds.
     Cells named in the specification or in a projection's `compare` are stable under compilation, a slot that compares them is defined on every configuration, and it is compatible with one-sided kills.
  3. *The harness keeps forms that kink's own tests need and no user corpus does.*
     Campaigns of generated mutants over many definitions, pinned sources, process isolation, a digest-checked store, resume and `replay-check` exercise engine paths that have no other end-to-end route; a user's corpus tests one specification, and kink-flow's caches are keyed by content digests and kink's build.

  Accepted cost: kink-corpus's tally and score are not kink-flow's counts.
  The statuses the two share are the campaign runner's, and each has one name in kink-campaign's reports (a mutant's `status` and its tally key), kink-corpus's summary and kink-flow's documents (kink-flow `tests/all/statuses.rs`); kink-flow's only other statuses, `unkillable` and `invalid-mutation`, are its own.
  Rejected: exposing KORE-state inputs or term paths in `FLOW.toml` (reason 2); deleting the harness binary (it is the only end-to-end route for generated campaigns, process isolation and the replay of stored reports, which kink's tests exercise); splitting the crate into a library and a harness crate (no document and no verdict changes, while the library's import sites in kink-flow would all move).
  Reopen on a user need that no form in the specification's own terms can serve.

- **U2 — one recorded killer per killed mutation, kept while it still kills.**
  `kink-flow run --lock FILE` (the krs front end: `kink/kink.lock` for the corpus's own mutation list) records each killed mutation's killer in a lock, which the corpus commits as it commits `Cargo.lock`.
  The killer is the recorded one while it is a comparable program of the corpus that kills the mutant; otherwise it is the first killing program in the search's order (the programs whose coverage witnesses the edit first, then the rest, each in `FLOW.toml`'s order).
  `run` rewrites the lock after a run that judged the whole list, and `--locked` writes nothing and makes a difference a finding (exit 1).
  There is no hint store in the cache and no cost order.
  [the single recorded killer is Sebastien's product decision, 2026-11-07; the rule settled from first principles]
  1. *A killer is a fact a reviewer reads.*
     A killer that depends on the cache or the clock moves in review for no reason the corpus or the specification gives, so the lock must be an input the run reads and a function of the inputs it writes.
  2. *Kept while it kills.*
     Re-checking the recorded killer by a run (or a record keyed by every input) makes a stale record cost a run, never a status or a wrong killer; dropping it on an unrelated edit would only repeat the search.
  3. *The replacement is canonical.*
     When no recorded killer kills, the first killer in the search's order is a function of the inputs, computed from keyed facts by the predicate the live call and tier 1 share.

  Accepted cost: a run without a lock after a specification edit recomputes the canonical prefix up to each killer, where a cache-held hint ran one program.
  Rejected: the full rendering as the lock, which costs every cell of every mutation (Foldiboy measured 81 against 11 calls when a case is added); a cache-held hint, because its killer depends on the cache; a cost order, because its killer depends on the clock; partial writes under `--only`, because they give a lock nobody checked; program digests in the lock, which are unreadable and hide renames.
  Reopen on a use where killer stability across corpus edits is not wanted.

## O. Observations

- **O1 — A corpus compares runs by declared observation channels; each class states its stuttering, and a survivor that rests on a horizon stays `survived` with its horizon.**
  `[observe]` declares point classes (rewrite rules on their before or after side, cells, and a stuttering mode, `collapse` or `count`, with no default) and logs (a `List` cell read at named classes' events and where the path ends), and every run is compared by them besides its end (kink-flow README, "What a run observes"; kink's `trust.md`, "What a kill trusts").
  A baseline run that a deterministic bound cuts before it ends is `comparable-prefix`, compared by its channels up to their horizons.
  A mutant that agrees up to every horizon is `survived`, and its row and its verdicts rendering carry `horizon`, each horizon with why its channel opened; one whose every horizon is 0 is `unknown`, and a prefix program none of whose channels kept an element is itself `unknown`.
  A side whose run never splits is compared on its one path; one whose run splits is compared by prefix sets (O2).
  [Sebastien, 2026-11-07: the stuttering mode declared per class, the survivor with its horizon, and the single-path meaning first, the prefix-set meaning for several paths a later unit]
  1. *An observation is a function of a finite prefix.*
     Every element is read in a reached state of a path the run explored, as a value under the baseline's definition, at an index that is a fact of the path; so a decided difference is a difference of the two definitions' observations in every model, and a bound only ends what is known: budget exhaustion never kills.
  2. *Which stuttering is meant is a property of the specification.*
     Weak trace equivalence over declared labels counts events (two equal consecutive events are two), while a position is a place to sample, not content, which collapses them; each loses kills the other finds (a redundant write under `count`; an idle cycle that is a promised event under `collapse`), and both are sound, so the author states which the specification promises.
  3. *A horizon qualifies a survivor as the declared observation does.*
     Every survivor is relative to what is compared; a horizon is part of the observation of a run, a function of the result key and not of the host, so it is reported with the survivor rather than as another status.
     A channel opens at a bound, at an undecided element, at a branch or where the path is not decided, on a prefix program or on one that ended; against a channel a cycle closed, a survivor's horizon is where the mutant's channel stopped past the baseline's elements; only a bound's horizon, and a cycle's where the mutant was cut, moves with the budget, so each horizon names its opening, and the survivor's action asks to raise the bound only for those.
  4. *The K front end compares cells as they hold them.*
     kink-flow's own K front end has no way to name a function of the definition and evaluate it on a cell's value (it is not built: nothing prevents it, since the front end runs the definition through k-rust's backend), so it refuses `observer`, `views`, `components`, `when` and `element` in `[observe]`, and a projection (P1) with `views` or an `observer` (admission stage `projection`, reason `unsupported-front-end`); identity contents and logs are sound at the K level by the argument that makes comparing an end's cells sound.
     A projection with views or an observer is resolved only by a front end that reads values, the krs front end (`krs kink`); a flow bound to a KRS definition is not refused.
     [Sebastien, 2026-11-20: the refusal extended to a projection's views and observer, and stated as not built]

  Accepted cost: `query` and `fuzz` refuse a corpus with `[observe]` until their searches compare channels.
  Rejected: a default stuttering mode (reason 2); a separate status for a survivor on a prefix (reason 3); cutting a channel at a mutant's budget as a difference (reason 1).
  Reopen on a specification whose promised observation is not a function of a finite prefix of each path.

- **O2 — A run with several paths is compared by each channel's prefix sets, and a set difference kills only where the side that lacks the prefix is explored to its length.**
  The meaning of a run is, per channel, the prefix-closed set of the finite prefixes of its paths' channels, END and UNDEF being elements; two definitions differ on a program where the sets differ (kink's `trust.md`, "What a kill trusts"; kink-flow README, "What a run observes").
  A mutant's prefix outside the baseline's set (`outside: mutant`) kills where every baseline path is explored to that index, the prefix is read on a settled path of the mutant, and its run is judged; a baseline prefix outside the mutant's set (`outside: baseline`) kills where every leaf of the baseline's run is real and clean and every path of the mutant's clean, judged run is explored to that index.
  Otherwise a channel agrees to its end where both sides are explored completely, up to the baseline's horizon where the mutant is explored that far, and is unknown elsewhere.
  A state-set run merges two states only where the probe's histories of their paths are equal, as it merges only states with equal stop counts.
  A run that never splits is compared, recorded and keyed by the O1 rule unchanged.
  [Sebastien, 2026-11-07: Q1, the full prefix-set meaning as the unit after the single-path one; 2026-11-08: a branching mutant whose path leaves the baseline's set is killed]
  1. *A witness is a fact only of a completely explored side.*
     A prefix one side has is a fact of a path it explored, whatever its unexplored part holds; that the other side lacks it is a fact only where every path of that side holds an element at each index below its length or closed earlier, so the completeness is asked of the lacking side alone, and an incomplete side, a horizon or a budget never kills.
  2. *A prefix is kept as a chain of truncated digests.*
     Equal prefixes have equal chains, so a chain a set lacks is a prefix no path of it has; a truncation collision can only make two prefixes look alike, which hides a difference and never makes one, and a set enlarged by prefixes of paths not shown real can only hide a mutant's prefix, which is why baseline-outside needs a real record and mutant-outside does not.
  3. *History is part of what a merge must share.*
     A state's continuation is a function of the state, but what the probe observes on it also rests on the path's trace up to it (the last element collapse compares with, the log items read); merging states whose histories differ would join two prefixes under one continuation and lose one of them, so the history digest is in the merge key, and an interleaving that reaches one configuration by different observations is explored twice.
  4. *Channels are compared one by one.*
     A difference of one channel's sets is a difference of the tuple, so it is sound; a difference only the tuple shows is missed, which can only leave a mutant unknown or survived.
  5. *An undefined step beside other paths is an UNDEF of the set.*
     A real `Trivial` leaf stands only for the instances on which every applied candidate of its step is undefined, which have no successor (k-rust `docs/compatibility.md`, "Trivial rule results"): their path is a path of the definition that reaches the configuration and whose step's outcome is no configuration (an undefined step is no end, kink's `trust.md`), so its prefix closed by UNDEF is a fact of the side, kept beside the other paths' prefixes; it is not a prefix of a longer path, and a mutant that lacks it, or has it where the baseline does not, differs.
  6. *A prefix is a fact only where the path it came from is known real and clean up to it.*
     A path the run stops exploring with no leaf of its own (a pending state a work budget, a stop that ends the run or a difference drops) was asked nothing since its fork, so it holds the prefixes of the path it was forked from where that path split; they are facts where that path leads to a leaf, whose facts are those of every state up to the split, and a diagnostic only the dropped state carries arose at the split, so a path it stands for differs only past the dropped path's bound.
     A dropped path asked anything since its fork, or whose fork leads to no leaf, is unknown: it bounds its side at 0 and makes a baseline's record not real.

  Accepted cost: a run whose paths reach one configuration with different observations no longer merges there (exponential in the worst case, as interleaved concurrency); a set difference has no capture run, so its evidence shows the mutant's element and no baseline value; one Vacuous leaf on the baseline's run makes its record not real, so no baseline prefix is held against a mutant.
  Rejected: merging by configuration alone (reason 3); a kill on an incompletely explored side (reason 1); refusing `[observe]` on a branching program, which leaves nondeterministic specifications without observations.
  Reopen on a corpus whose runs merge too rarely to finish under history-keyed merging.

## P. Projections

- **P1 — A corpus is measured under named projections; each has producers, one observation, a domain and a relation, and reports per case a value and its distance from the other side.**
  A flow declares its projections in `FLOW.toml` (`[[projection]]`, kink-flow README, "Projections").
  A projection has four parts:
  its producers, the sides it relates: the specification (the flow's definition, run as the flow runs it) and, optionally, an implementation (`[[implementation]]`), a mutant of the definition, or a reference value a user accepted;
  its observation, one function applied to each side's raw result and evaluated in one fixed observer: the cells compared, views of them, observation channels, the end's acceptance;
  its domain, the cases it applies to;
  and its relation, how two observed values are judged: equality, agreement up to a horizon, a measured value against a reference.
  A case is valid or invalid only relative to a projection; the corpus has no global split.
  A flow without `[[projection]]` has one projection, `default`: every observable cell of the end and every `[observe]` channel, the observation every kill compared before projections.
  `[result] cells` is replaced by a projection's `compare`, with no second spelling.
  The result record keeps the union of the cells the flow's projections compare.
  An implementation's view may name a projection; kink-flow's own K front end refuses a projection with `views` or an `observer` (O1, reason 4).
  A command reports, per (case, projection), the observed value and its distance from the other side wherever one exists, and per projection an aggregate (cases that agree out of cases compared, survivors, open obligations).
  A pass or fail gate is a user's choice built on those outputs (`--locked`, or a threshold the user states), never a projection's only output.
  Each side's raw result is cached under that side's inputs only, and observations and relations are recomputed from it; a side whose request carries data of another side (an implementation given the specification's initial state) is keyed by that request's digest, and reruns when that data changes.
  The corpus record (the lock) holds only what kink derives and can recompute: provenance kink computes (a killer, the obligation a case discharges), digests that tell whether something must rerun, and summary counts per projection, in one section per projection.
  A reference value a user accepted (an implementation's message, a metric's baseline) is a snapshot file, `snapshots/<projection>/<case id>` beside the flow, stored as the output is (a text value as its exact text, a structured value in a deterministic pretty rendering), and is never in the lock.
  Provenance a user states (why a case exists, which tool found it) is a field of the case document.
  Several layers of one language are several flows over one corpus root; kink compares no two definitions.
  [Sebastien, 2026-11-20: the entry; the model and its defaults agreed 2026-11-18 and 2026-11-19, replacing `[result] cells` and the snapshot format his decisions of 2026-11-19]

  1. *One observation per comparison.*
     Before projections, what a comparison observes was declared in four places with overlapping keys: `[result] cells` and unobservable cells for kills, `[observe]` channels for kills and trace views, an `[[implementation]]`'s views for `compare`, and a case's `expect.views` for expectations.
     A kill and a comparison could then measure different things with nothing to show it.
     A mutant killed under the full observation may survive under the observation an implementation is held to, and that survivor is a misunderstanding the corpus cannot detect in that implementation.
     One named object per observation makes the two measurements one, and lets every command report per projection.
     Both sides of a projection are observed by one function evaluated in one fixed observer, so a difference of the observed values is a difference of the sides' results.
  2. *An optimizer needs a gradient.*
     kink builds a corpus by hill-climbing on its quality, and an implementation is improved against the corpus the same way; a yes or no outcome gives either climb nothing to follow until it flips.
     So every output carries a distance where one exists (the differing and compared cells of an end, a trace's first difference or agreeing elements, a view's agreeing programs, survivor and obligation counts), and a gate is built on the outputs by the user who wants one.
  3. *Storage follows what each value is a function of.*
     A side's raw result is a function of that side's inputs alone, so caching it under them lets another projection reuse every run and recompute only observations and relations.
     The lock is checked by recomputing it (`--locked`), so it can hold only what kink derives.
     An accepted reference value is an input of a relation, not a derivation: a value both derived and accepted would make `--locked` compare a row with itself.
     Provenance a user states cannot be recomputed, so it is an authored fact of the case.
  4. *Two definitions are related by a proof, not by a corpus.*
     A statement that one definition refines another is a claim about every run of both, not a verdict on the corpus's runs, so it belongs to the proof tool; layers of one language are flows that each measure their own definition.

  Accepted cost: a projection that compares a cell the record leaves out re-keys the baselines once; a corpus that spelled `[result] cells` rewrites it as a projection's `compare`; a projection with views or an observer runs only through a front end that reads values (`krs kink`).
  Rejected: one observation fixed in kink's code for kills beside a second family declared per implementation for comparisons (reason 1: the two can differ unseen, and the corpus is improved under one function only); a harness that sequences an agent's work (kink provides tools and documents, and an agent improving a corpus and an implementation at once chooses its own order); keeping `[result] cells` as a second spelling of the default projection (two spellings of one object, with no user to keep); a pass or fail verdict as a projection's only output (reason 2); a search over an implementation's own code inside kink (existing fuzzers search there, and kink admits the cases they find).
  Reopen on a function a user needs a corpus measured under that is not one observation applied alike to each side's raw result followed by a relation between the two observed values.

- **P2 — Ground ends and answers are identified by k-rust's canonical form; a function left in one makes the comparison different.**
  Where an expectation's pattern and an end, an answer's cell and the definition's end, or two answers' cells or refusal reasons are ground, kink-flow writes each in k-rust's canonical form (`order_collections` under `CollectionLaws::of` the compiled definition) and compares the forms with `==`.
  The backend's matcher stays only for symbolic patterns (a frame, a variable in a cell's content, a `requires`, a cell the end leaves out), and `trust.md` ("What an expected end and a compared cell trust") names where.
  A function of the definition (a symbol declared neither a constructor nor an injection, and not a collection's element, concatenation or unit by its hook; never told from its name) left in a compared cell or reason makes the comparison `different`, with the reason `unevaluated f in <leg>`; one in an authored expectation is refused at admission.
  So does a SET or MAP concatenation whose operands certainly share an element or a key (k-rust-kore's `CollectionLaws::overlap`; kk:t35-set-concat-overlap), which has no value: `different` with `no value: c shares e in <leg>` (key `no_value`), refused in an expectation's configuration. Its absence is never read as a fact.
  The answer's reason is not evaluated; the lock records its canonical print. The definition's own reason at a refused end stays its reason function evaluated there.
  While the matcher is kept beside the canonical form, a ground comparison whose forms differ where the matcher matches is reported on standard error, and decides nothing.
  [orchestrator ruling to the kink-ends-canonical lane, 2026-11-27]
  1. *Two ground terms are one term exactly where their canonical forms are equal.*
     A ground term's identity under the definition is fixed by the laws the definition states of its terms; for the hooked collections those are the unit, associativity and commutativity laws k-rust writes in one form, and the constructors are free.
     A matcher answers a wider question, whether some instance of a pattern is the end modulo the definition's equations, and answering it needs search, solver answers and a definition-wide premise list; for two ground terms none of that is asked.
  2. *An answer states a value.*
     A comparison that evaluated an answer's function before comparing would credit an implementation for a term it did not compute: `1 +Int 2` is not the answer `3`.
     Evaluating only one side also made the comparison depend on which side was the pattern, which the comparison of two answers had to repair by asking both orders.
  3. *One canonical form.* A second form written in kink could disagree with k-rust's, and every kink comparison would then rest on two.
  Measured before the change (k-rust `9a2f08c0a8`, kink-flow's portable profile, the `--locked` runs reproducing their locks): on every committed K-flow corpus 178 ground comparisons and 39 reason judgements gave the same verdict canonically as by the matcher, one of them only because `order_collections` orders a SET the two legs wrote in different orders; 0 verdicts moved.
  Rejected: comparing ground terms with raw `==` (that SET comparison would have moved); keeping the matcher for ground ends (reason 1); a function in an answer as `undecided` (reason 2).
  Reopen on a ground comparison whose canonical forms differ where the two terms are one value under the definition by a law k-rust's canonical form does not write.
