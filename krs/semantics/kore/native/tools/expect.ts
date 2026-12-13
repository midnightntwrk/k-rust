// KC-3, the expectation writer of the native kore.k (WAVE0-PLAN P4).
//
//   bun  native/tools/expect.ts --binding BINDING --definition DIR [--check]
//   node native/tools/expect.ts --binding BINDING --definition DIR [--check]
//   bun  native/tools/expect.ts --binding BINDING --definition DIR --canonical
//   bun  native/tools/expect.ts --self-test [--binding BINDING --definition DIR]
//
// BINDING is the napi binding's entry, crates/k-rust-napi/dist/index.js of a checkout that holds
// the built binding. DIR is `krust kcompile native/kore.k --main-module KORE-NATIVE
// --syntax-module KORE-NATIVE-SYNTAX -o DIR`: kore.k's own grammar, through which the binding
// reads a final pattern at sort KorePattern and a module name at sort KoreId.
//
// For each program of slice 1 it writes the kink case document `kore-k.toml` beside the program,
// which native/FLOW.toml reads (a legacy case's, native/LEGACY-FLOW.toml): its inputs (DEF the
// text, PGM the start, MODULE the module whose theory is read, READINGS the hypotheses) and the end
// it expects, `[expect] ends`, as the content of kore.k's answer cell:
// `{ cells = { answer = "<content>" } }`, the answer cell holding that content and every other cell
// left out.
//   - texts/<id>/: every catalogue entry with `[ruling.kore].end` (../SCHEMA.md 2.3). Its text is
//     the one `.kore` file of `[text].files`, its start `start.kore`, its module the text's one
//     module.
//   - malformed/<id>/: every malformed program with `end.toml`, which holds by hand its module and
//     its end, in `[end]`, in the form of `[ruling.kore].end`. Its text is `<id>.kore`.
//   - native/controls/<id>/: every control program with `end.toml`, by the rule named
//     CONTROLS_ARGUE_THEIR_END below: its module, its `argument`, and its ends as `[[end]]` blocks
//     (END_BLOCKS, below), each block the form of `[ruling.kore].end` and optionally `readings`,
//     the hypotheses it is taken under. Each block is a document of its own.
//   - cases/<id>/: every legacy case with `[ruling.kore].end` and a committed kompiled text
//     (CASE_TEXTS): DEF the text, `definition.kompile-7.1.337-<backend>.kore` as krs-gate
//     kore-canonicalize --source-root writes it (../SCHEMA.md 1), MODULE its ../kompiled.toml row's
//     --main-module (checked to be one of the text's modules), READINGS readings{}(), PGM `start.kore`.
//     The haskell text's document is `kore-k.toml`, an llvm text's `kore-k-llvm.toml` (outside the
//     `kore-k.<R>.toml` names of readings); a case with no llvm text is counted as skipped, never a
//     failure. Its end is CASE_DEFAULT_END's. start.kore is t439's ground start of the kompiled text
//     (a8's Q1), built by k-rust's start builder through the binding (`KoreDefinition.kompiledStart`,
//     written by tools/start.ts), never here; a case without it (one the builder refuses) is named
//     waiting (START_FROM_THE_BINDING) and `--check` names a document beside it unwritten. An llvm
//     document states the haskell document's end only where the two texts are one AST
//     (LLVM_END_FROM_HASKELL, below); otherwise it is named waiting.
// CASE_DEFAULT_END (a8's Q3, 2026-11-28): a case has no [default] of its own, its defaults being its
// points' entries'; where it states `[ruling.kore.default_end]` (its points decided) that is its
// no-hypothesis document's end, else its strict `[ruling.kore].end` (a case whose points are all
// undecided keeps open). A default_end beside an end that is not open is refused. "Its points
// decided" is checked against the registry as DEFAULT_END_DECIDED checks a text entry (DEEPREVIEW
// K120): where every id of the open end has a decided registry default, default_end must be stated
// and its `readings` must name exactly those defaults; a default_end beside an open id with no
// decided default (no row, an undecided row, or rows of several points) is refused, never dropped
// for the strict end.
// END_BLOCKS: a control's end.toml holds one or more `[[end]]` blocks, and exactly one of them is
// strict (no `readings`, or an empty list); no two blocks name one set of readings (compared as
// sets). A plain `[end]` table, or `readings` outside a block, is refused. The strict block's
// document is `kore-k.toml`; a block with readings has the document `kore-k.<R>.toml`, R its
// hypotheses' read-table rows, each `<entry>.<reading>` from the row's two fields, sorted and joined
// by `+` (never cut out of an id), matched by native/FLOW.toml's second controls [[program]].
// END_DEFAULTS: the strict block may also hold `defaults = {parameter = reading}`, the decided
// readings its end rests on, and `[[end.spurious]]` markers (`mutant`, `reason`); expect.ts checks
// their shape and writes the same documents as without them (tools/check.py reads them).
// MODULE_ABSENT: a control whose end.toml has `module_absent = true` asks of a module the text does
// not have (kk:t462-requested-module-absent): its module must be none of the text's modules (the
// module check inverted, never skipped), and each of its ends is `refused` by that entry.
// REQUEST_IN_A_CONTROL: an entry whose request is not its text at the text's one module has its
// document in the control named for it below, not beside the entry; the entry is named on stdout as
// asked elsewhere, and `--check` names a `kore-k.toml` beside it as unwritten.
// CONTROLS_ARGUE_THEIR_END: a control is no catalogue entry and no malformed program, so no
// `[ruling.kore].end` and no README row states its end; its `end.toml` states the end by hand and
// `argument` derives it from the entries' rulings, citing each by full id. The document carries the
// argument as its comment, so that the end and its argument are read together.
// WRITTEN_END (../SCHEMA.md 2.3, "The normal form of a conditioned end", CONDNF): every `finals` end
// a document states, a conditioned one (a pattern `\and{S}(T, C..)` carrying conditions) as a
// term's, is checked through the binding in this order, and refused (exit 2) where it fails, never
// repaired. (1) The sort check: each final, read by the binding's KORE parser (`parseKore`), reads
// against the program's module at the end's sort, the sort of the program's `start.kore`
// (`KoreDefinition.patternViolation`, no violation and `sortMatches`). It comes first, before any
// normal form, since absorption, E1 and A3 may drop an ill-sorted subpattern. (2) The shape of an
// end (`endShapeViolation`). (3) The fixed point: the written end is its own normal form, as an end
// of `start.kore`, up to the names of its bound variables (`KoreDefinition.isNormalEnd`), so its
// shape is its normal form's; the start's free variables are kept as written, and a final's free
// variable the start lacks is an unbound name, refused. The document then states each final in its
// own normal form (`normalizeEnd` of it alone, printed by the binding), which is the written final
// up to its bound variables' names: the form an answer's finals take before kink compares them
// (adapters/finals-answer.mts).
// An entry whose end kore.k does not reach yet, because it answers `unsupported` there, is written
// as any other, a conditioned end included: its document states the entry's end, and
// native/FLOW.toml states what kore.k reaches today in the program's expectation waiver
// (`[[waiver]] check = "expectation"`, its `reaches`), with the work that closes it as its `ticket`.
//
// DEFAULT_MODE_DOCUMENT (a8's ruling (D), 2: kore.k's no-hypothesis run answers each decided
// point's default, ruling (A)): an entry with a `[default]` (or `[[default]]`) and a
// `[ruling.kore.default_end]` has the end of its no-hypothesis document, `kore-k.toml` with
// readings{}(), taken from default_end (its one end key; `readings` names the defaults it is under
// and is not a hypothesis passed). An entry without a default keeps its strict `[ruling.kore].end`,
// whatever default_end it states for the defaults of the entries it rests on, unless
// DEFAULT_END_DECIDED admits it. A default_end beside
// an end that is not `open` is refused (../SCHEMA.md 2.3, "The default-mode end"). The strict end
// stays the text column, compared by tools/check.py, not by kink. Documents of blocks with readings
// are unchanged.
// DEFAULT_END_DECIDED (k-rust-a8, 2026-11-30, at kk:t423-unstated-fact-conditional-end): a text
// entry with no `[default]` of its own whose strict end is open, and every id of whose open end has
// a decided default in KCore's registry (one row of the id, of no point, `status = "decided"`),
// takes default_end as its no-hypothesis document: the run's no-hypothesis answer is each such
// point's decided default, which default_end states the end under. default_end's `readings` must
// then name exactly those defaults (its parameters those rows' names, each once, each reading the
// row's `default`, or at a policy one of its `picks` or the policy's own name). Where default_end is
// missing, or its readings do not match, the catalogue contradicts the registry, and expect.ts
// refuses, naming the entry, the row and the reading (k-rust-a8, 2026-11-30), never falling
// through to the strict end, so an entry's strict ruling is never silently replaced nor silently
// kept against a decision. Where some open id has no decided default (no row, an undecided row, or
// rows of several points, [[default]]), there is no decision, and the entry keeps its strict end.
// The strict end stays in `[ruling.kore].end` and the text column. The registry is
// $KORE_IN_K_OPEN_POINTS, else kcore/open-points.toml at the checkout's root.
// DEFAULT_END_RESTATES (a8's ruling (D), 1): default_end is a checked restatement, not a second
// decision. At an entry with a default, where default_end is stated under exactly one reading, of
// the entry's own default (its `reading`, or the pick of its `policy` that `readings` names), it must
// equal that reading's end. The comparand is the reading's structured end, `[reading.kore.end]` (a
// `[[reading]]`'s `kore.end`, in the form of `[ruling.kore].end`; ../SCHEMA.md 2.3, "The end under
// a reading"). A reading without it, or a default_end under several readings none or more than one
// of which is the entry's own default's, is named on stdout as `unchecked` and fails nothing here
// (tools/check.py faults the first); one under the entry's own and other entries' defaults is
// compared by DEFAULT_END_UNDER_A_READING, below; a
// disagreement is named as `mismatch` with the entry, the default and both ends, and fails `--check`
// (and makes a write write nothing). Ends are compared by meaning through the binding (ENDS_AGREE).
// DEFAULT_END_UNDER_A_READING (k-rust-a8's ruling, 2026-11-30, at kk:t410-two-priority-attributes
// and kk:t424-rewrite-owise-beside-another-priority): where default_end is under exactly one
// parameter of the entry's own default and the readings of other entries' defaults, the reading its
// own parameter names fixes the entry's point only, so its [reading.kore.end] is open on those other
// ids, and its comparand is its [reading.kore.default_end] (../SCHEMA.md 2.3, "The default-mode end
// under a reading"), whose `readings` must be exactly default_end's less the entry's own parameter
// (else refused). A reading with no [reading.kore.default_end] there leaves it `unchecked`; a
// [reading.kore.default_end] beside a reading end that is not open is refused.
// DEFAULT_END_POLICY (k-rust-a8, 2026-11-30): at an entry whose own default is a policy, default_end's
// `readings` may name the policy itself, not a pick: the registry decided the policy, so the end
// under it is the decided default's, whichever pick each instance takes. No one pick's end is then
// its comparand, and it is named `unchecked` (it fails nothing); the policy's name is admitted at
// its own parameter only, and any other name that is no pick is still refused. A case, having no
// default of its own, is not compared here with a reading's end at all; its `readings` are checked
// against the registry rows of its open ids by CASE_DEFAULT_END (checkDecidedReadings, the policy's
// name admitted at its own row), which tools/check.py did until it was deleted.
// DEFAULT_END_POLICY_COUNTED (k-rust-a8's condition on DEFAULT_END_POLICY, 2026-11-30): so that
// the gap stays visible, every text entry and case whose default_end's `readings` names, at some
// parameter, that parameter's own policy is named on stdout as `policy:`, and the summary line
// counts them, text entries and cases apart. A parameter's policy is read from the text entries'
// defaults: a [default] (or a table of [[default]]) with a `policy` and no `reading`. A case is
// counted although DEFAULT_END_RESTATES never compares it, and an entry under several readings
// whether or not DEFAULT_END_RESTATES compares it: in each, the no-hypothesis document's end is
// default_end (DEFAULT_MODE_DOCUMENT, CASE_DEFAULT_END), and that is what kore.k's run is compared
// against, with no reading's end restating it.
// BOUNDARY (DECISIONS.md, 2026-12-09, "Outside the boundary"; tracker 3.11 Q12): the harness, not
// kore.k, applies the boundary. Each program's text, module and start get a verdict from
// native/tools/boundary.ts (`boundaryOf`: the binding's kompileBoundary, schematic subsorts and start's free variables),
// inside, outside or unjudged, the same for every document of the program; a binding without those
// functions is refused, since every verdict would be unjudged. An outside or unjudged document states its
// recorded end first and then `unsupported(_)` and `open(S)` as ACCEPTED_ANSWERS narrows them (an open(S)
// only for a non-empty S of open points the registry leaves undecided, so none while every point is
// decided): kink's `ends` is a set of acceptable ends, so kore.k's answer there meets the expectation when
// it is the recorded end, any ticket, or a T3-sound open set, and a different value, an open set naming a
// decided or non-catalogue id, or a `refused` is does-not-hold, a T3 defect (OBLIGATIONS.md). A recorded `refused` end is never widened: validity is
// owed on both sides of the boundary (T1). An inside program's document states its recorded
// end alone. The wildcards are built by the binding (kastApply over a KAST variable) and printed by it.
// Every verdict and its reasons are written to native/BOUNDARY.toml (BOUNDARY_FILE), which `--check`
// compares as it compares the documents; a widened document's comment says so.
// OWED (DECISIONS.md, 2026-12-09 "Mutation kills on owed values" (Q30) and 2026-12-10 "Argued value
// end"; tracker Q37b): native/OWED.toml (OWED_FILE), FLOW.toml's `[owed]` list, names each program of
// FLOW.toml that owes a value: its verdict is inside (unjudged owes nothing until judged, outside
// nothing at all), and its default run's document, the no-hypothesis kore-k.toml (an entry's or a
// control's default_end where it states one, else its strict end), states a `finals` end. The argued
// value end is `finals` alone: a `nomodel` end is P3, which kore.k does not compute, and `open`,
// `undetermined`, `unsupported` and `refused` are no value. A document under readings is a variant of
// the run, not the run the boundary owes, and is never listed. The ids are kink's, each document's
// path from the corpus root. The legacy cases are LEGACY-FLOW.toml's programs, not FLOW.toml's, and
// that flow judges no mutant, so they are counted on stdout and listed nowhere. kink checks the
// premise again on each run's baseline (its README, "Owed values"); this list states only what the
// corpus records. `--check` compares OWED_FILE as it compares the documents.
// RULED (tracker Q37c; DECISIONS.md, 2026-12-10, "P3 carve-out moved to now" and "Only `nomodel`
// claims anything about model existence"): native/RULED.toml (RULED_FILE), FLOW.toml's `[ruled]` list,
// names each P3_BESIDE document of FLOW.toml (a strict or default `nomodel` end beside its [[p3]]
// record, `p3Ids`), the programs kink judges by their ruling and not by a difference from the
// baseline's value (kink-flow's README, "Programs judged by their ruling"). Argument: the record
// claims Mod_R = ∅. Each P2 answer such a document accepts (done, undetermined, unwritable) states its
// claim about every model, so it holds vacuously (T3), and unsupported and open claim nothing about
// Fin; the document owes no value (the argued value end is finals only), so T4 claims nothing there
// either. What T3 asks of an answer's arguments apart from the models (an open set's ids undecided, a
// ticket a row, undetermined's entry, an unwritable sort's missing symbol) still binds, and the document
// accepts only answers that meet it (ACCEPTED_ANSWERS). Two accepted answers are therefore equally sound,
// up to what the harness cannot check (that an open id's point was reached), and a mutant whose answer
// differs from the baseline's but is still accepted detects nothing T3 or T4 requires: it must not kill.
// An answer the document refutes (`refused`, a T1 defect; a `nomodel` naming an id outside the record,
// NOMODEL_BY_KIND's; an answer whose arguments ACCEPTED_ANSWERS refutes) is a defect whatever the
// baseline answers, so it must still kill: kink kills there exactly where the
// mutant's ends do not meet the document. The baseline's own answer is no reference beyond meeting
// the document, so nothing else is lost. The program keeps counting for coverage. A document is
// listed only where FLOW.toml runs it (OWED_DIRS, and for texts and malformed programs their strict
// document), and never beside OWED (a finals end is no nomodel end; `--check` refuses an overlap).
// TICKET_VALUE (KILLDOC; a8 through kink, 2026-12-10, from P3CUT4; RULEDFIX, 2026-12-11, for undetermined
// and unwritable): RULED also lists each document of an outside or unjudged program (native/BOUNDARY.toml)
// whose end is value-bearing and not refused, tagged why = "ticket-value" (a P3_BESIDE document is tagged
// "p3"; kink reads neither tag). A value-bearing end is one that claims something of Fin in every model
// (OBLIGATIONS.md T3): `finals` (⟦Fs⟧ = Fin), `undetermined(E)` (if a model exists, no finals list is Fin in
// every model) and `unwritable(S, E)` (Fin holds a value no finals pattern of the text can write). Each
// contradicts a mutant's done(Fs) whatever the baseline answers. Outside or unjudged, kore.k owes no value,
// so the document accepts its recorded end, unsupported(_) and a T3-sound open(S) (BOUNDARY,
// ACCEPTED_ANSWERS), and a different value is a defect at any text (the boundary's guard), as is an open
// set naming a decided or non-catalogue id (T3 is owed everywhere). That is the boundary rule applied to
// mutants: a mutant whose answer the document refutes is killed, also where the baseline answers a ticket,
// which no difference from it shows (kink's ticket rule); one whose answer the document accepts is not,
// whatever the baseline answers, since a ticket or a T3-sound open answer there is owed nothing. An end that is only `open` or a ticket claims nothing of Fin, so it gives a mutant's value
// nothing to contradict, and its document is not listed. The ids are kink's, as OWED's; a document under
// readings is listed where FLOW.toml runs it, as P3_BESIDE's.
// P3_RECORD (DECISIONS.md, 2026-12-09, "No-model answers are kept"; OBLIGATIONS.md, "P3 expectations";
// tracker 2.1, 3.11 Q13): a control's end.toml may hold `[[p3]]` records, each the claim that the text's
// theory has no model under one run, apart from the end kore.k must answer: `nomodel`, the entries it
// rests on (a non-empty set of ids, as an end's `nomodel`); `under`, the run whose meanings it is read
// under, "strict" or "default", or "reading" with `point` and `reading` (P3_READING, below: the text has
// no model under that reading of that point); `evidence`, its status, "argued" (the control's argument), "certified"
// (with `certificate`, a checkable derivation stored beside the control), "proved" (KCore) or "unknown".
// Every `nomodel` end of the strict block has a
// record under "strict" with its set of ids, and a `nomodel` [default_end] one under "default", so that
// such an end is never dropped: a record may stand without a `nomodel` end beside it, once kore.k's end
// there is another, but no `nomodel` end stands without its record. ENTRY_P3 (a8, 2026-12-10, on P3HARNESS):
// an entry's (texts/) and a case's (cases/) [ruling.kore] may hold the same records as
// `[[ruling.kore.p3]]` (../SCHEMA.md 2.3, "The P3 record"), "argued" by the entry's [ruling], checked
// against its `end` (under "strict") and its `default_end` (under "default") as a control's are. A
// `nomodel` end under a reading (`[reading.kore.end]`, a control's block under readings) has no slot.
// NOMODEL_BY_KIND (DECISIONS.md, 2026-12-09, Q25 (a); tracker 3.11 Q26): a `nomodel` answer is owed by its
// kind, and its ids are P3 evidence, for which the [[p3]] record is authoritative. So a document whose end
// is a control's, an entry's or a case's strict or default `nomodel` end accepts kore.k's `nomodel(S)` for every non-empty S
// among the record's ids under that run: the recorded end first (the whole set, which P3_RECORD makes
// the record's), then each smaller subset. kore.k naming fewer entries is a naming gap, not a wrong value
// (T3 claims of `nomodel(S)` only that the theory has no model); naming an entry the record lacks, or
// none, does not hold. A `nomodel` end under readings has no record and is compared exactly.
// P3_BESIDE (OBLIGATIONS.md T3, "Consequence"; DECISIONS.md, 2026-12-09, "No-model texts"; tracker 2.1
// and 3.11 Q37's "argued value end"; a8, 2026-12-10, for open; DECISIONS.md, 2026-12-10, "Only `nomodel`
// claims anything about model existence", for undetermined and unwritable): the same documents, a strict or
// default `nomodel` end beside its P3 record under that run, also accept `done(_)`, `unsupported(T)`, `open(S)`,
// `undetermined(E)` and `unwritable(S, E)`, each with the arguments its T3 clause allows apart from the models
// (ACCEPTED_ANSWERS; DEEPREVIEW Q2, a8 2026-12-11): T a TICKETS.toml row, S of open a non-empty set of
// undecided open points, E of undetermined UNDETERMINED_ENTRY, and unwritable only on a text with a
// collection sort lacking a role's symbol. The record claims the theory has no model (Mod_R = ∅). A P2
// answer claims nothing about whether a model exists: `done(Fs)` claims ⟦Fs⟧ = Fin in every model, and
// `undetermined(E)` and `unwritable(S, E)` state their claims about every model too (T3 as ruled on
// 2026-12-10), so with no model each meets T3 vacuously as far as T3 quantifies over models;
// `unsupported(T)` and `open(S)` claim nothing about the finals, and such a document owes no value (an argued value end is finals only), so T4 claims nothing
// either. The only answer that claims anything about existence is `nomodel(S)`, which NOMODEL_BY_KIND
// judges against the record. So once
// kore.k no longer searches the whole text for a contradiction its ground run does not reach, its answer
// there is whatever that run computes, a value, a ticket, an open set, or an undetermined or unwritable end, and it stands beside the record, never in
// place of it: the recorded end and the record are kept as they are. kink's `holds` on such a document
// says only that the answer is consistent with the record. Whether the answer is the record's `nomodel`
// or stands beside it (any other of those answers, "P3 recorded beside, P2 answered X") is information the state
// view reports (tools/stateview.ts `p3Beside`), neither a hold against a value nor a failure. Each other
// answer still does not hold: `refused` claims the text invalid (T1); a `nomodel` naming an id outside the record is
// NOMODEL_BY_KIND's; an answer of those heads whose arguments its T3 clause refutes is ACCEPTED_ANSWERS'. A `nomodel` end with no record (one under readings) is compared as before, and named on stdout as
// `unrecorded nomodel:`; it is P3_BESIDE's only once a record is argued for it.
// ENDS_AGREE: two ends agree where they have one key and, for `open` and `nomodel`, one set of ids; for
// `refused`, `unsupported` and `undetermined`, one id or ticket; for `finals`, lists of one length matched one to one,
// each pattern taken, after WRITTEN_END's checks, to its own normal form (`normalizeEnd` as an end
// of the start beside the text, whose collection laws are keyed on the text's hook attributes), read at KorePattern by kore.k's grammar, and compared as terms by the
// binding (`kastFirstDifference`), the comparison kink makes of an answer; the order of the list
// does not count.
//
// An `open` end is one id or a list of ids, a set (../SCHEMA.md 2.3); either is written as
// kore.k's `open(S)`, S the ground K Set of the ids as Strings, each once, in code-unit order.
// NOMODEL_SET (k-rust-a8's ruling of 2026-12-01, agreed with e1 and kink): a `nomodel` end is always
// a non-empty array of distinct ids, a set, one id included (`nomodel = ["kk:a"]`); it is written
// kore.k's `nomodel(S)`, S the ground K Set of the ids as Strings, each once, in code-unit order,
// as `open`'s. A plain string, the earlier spelling, is refused at every end, a control's and an
// entry's (texts/, cases/) alike.
// An `unwritable` end (`unwritable = { sort, entry }`) is written `unwritable("<sort>", "<entry>")`,
// both Strings as kore.k's answer holds them.
// An `undetermined` end is written `undetermined("<entry>")` (UNDETERMINED_END).
// The answer term (done, open, nomodel, refused, unsupported, unwritable, undetermined) is built from its parts by the binding
// (kastApply, kastToken) and printed by it (printKast), and the printed text is checked to read
// back as that term (parseKast, kastFirstDifference); a final pattern is read by kore.k's grammar
// through the binding. No K or KORE is composed or read here as text.
//
// The hypotheses (kore.k section 14). Every document binds READINGS, a KORE pattern
// readings{}("kk:<entry>#<reading>", ..), one string literal per hypothesis in code-unit order,
// built as typed KORE JSON and printed by the binding (printKore), then checked to read at
// KorePattern by kore.k's grammar and to hold exactly those strings as the binding reads them back
// (parseKore). An entry and a malformed program bind readings{}(), the empty set: the strict run. A
// control's block may declare hypotheses, the key `readings`, a list of hypothesis ids; the strict
// block binds readings{}(). Each id is looked up whole in the read-table native/READINGS.toml
// (READINGS_TABLE), whose rows are first checked against their catalogue entries: the id is
// "kk:" + entry + "#" + reading, composed from the row's fields, and the reading is one of the
// entry's [[reading]] names. An id listed twice in one block is refused (exit 2): readings are a
// set. Then, by name:
//   - READINGS_INADMISSIBLE: an id of no row (UNKNOWN_HYPOTHESIS), or two ids whose rows name one
//     open point (`point`, compared whole), make the block's readings inadmissible; the block is not
//     run, and no document is written for it. A block whose end is
//     `unsupported = "KK-READINGS-INADMISSIBLE"` states exactly that: it is named on stdout as
//     refused, and `--check` names a document left beside it as unwritten. Any other end with such
//     readings, or that end with admissible readings, is refused (exit 2). A hypothesis is never
//     passed and ignored.
// At an entry of several points (../SCHEMA.md 2.4, "Several points": its default is [[default]], or
// a [[reading]] of it has points), a row's point is entry + "/" + p, p one of the reading's points,
// and its id "kk:" + entry + "/" + p + "#" + reading (SCHEMA.md 2.4, "Reading ids"); a reading of
// no point there has no row. Its part of a document's name is entry.p.reading.
// `--self-test` reads the read-table alone (no binding) and checks those rules, and END_BLOCKS's
// shape, on fixed cases: an unknown id, a t411 id, an id listed twice, two readings of one point,
// each reading alone, none; no block, a plain [end], two strict blocks, none strict, one set twice,
// `readings` outside a block; and rows of an entry of several points (t143's shape, and t143
// itself) in each id form, with classify over them. It checks DEFAULT_MODE_DOCUMENT and
// DEFAULT_END_RESTATES on fixture entries (tables as entry.toml parses to); the fixtures that
// compare finals need the binding, and run only where `--binding` and `--definition` are given
// (their patterns are typed KORE JSON printed by the binding, read against t410's text), and so do
// WRITTEN_END's (a term and a conditioned final written; an \or, a \bottom, a final twice, a \ceil
// absorption removes, and an ill-sorted condition refused) and EXCERPT_TEXT's (a case's kore.txt
// read as an excerpt, its finals refused as read against no signature; a file that is no KORE
// refused). Exit 0
// when every case comes out as stated, 1
// otherwise.
//
// With --check it writes nothing: it builds every document again and compares it byte for byte
// with the file, and also names a `kore-k.toml` it would not write. Exit 0 when all agree, 1 when
// one differs, 2 on a usage error or a program it cannot read.
//
// With --canonical it writes nothing and checks CANONICAL_FIXED_POINT: every finals pattern of an
// end it would write (the strict ends of entries and malformed programs, each control block's) is
// its own canonical form under k-rust-kore's (`kore::canonical`), as the binding exposes it:
// `KoreDefinition.orderCollections` of the pattern, the definition the program's own text, whose
// hook attributes key the collection laws. The pattern as written and the binding's canonical print
// are each read at KorePattern by kore.k's grammar and compared as terms by the binding
// (`kastFirstDifference`), the comparison kink makes of an answer. A pattern that moves is a
// disagreement between kore.k's end writer (kore.k section 13) and k-rust-kore: it is named on
// stdout (`moves:`, with the first differing path), and neither side is patched here. Exit 0 when
// none moves and the binding orders every pattern, 1 otherwise.
//
// TOML is read by Python's tomllib (`python3 -I`), plumbing over the documents' structured data;
// both runtimes read it the same way.

import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { type Boundary, type BoundaryBinding, BOUNDARY_CHECKER, boundaryOf, missingCheckers } from "./boundary.ts";
import { openPoints, unnamedNamingParameters } from "../../n1/n1met.ts";

type Kast = unknown;
// A sort as KORE JSON v1 writes one, held here only to hand back to the binding.
type KoreSort = unknown;
type KoreDocument = { format: "KORE"; version: 1; term: KorePattern };
// The binding's reading of a pattern against a module (KorePatternReading).
type PatternReading = { sort: KoreSort | null; violation: unknown; sortMatches: boolean | null };
// The binding's normal form of a conditioned end and its checks (../SCHEMA.md 2.3, CONDNF).
interface EndForms {
  patternViolation(module: string, pattern: KoreDocument, expectedSort?: KoreSort): PatternReading;
  normalizeEnd(sort: KoreSort, finals: KoreDocument[], start: KoreDocument): KoreDocument[];
  isNormalEnd(sort: KoreSort, finals: KoreDocument[], start: KoreDocument): boolean;
}
type ShapeViolation = { index: number; kind: string; operand: number | null; first: number | null; found: KoreSort | null; message: string };
interface Binding extends BoundaryBinding {
  KoreDefinition: {
    parse(source: string): EndForms & { moduleNames(): string[]; orderCollections(pattern: string, width?: number): string; sentences(filter?: { kind?: string; attribute?: string }): { module: string; index: number; sentence: unknown }[]; collections(): { sort: string; unit: unknown[]; element: unknown[]; concat: unknown[] }[] };
    fromJson(document: { format: "KORE-DEFINITION"; version: 1; definition: { attributes: unknown[]; modules: { name: string; attributes: unknown[]; sentences: unknown[] }[] } }): { moduleNames(): string[]; orderCollections(pattern: string, width?: number): string };
  };
  parseKoreSentences(source: string): { sentences: { sentence: unknown }[] };
  koreSentencesEqual(left: unknown, right: unknown, dropAttributes?: string[]): boolean;
  RunnableDefinition: {
    open(directory: string): {
      mainModule: string;
      syntaxModule: string;
      parseProgram(text: string, options: { sort: string }): { kast: Kast };
    };
  };
  decodeKoreLabel(symbol: string): string;
  kastApply(label: string, args: Kast[]): Kast;
  kastToken(text: string, sort: string): Kast;
  kastFirstDifference(left: Kast, right: Kast): unknown;
  printKast(kast: Kast): string;
  parseKast(source: string): { kast: Kast };
  parseKore(source: string): { kore: KoreDocument };
  printKore(kore: KoreDocument): string;
  freeVariables(pattern: unknown): unknown[];
  endShapeViolation(sort: KoreSort, finals: KoreDocument[]): ShapeViolation | null;
}

// Typed KORE JSON v1 as the binding gives it; only the tags and the arguments of an application
// are read here, and the value of a string literal as the binding decoded it.
type KorePattern = { tag: string; name?: string; sorts?: unknown[]; args?: KorePattern[]; value?: string };

// The rule every written finals end passes (the head of this file), named in each refusal.
const WRITTEN_END =
  "a written finals end reads against its module at its start's sort (patternViolation), has the shape of an end (endShapeViolation) and is a fixed point of the normal form (isNormalEnd), checked in that order (../SCHEMA.md 2.3 CONDNF)";

// The rule that reads the control programs (the head of this file), and their directory.
const CONTROLS_ARGUE_THEIR_END =
  "a control is no catalogue entry: end.toml states its end by hand and argues it from the entries' rulings";
const CONTROLS_DIR = "native/controls";
// The rules that read the legacy cases (the head of this file), their directory, their texts and
// their documents.
const CASES_DIR = "cases";
const CASE_TEXTS = "a case's DEF is its kompiled text as krs-gate kore-canonicalize --source-root writes it (../SCHEMA.md 1), one per backend; MODULE is its kompiled.toml row's --main-module";
const CASE_TEXT: Record<string, string> = {
  haskell: "definition.kompile-7.1.337-haskell.kore",
  llvm: "definition.kompile-7.1.337-llvm.kore",
};
const CASE_DOCUMENT: Record<string, string> = { haskell: "kore-k.toml", llvm: "kore-k-llvm.toml" };
const START_FROM_THE_BINDING =
  "a case's start.kore is t439's ground start, built by k-rust's start builder through the binding (a8's Q1, tools/start.ts); a case the builder refuses has none and waits";
const LLVM_END_FROM_HASKELL =
  "an llvm document states the haskell document's end only where the llvm text and the haskell text are one AST: the same modules in order, and in each the same sentences in order, koreSentencesEqual through the binding";
const CASE_DEFAULT_END =
  "a case's no-hypothesis document states [ruling.kore.default_end] where the entry states one (a8's Q3), else its strict [ruling.kore].end; at an open end whose every id has one decided registry default, default_end is required and its readings name exactly those defaults, and a default_end beside an id with none is refused (DEEPREVIEW K120)";
const NO_LLVM_TEXT = "a case with no committed llvm text has its haskell document only";
// The directories whose `kore-k.toml` this file writes, for `--check`'s unwritten files.
const PROGRAM_DIRS = ["texts", "malformed", CONTROLS_DIR, CASES_DIR];

// The rules of the hypotheses (the head of this file), the read-table, and the ticket of an
// inadmissible set.
const UNKNOWN_HYPOTHESIS = "a hypothesis of no row of native/READINGS.toml is inadmissible, never passed and ignored";
const READINGS_INADMISSIBLE = "an unknown hypothesis, or two of one open point, make a block inadmissible: it is not run";
const READINGS_TABLE = "native/READINGS.toml";
const TICKET_INADMISSIBLE = "KK-READINGS-INADMISSIBLE";
const END_BLOCKS =
  "a control's end.toml holds [[end]] blocks, exactly one strict, no set of readings twice; a plain [end] is refused";
const STRICT_DOCUMENT = "kore-k.toml";
// A file name expect.ts writes, strict or of a block with readings (END_BLOCKS), for `--check`.
const DOCUMENT_NAME = /^kore-k(\.[^/]+|-llvm)?\.toml$/;

// MODULE_ABSENT (the head of this file) and the entry that rules such a request.
const MODULE_ABSENT =
  "module_absent = true: the module is none of the text's modules, and every end is refused by kk:t462-requested-module-absent";
const MODULE_ABSENT_ENTRY = "kk:t462-requested-module-absent";
// REQUEST_IN_A_CONTROL (the head of this file): entry directory to the control that holds its request.
const REQUEST_IN_A_CONTROL =
  "the entry's request is not its text at its one module: its document is the named control's";
const REQUESTS_IN_CONTROLS = new Map<string, string>([
  ["t462-requested-module-absent", `${CONTROLS_DIR}/c82-mainmod-t462-module-absent`],
]);
// The head of the READINGS pattern (kore.k section 14).
const READINGS_SYMBOL = "readings";
// The rule --canonical checks (the head of this file).
const CANONICAL_FIXED_POINT =
  "every finals pattern an end states is its own canonical form under k-rust-kore's orderCollections, keyed on its text's hook attributes; one that moves is a disagreement, reported, neither side patched";

// The rules of the default-mode end (the head of this file).
const DEFAULT_MODE_DOCUMENT =
  "an entry with a [default], or one DEFAULT_END_DECIDED admits, has its no-hypothesis document from [ruling.kore.default_end], else from [ruling.kore].end";
const DEFAULT_END_DECIDED =
  "an entry with no [default] whose open end's every id has one decided registry default has its no-hypothesis document from [ruling.kore.default_end], whose readings name exactly those defaults, else it is refused; an undecided id keeps the strict end (k-rust-a8, 2026-11-30)";
const DEFAULT_END_RESTATES =
  "default_end restates the end of the reading its default names (a policy's: the pick its readings name), or that reading's default_end where it is also under other entries' defaults, a checked restatement";
const DEFAULT_END_POLICY =
  "default_end under a policy's own name is the end under the decided default, whichever pick each instance takes: no one reading's end restates it (k-rust-a8, 2026-11-30)";
const DEFAULT_END_POLICY_COUNTED =
  "each text entry and case whose default_end names a policy's own name is named and counted: its document's end is default_end, which no reading's end restates";
const ENDS_AGREE =
  "two ends agree by key, by id set, or by finals matched one to one as canonical terms through the binding";
// The comparand of DEFAULT_END_RESTATES: a [[reading]]'s structured end, [reading.kore.end]
// (../SCHEMA.md 2.3, "The end under a reading").
const READING_END = "kore.end";
// A reading's [reading.kore.end], undefined where it states none (no kore table, or no end in it).
function readingEndOf(r: Record<string, unknown>): unknown {
  const kore = r.kore;
  return typeof kore === "object" && kore !== null && !Array.isArray(kore) ? (kore as Record<string, unknown>).end : undefined;
}
// The comparand of DEFAULT_END_RESTATES where default_end is also under other entries' defaults:
// the reading's [reading.kore.default_end] (../SCHEMA.md 2.3, "The default-mode end under a reading").
const READING_DEFAULT_END = "kore.default_end";
const DEFAULT_END_UNDER_A_READING =
  "where default_end is under the entry's own default and other entries' defaults, the reading its own names restates it by its [reading.kore.default_end], under exactly those other readings, beside its open [reading.kore.end] (k-rust-a8, 2026-11-30)";
// A reading's [reading.kore.default_end], undefined where it states none.
function readingDefaultEndOf(r: Record<string, unknown>): unknown {
  const kore = r.kore;
  return typeof kore === "object" && kore !== null && !Array.isArray(kore) ? (kore as Record<string, unknown>).default_end : undefined;
}
// The text DEFAULT_END_RESTATES's finals fixtures are read against, relative to the corpus root.
const FIXTURE_TEXT = "texts/t410-two-priority-attributes/t410-two-priority-attributes.kore";
// EXCERPT_TEXT (canonicalReader): the name of the one module an excerpt's sentences are held in.
const EXCERPT_MODULE = "EXCERPT";
// EXCERPT_TEXT's self-test: a case with a kore.txt and no .kore text, and a file that is no KORE.
const FIXTURE_EXCERPT_CASE = "cases/c01-fn-prio";
const FIXTURE_NOT_KORE = "native/README.md";

// WRITTEN_END. The end's sort is the start's: a rewrite axiom `\rewrites{S}(L, R)` keeps its sort,
// so every state reachable from the start, and every final, is of the start's sort. The start is
// given with it: an end is read at each valuation of the start's free variables (../SCHEMA.md 2.3,
// the finals row), so the normal form keeps them and refuses a final's free variable the start
// lacks. `startFile` is relative to the corpus root.
type EndStart = { sort: KoreSort; start: KoreDocument };
function endStart(binding: Binding, def: EndForms, module: string, startFile: string, where: string): EndStart {
  let start: KoreDocument;
  try {
    start = binding.parseKore(read(startFile)).kore;
  } catch (e) {
    if (e instanceof Refusal) throw e;
    throw new Refusal(`${startFile}: the binding does not read it as KORE: ${e}`);
  }
  let reading: PatternReading;
  try {
    reading = def.patternViolation(module, start);
  } catch (e) {
    throw new Refusal(`${where}: ${startFile} cannot be read against module ${module}: ${e}`);
  }
  if (reading.violation !== null || reading.sort === null) {
    throw new Refusal(`${where}: ${startFile} does not read against module ${module}, so the end has no sort (${WRITTEN_END}): ${JSON.stringify(reading.violation)}`);
  }
  return { sort: reading.sort, start };
}

// WRITTEN_END over the finals `finals` of an end at the sort `sort`, the text `def` at `module`.
// First each final is read against the module at the end's sort (patternViolation; the sort check
// comes before any normal form, since absorption, E1 and A3 may drop an ill-sorted subpattern that
// the check would then never see). Then the written end has the shape of an end
// (endShapeViolation) and is a fixed point of the normal form of an end of the start, up to the
// names of its bound variables (isNormalEnd): being a fixed point, its shape is its normal form's,
// which the shape check reads. A final with a free variable the start lacks is an unbound name,
// which the binding throws on and this refuses. A final that fails is refused, never repaired. The
// result is each final's own normal form (normalizeEnd of it alone, which renames its bound
// variables, keeps the start's free variables and applies no other law to a final in normal form),
// printed by the binding, in the written order: the form every answer's finals take before kink
// compares them (adapters/finals-answer.mts).
function writtenFinals(binding: Binding, def: EndForms, module: string, frame: EndStart, finals: string[], where: string): string[] {
  const { sort, start } = frame;
  const docs = finals.map((p, i) => {
    let doc: KoreDocument;
    try {
      doc = binding.parseKore(p).kore;
    } catch (e) {
      throw new Refusal(`${where}.finals[${i}]: the binding does not read it as KORE: ${e}`);
    }
    const reading = def.patternViolation(module, doc, sort);
    if (reading.violation !== null || reading.sortMatches !== true) {
      throw new Refusal(`${where}.finals[${i}]: it does not read against module ${module} at the start's sort (${WRITTEN_END}): ${JSON.stringify(reading.violation ?? { sort: reading.sort })}`);
    }
    return doc;
  });
  const shape = binding.endShapeViolation(sort, docs);
  if (shape !== null) throw new Refusal(`${where}.finals[${shape.index}]: no final's shape, ${shape.kind} (${WRITTEN_END}): ${shape.message}`);
  let fixed: boolean;
  try {
    fixed = def.isNormalEnd(sort, docs, start);
  } catch (e) {
    throw new Refusal(`${where}: no end of its start (${WRITTEN_END}): ${e}`);
  }
  if (!fixed) throw new Refusal(`${where}: not a fixed point of the normal form of a conditioned end (${WRITTEN_END})`);
  return docs.map((doc, i) => {
    const normal = def.normalizeEnd(sort, [doc], start);
    if (normal.length !== 1) throw new Refusal(`${where}.finals[${i}]: its normal form is ${normal.length} finals, not one (${WRITTEN_END})`);
    return binding.printKore(normal[0]);
  });
}

// `open` is one id or a set of ids (../SCHEMA.md 2.3), held here as the ids once each, sorted by
// code unit; `nomodel` is the set of the settled entries ruling an inconsistency the run reaches, or,
// at an end under a reading under which the text has no model, that reading's id (TAKEN_NOMODEL),
// held as `open`'s are, once each, sorted by code unit (NOMODEL_SET).
interface End {
  finals?: string[];
  open?: string[];
  nomodel?: string[];
  refused?: string;
  unsupported?: string;
  unwritable?: { sort: string; entry: string };
  undetermined?: string;   // the entry of `undetermined = { entry }` (UNDETERMINED_END)
}

const FULL_ID = /^kk:t[0-9]+(-[a-z0-9]+)+$/;
// An unwritable end's entry: the full id of the entry stating the value, or, where one part of an
// unsettled entry states it under every reading, that id, a space and the part in parentheses
// (../SCHEMA.md 2.3, unwritable: "kk:t356-list-off-range (1)").
const UNWRITABLE_ENTRY = /^kk:t[0-9]+(-[a-z0-9]+)+( \([0-9]+\))?$/;
// UNDETERMINED_END (k-rust-a8's ruling, 2026-11-30; ../SCHEMA.md 2.3): `undetermined = { entry }`, a
// terminal end. The text's models disagree on the finals under every reading in play, so the text
// determines no finals list; its entry is the part that rules no other form holds there, the full
// id, a space and the part in parentheses (a8's ruling: "kk:t423-unstated-fact-conditional-end (7)").
// Written as kore.k's `undetermined("<entry>")`.
const UNDETERMINED_ENTRY = "kk:t423-unstated-fact-conditional-end (7)";
const UNDETERMINED_END = "UNDETERMINED_END";
const NOMODEL_SET = "NOMODEL_SET";
// A reading id (../SCHEMA.md 2.4, "Reading ids"): kk:<entry>#<reading>, or kk:<entry>/<point>#<reading>.
const READING_ID = /^kk:t[0-9]+(-[a-z0-9]+)+(\/[a-z0-9]+(-[a-z0-9]+)*)?#[a-z0-9]+(-[a-z0-9]+)*$/;
const TAKEN_NOMODEL =
  "an end under a reading names in nomodel either a full entry id or the id of a reading it is under, an existing reading under which the text has no model; a strict or default-mode end names an entry (k-rust-a8, 2026-11-30)";

interface Program {
  id: string;          // the program's directory, relative to the corpus root
  document: string;    // its document's file name in that directory (END_BLOCKS)
  source: string;      // where its end is stated, relative to the corpus root
  text: string;        // the `.kore` file, relative to the program's directory
  module: string;
  end: End;
  finals?: string[];   // a finals end's patterns, each its own normal form (WRITTEN_END)
  readings: string[];  // the hypotheses, admitted, in code-unit order; [] for the strict run
  argument?: string;   // a control's, CONTROLS_ARGUE_THEIR_END
  defaultMode?: boolean; // an entry's end taken from default_end (DEFAULT_MODE_DOCUMENT, CASE_DEFAULT_END)
  decided?: boolean;   // that end taken by DEFAULT_END_DECIDED, at an entry with no [default]
  backend?: string;    // a case's: the backend that kompiled its text (CASE_TEXTS)
  boundary?: Boundary; // the program's verdict (BOUNDARY), set before its document is written
  p3Ids?: string[];    // NOMODEL_BY_KIND: the [[p3]] record's ids, where the end is nomodel and has one
  exactStrict?: End;   // EXACT_STRICT_DEFAULT: a control's exact strict finals end, beside the default end this document states
  exactDefaults?: Record<string, string>; // EXACT_STRICT_DEFAULT: that default end's defaults
}

// ---------------------------------------------------------------- the default-mode end

// The entry's default tables: its [default], or each table of its [[default]]; empty where none.
function defaultsOf(entry: Record<string, unknown>): Record<string, unknown>[] {
  const d = entry.default;
  if (Array.isArray(d)) return d.filter((t) => typeof t === "object" && t !== null) as Record<string, unknown>[];
  if (typeof d === "object" && d !== null) return [d as Record<string, unknown>];
  return [];
}

// default_end split into its one end key and its readings table (../SCHEMA.md 2.3).
function defaultEndOf(value: unknown, where: string): { end: End; readings: Record<string, string> } {
  const t = { ...table(value, where) };
  const readings = t.readings;
  delete t.readings;
  if (typeof readings !== "object" || readings === null || Array.isArray(readings)
    || Object.keys(readings).length === 0 || !Object.values(readings).every((r) => typeof r === "string")) {
    throw new Refusal(`${where}.readings: not a non-empty table of parameter = reading`);
  }
  return { end: endOf(t, where), readings: readings as Record<string, string> };
}

// A row of KCore's open-point registry (kcore/open-points.toml's [[parameter]]), as read here.
type RegistryRow = { name?: unknown; entry?: unknown; point?: unknown; status?: unknown; default?: unknown; policy?: unknown; picks?: unknown };

// The registry's rows: $KORE_IN_K_OPEN_POINTS, else kcore/open-points.toml at the checkout's root,
// as tools/check.py locates it (../SCHEMA.md 5, cause 4). Refused where the file is absent.
function registryFile(): string {
  return process.env.KORE_IN_K_OPEN_POINTS ?? path.join(corpusRoot, "..", "..", "..", "kcore", "open-points.toml");
}
function registryRows(): RegistryRow[] {
  const file = registryFile();
  if (!fs.existsSync(file)) throw new Refusal(`${file}: no open-point registry (${DEFAULT_END_DECIDED})`);
  const rows = readToml(file).parameter;
  return Array.isArray(rows) ? rows.filter((r) => typeof r === "object" && r !== null) as RegistryRow[] : [];
}

// DEFAULT_END_DECIDED: the registry's decided rows of the ids of `open`, by parameter name, where
// each id has exactly one row, of no point, decided; undefined where some id has none decided (no
// row, an undecided row) or rows of several points, so that no decision covers the open end.
function decidedRowsOf(open: string[], rows: RegistryRow[]): Map<string, RegistryRow> | undefined {
  const want = new Map<string, RegistryRow>();
  for (const id of open) {
    const mine = rows.filter((r) => r.entry === id);
    if (mine.length !== 1 || mine[0].point !== undefined || mine[0].status !== "decided" || typeof mine[0].name !== "string") return undefined;
    want.set(mine[0].name, mine[0]);
  }
  return want;
}

// DEFAULT_END_DECIDED: refuses where `readings` does not name exactly the decided defaults `want`:
// a row's parameter missing, a reading that is not its row's `default` (or, at a row with a
// `policy`, one of its `picks` or the policy's own name, DEFAULT_END_POLICY), or a parameter of no
// such row. The refusal names the entry, the row and the reading.
function checkDecidedReadings(want: Map<string, RegistryRow>, readings: Record<string, string>, where: string): void {
  for (const [name, row] of want) {
    const reading = readings[name];
    const decision = typeof row.default === "string" ? `default ${row.default}` : `policy ${String(row.policy)} (picks ${JSON.stringify(row.picks)})`;
    if (reading === undefined) throw new Refusal(`${where} ruling.kore.default_end.readings: no reading of the registry row ${name} (entry ${String(row.entry)}, ${decision}), which decides an id of the open end (${DEFAULT_END_DECIDED})`);
    const agrees = typeof row.default === "string"
      ? reading === row.default
      : typeof row.policy === "string" && (reading === row.policy || (Array.isArray(row.picks) && row.picks.includes(reading)));
    if (!agrees) throw new Refusal(`${where} ruling.kore.default_end.readings: ${name} = ${reading}, against the registry row ${name} (entry ${String(row.entry)}, ${decision}) (${DEFAULT_END_DECIDED})`);
  }
  for (const name of Object.keys(readings)) {
    if (!want.has(name)) throw new Refusal(`${where} ruling.kore.default_end.readings: ${name} = ${readings[name]} is the decided default of no id of the open end (${DEFAULT_END_DECIDED})`);
  }
}

// DEFAULT_MODE_DOCUMENT and DEFAULT_END_DECIDED: the end of an entry's no-hypothesis document, and
// whether it is default_end. `where` names the entry's file; `rows` gives the registry's rows, read
// only at an entry with no [default] whose strict end is open.
function noHypothesisEnd(entry: Record<string, unknown>, where: string, rows: () => RegistryRow[]): { end: End; defaultMode: boolean; decided?: true } {
  const kore = table(table(entry.ruling ?? {}, `${where} ruling`).kore, `${where} ruling.kore`);
  const strict = endOf(kore.end, `${where} ruling.kore.end`);
  const stated = kore.default_end === undefined ? undefined : defaultEndOf(kore.default_end, `${where} ruling.kore.default_end`);
  if (stated !== undefined && strict.open === undefined) throw new Refusal(`${where} ruling.kore.default_end: beside an end that is not open (../SCHEMA.md 2.3)`);
  if (defaultsOf(entry).length > 0) return stated === undefined ? { end: strict, defaultMode: false } : { end: stated.end, defaultMode: true };
  if (strict.open === undefined) return { end: strict, defaultMode: false };
  const want = decidedRowsOf(strict.open, rows());
  if (want === undefined) return { end: strict, defaultMode: false };
  if (stated === undefined) {
    throw new Refusal(`${where}: every id of the open end is decided by the registry (${[...want.keys()].join(", ")}), and no [ruling.kore.default_end] states the end under those defaults (${DEFAULT_END_DECIDED})`);
  }
  checkDecidedReadings(want, stated.readings, where);
  return { end: stated.end, defaultMode: true, decided: true };
}

// CASE_DEFAULT_END: the end of a case's no-hypothesis document, and whether it is default_end. A case
// has no [default] of its own: the defaults it is under are its points' entries', which default_end's
// `readings` names; a case whose points are all undecided states no default_end and keeps its strict
// end. A default_end beside an end that is not open is refused, as for an entry. At an open end the
// registry (`rows`, read only there) decides, as DEFAULT_END_DECIDED does for an entry with no
// [default]: every open id decided, default_end must be stated and name exactly those defaults
// (checkDecidedReadings); an open id with no decided default and a default_end beside it is refused.
function caseEnd(entry: Record<string, unknown>, where: string, rows: () => RegistryRow[]): { end: End; defaultMode: boolean } {
  const kore = table(table(entry.ruling ?? {}, `${where} ruling`).kore, `${where} ruling.kore`);
  const strict = endOf(kore.end, `${where} ruling.kore.end`);
  const stated = kore.default_end === undefined ? undefined : defaultEndOf(kore.default_end, `${where} ruling.kore.default_end`);
  if (stated !== undefined && strict.open === undefined) throw new Refusal(`${where} ruling.kore.default_end: beside an end that is not open (../SCHEMA.md 2.3)`);
  if (strict.open === undefined) return { end: strict, defaultMode: false };
  const want = decidedRowsOf(strict.open, rows());
  if (want === undefined) {
    if (stated === undefined) return { end: strict, defaultMode: false };
    throw new Refusal(`${where} ruling.kore.default_end: an id of the open end has no one decided registry row, so the case's points are not decided (${CASE_DEFAULT_END})`);
  }
  if (stated === undefined) {
    throw new Refusal(`${where}: every id of the open end is decided by the registry (${[...want.keys()].join(", ")}), and no [ruling.kore.default_end] states the end under those defaults (${CASE_DEFAULT_END})`);
  }
  checkDecidedReadings(want, stated.readings, where);
  return { end: stated.end, defaultMode: true };
}

// LLVM_END_FROM_HASKELL: two canonical texts are one AST where they hold the same modules in order
// and, in each, the same sentences in order, each pair equal by the binding's koreSentencesEqual
// (nothing dropped). Both texts are in krs-gate kore-canonicalize's sentence order, so the order is
// the canonical form's, never the kompile's.
function oneAst(binding: Binding, a: ReturnType<Binding["KoreDefinition"]["parse"]>, b: ReturnType<Binding["KoreDefinition"]["parse"]>): boolean {
  if (JSON.stringify(a.moduleNames()) !== JSON.stringify(b.moduleNames())) return false;
  const sa = a.sentences(), sb = b.sentences();
  if (sa.length !== sb.length) return false;
  return sa.every((s, i) => s.module === sb[i].module && binding.koreSentencesEqual(s.sentence, sb[i].sentence));
}

// A case's main module: the --main-module of its haskell row in ../kompiled.toml, keyed (id, backend) (plumbing over the row's
// command line, a TOML string), or undefined where it has no row or the row names none.
function caseMainModule(rows: Record<string, unknown>[], id: string): string | undefined {
  const row = rows.find((r) => r.id === id && r.backend === "haskell");
  if (row === undefined || typeof row.command !== "string") return undefined;
  const args = row.command.split(" ");
  const i = args.indexOf("--main-module");
  return i >= 0 && i + 1 < args.length ? args[i + 1] : undefined;
}

// ENDS_AGREE. `canonicalTerm` reads a finals pattern as its canonical term; it is called only where
// both ends are finals.
function endsAgree(a: End, b: End, canonicalTerm: (pattern: string, where: string) => Kast, kastDiff: (x: Kast, y: Kast) => unknown, where: string): boolean {
  const key = (e: End): string => Object.keys(e).filter((k) => (e as Record<string, unknown>)[k] !== undefined)[0];
  if (key(a) !== key(b)) return false;
  if (a.open !== undefined) return JSON.stringify(a.open) === JSON.stringify(b.open);
  if (a.finals === undefined) return JSON.stringify(a) === JSON.stringify(b);
  const left = a.finals.map((p, i) => canonicalTerm(p, `${where} left finals[${i}]`));
  const right = (b.finals as string[]).map((p, i) => canonicalTerm(p, `${where} right finals[${i}]`));
  if (left.length !== right.length) return false;
  const used = new Set<number>();
  return left.every((l) => {
    const j = right.findIndex((r, k) => !used.has(k) && kastDiff(l, r) === null);
    if (j < 0) return false;
    used.add(j);
    return true;
  });
}

// One entry's outcome under DEFAULT_END_RESTATES: none (no default, or no default_end), unchecked
// (with why), agrees, or a mismatch (with the default and both ends).
type Restatement =
  | { kind: "none" }
  | { kind: "unchecked"; why: string }
  | { kind: "agrees"; reading: string }
  | { kind: "mismatch"; parameter: string; reading: string; defaultEnd: End; readingEnd: End };

function restatement(entry: Record<string, unknown>, where: string, agree: (a: End, b: End, where: string) => boolean): Restatement {
  const own = defaultsOf(entry);
  const kore = table(table(entry.ruling ?? {}, `${where} ruling`).kore ?? {}, `${where} ruling.kore`);
  if (own.length === 0 || kore.default_end === undefined) return { kind: "none" };
  const stated = defaultEndOf(kore.default_end, `${where} ruling.kore.default_end`);
  const parameters = Object.keys(stated.readings).sort();
  const mine = new Map(own.map((d) => [d.parameter as string, d]));
  const ownParameters = parameters.filter((p) => mine.has(p));
  if (ownParameters.length !== 1) {
    return { kind: "unchecked", why: `default_end is stated under ${parameters.length} readings (${parameters.join(", ")}), ${ownParameters.length} of them the entry's own default's; a reading's end restates one, of the entry's own default` };
  }
  const parameter = ownParameters[0];
  // DEFAULT_END_UNDER_A_READING: the readings of other entries' defaults beside the entry's own.
  const others = parameters.filter((p) => p !== parameter);
  const reading = stated.readings[parameter];
  const d = mine.get(parameter) as Record<string, unknown>;
  const allowed = typeof d.reading === "string" ? [d.reading] : Array.isArray(d.picks) ? d.picks : [];
  // DEFAULT_END_POLICY: the policy's own name (k-rust-a8, 2026-11-30). The end is the decided
  // default's, whichever pick each instance takes, so no one pick's [reading.kore.end] is its
  // comparand: named unchecked, before any [[reading]] is looked up.
  const policy = typeof d.reading !== "string" && typeof d.policy === "string" ? d.policy : undefined;
  if (policy !== undefined && reading === policy) {
    return { kind: "unchecked", why: `default_end is stated under the policy ${policy} itself, not one of its picks (${DEFAULT_END_POLICY})` };
  }
  if (!allowed.includes(reading)) throw new Refusal(`${where} ruling.kore.default_end.readings: ${parameter} = ${reading}, which is not the default's reading or a pick${policy !== undefined ? `, nor its policy ${policy}` : ""}`);
  const readings = Array.isArray(entry.reading) ? entry.reading as Record<string, unknown>[] : [];
  const r = readings.find((x) => x?.name === reading);
  if (r === undefined) throw new Refusal(`${where}: no [[reading]] named ${reading}`);
  const written = readingEndOf(r);
  if (written === undefined) {
    return { kind: "unchecked", why: `the reading ${reading} states no structured end ([reading.${READING_END}], in the form of [ruling.kore].end)` };
  }
  // TAKEN_NOMODEL: the reading's own ids, or an alias's target, the reading it takes
  const points = Array.isArray(r.points) ? (r.points as unknown[]).filter((p): p is string => typeof p === "string") : [];
  const ownIds = typeof r.same_as === "string" ? [r.same_as]
    : points.length === 0 ? [`kk:${entry.id}#${reading}`] : points.map((p) => `kk:${entry.id}/${p}#${reading}`);
  const readingEnd = endOf(written, `${where} reading ${reading}.${READING_END}`, ownIds);
  const below = readingDefaultEndOf(r);
  if (below !== undefined && readingEnd.open === undefined) {
    throw new Refusal(`${where} reading ${reading}.${READING_DEFAULT_END}: stands beside an open [reading.${READING_END}] only, and that end is not open (${DEFAULT_END_UNDER_A_READING})`);
  }
  if (others.length > 0) {
    // DEFAULT_END_UNDER_A_READING: default_end is also under other entries' defaults, which the
    // reading leaves open; it restates the reading's own default-mode end under those same readings.
    if (below === undefined) {
      return { kind: "unchecked", why: `default_end is stated under ${parameters.length} readings (${parameters.join(", ")}), and the reading ${reading} states no end under ${others.join(", ")} ([reading.${READING_DEFAULT_END}], ${DEFAULT_END_UNDER_A_READING})` };
    }
    const sub = defaultEndOf(below, `${where} reading ${reading}.${READING_DEFAULT_END}`);
    const theirs = Object.keys(sub.readings).sort();
    const same = theirs.length === others.length && others.every((p, i) => theirs[i] === p && sub.readings[p] === stated.readings[p]);
    if (!same) {
      throw new Refusal(`${where} reading ${reading}.${READING_DEFAULT_END}.readings: ${JSON.stringify(sub.readings)}, where ruling.kore.default_end's readings less ${parameter} are ${JSON.stringify(Object.fromEntries(others.map((p) => [p, stated.readings[p]])))} (${DEFAULT_END_UNDER_A_READING})`);
    }
    return agree(stated.end, sub.end, `${where} default_end against ${reading}'s default_end`)
      ? { kind: "agrees", reading }
      : { kind: "mismatch", parameter, reading, defaultEnd: stated.end, readingEnd: sub.end };
  }
  return agree(stated.end, readingEnd, `${where} default_end against ${reading}`)
    ? { kind: "agrees", reading }
    : { kind: "mismatch", parameter, reading, defaultEnd: stated.end, readingEnd };
}

// DEFAULT_END_POLICY_COUNTED: each parameter whose default is a policy (a default table with a
// `policy` and no `reading`), mapped to that policy's name, over the given entries' defaults.
function policiesOf(entries: Record<string, unknown>[]): Map<string, string> {
  const out = new Map<string, string>();
  for (const e of entries) {
    for (const d of defaultsOf(e)) {
      if (typeof d.parameter === "string" && typeof d.reading !== "string" && typeof d.policy === "string") out.set(d.parameter, d.policy);
    }
  }
  return out;
}

// DEFAULT_END_POLICY_COUNTED: the parameters, sorted, at which an entry's or case's default_end
// names the parameter's own policy; none where it states no default_end.
function policyNamed(entry: Record<string, unknown>, policies: Map<string, string>): string[] {
  const object = (v: unknown): Record<string, unknown> | undefined =>
    typeof v === "object" && v !== null && !Array.isArray(v) ? v as Record<string, unknown> : undefined;
  const readings = object(object(object(object(entry.ruling)?.kore)?.default_end)?.readings);
  if (readings === undefined) return [];
  return Object.keys(readings).filter((p) => policies.has(p) && readings[p] === policies.get(p)).sort();
}

// The summary line of DEFAULT_END_RESTATES, with DEFAULT_END_POLICY_COUNTED's counts.
function restatementSummary(c: { agreed: number; mismatches: number; unchecked: number; policyTexts: number; policyCases: number }): string {
  return `default_end restatements: ${c.agreed} agree, ${c.mismatches} mismatch, ${c.unchecked} unchecked (${DEFAULT_END_RESTATES}); `
    + `under a policy's own name: ${c.policyTexts} text entries, ${c.policyCases} cases (${DEFAULT_END_POLICY_COUNTED})`;
}

// The text an entry's finals are read against for canonical forms: its one .kore file, a
// definition; else a case's kore.txt, an excerpt (EXCERPT_TEXT); undefined where it has neither.
type TextRef = { file: string; excerpt: boolean };
function entryText(entry: Record<string, unknown>, dir: string): TextRef | undefined {
  const files = (typeof entry.text === "object" && entry.text !== null ? (entry.text as Record<string, unknown>).files : undefined);
  const kore = Array.isArray(files) ? files.filter((f) => typeof f === "string" && f.endsWith(".kore")) : [];
  if (kore.length === 1) return { file: path.join(dir, kore[0] as string), excerpt: false };
  return fs.existsSync(path.join(corpusRoot, dir, "kore.txt")) ? { file: path.join(dir, "kore.txt"), excerpt: true } : undefined;
}

class Refusal extends Error {}

const corpusRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..", "..");

function usage(message: string): never {
  process.stderr.write(`expect.ts: ${message}\n`);
  process.stderr.write("usage: expect.ts --binding BINDING --definition DIR [--check | --canonical] | expect.ts --self-test [--binding BINDING --definition DIR]\n");
  process.exit(2);
}

// TOML is read by Python's tomllib (plumbing over TOML: no KORE is read here), one process for all
// the corpus's TOML files at once (prefetchToml): a process per file made a run's time that of a few
// hundred process starts, minutes at nice 19 on a loaded host. Each file is read in the batch as
// readTomlOne reads it alone; a file the batch did not read (none prefetched, or one tomllib refuses)
// is read alone, so its error is the one a single read gives. Every call parses afresh.
const TOML_ONE = "import json, sys, tomllib\nwith open(sys.argv[1], 'rb') as f:\n    json.dump(tomllib.load(f), sys.stdout)\n";
const TOML_MANY = "import json, sys, tomllib\nout = {}\nfor p in sys.argv[1:]:\n    try:\n        with open(p, 'rb') as f:\n            out[p] = json.dumps(tomllib.load(f))\n    except Exception:\n        pass\njson.dump(out, sys.stdout)\n";
const tomlRead = new Map<string, string>();

function readTomlOne(file: string): Record<string, unknown> {
  return JSON.parse(execFileSync("python3", ["-I", "-c", TOML_ONE, file], { encoding: "utf8" }));
}

function readTomlMany(files: string[]): Map<string, string> {
  if (files.length === 0) return new Map();
  const out = JSON.parse(execFileSync("python3", ["-I", "-c", TOML_MANY, ...files], { encoding: "utf8", maxBuffer: 1 << 30 })) as Record<string, string>;
  return new Map(Object.entries(out));
}

function prefetchToml(files: string[]): void {
  const wanted = [...new Set(files.map((f) => path.resolve(f)))].filter((f) => !tomlRead.has(f) && fs.existsSync(f));
  for (const [file, json] of readTomlMany(wanted)) tomlRead.set(file, json);
}

// The TOML files a run reads: the read-table, every text's and case's entry.toml, and every
// malformed program's and control's end.toml.
function corpusTomlFiles(): string[] {
  const files = [path.join(corpusRoot, READINGS_TABLE)];
  for (const dir of ["texts", "cases"]) for (const name of sortedDirs(dir)) files.push(path.join(corpusRoot, dir, name, "entry.toml"));
  for (const dir of ["malformed", CONTROLS_DIR]) for (const name of sortedDirs(dir)) files.push(path.join(corpusRoot, dir, name, "end.toml"));
  return files;
}

function readToml(file: string): Record<string, unknown> {
  const json = tomlRead.get(path.resolve(file));
  return json === undefined ? readTomlOne(file) : JSON.parse(json);
}

function table(value: unknown, where: string): Record<string, unknown> {
  if (typeof value !== "object" || value === null || Array.isArray(value)) throw new Refusal(`${where}: not a table`);
  return value as Record<string, unknown>;
}

// `taken` holds the reading ids the end is under (TAKEN_NOMODEL): a control block's readings, each
// a read-table row's and so an existing reading (classify), or a [[reading]]'s own ids; none at a
// strict or a default-mode end.
// A plain-string nomodel is refused at every end, a control's and an entry's alike (NOMODEL_SET).
function endOf(value: unknown, where: string, taken: readonly string[] = []): End {
  const t = table(value, where);
  const keys = Object.keys(t);
  if (keys.length !== 1) throw new Refusal(`${where}: exactly one of finals, open, nomodel, refused, unsupported, unwritable, undetermined, found ${JSON.stringify(keys)}`);
  const key = keys[0];
  const v = t[key];
  if (key === "finals") {
    if (!Array.isArray(v) || !v.every((p) => typeof p === "string")) throw new Refusal(`${where}.finals: not a list of strings`);
    return { finals: v as string[] };
  }
  if (key === "open") {
    const ids = typeof v === "string" ? [v] : v;
    if (!Array.isArray(ids) || ids.length === 0 || !ids.every((id) => typeof id === "string" && FULL_ID.test(id))) {
      throw new Refusal(`${where}.open: not a full catalogue id or a non-empty list of them`);
    }
    if (new Set(ids).size !== ids.length) throw new Refusal(`${where}.open: an id listed twice`);
    return { open: [...(ids as string[])].sort() };
  }
  if (key === "nomodel") {
    if (typeof v === "string") {
      throw new Refusal(`${where}.nomodel: a plain string; a nomodel end is an array of distinct ids, a set, one id included: nomodel = ${JSON.stringify([v])} (${NOMODEL_SET})`);
    }
    const ids = v;
    if (!Array.isArray(ids) || ids.length === 0 || !ids.every((id) => typeof id === "string")) {
      throw new Refusal(`${where}.nomodel: not a non-empty array of ids (${NOMODEL_SET})`);
    }
    if (new Set(ids).size !== ids.length) throw new Refusal(`${where}.nomodel: an id listed twice (${NOMODEL_SET})`);
    for (const id of ids as string[]) {
      if (READING_ID.test(id)) {
        if (!taken.includes(id)) {
          throw new Refusal(`${where}.nomodel: ${id} is a reading id, and the end is ${taken.length === 0 ? "under no reading" : `under ${[...taken].sort().join(", ")} only`} (${TAKEN_NOMODEL})`);
        }
      } else if (!FULL_ID.test(id)) {
        throw new Refusal(`${where}.nomodel: ${JSON.stringify(id)} is not a full catalogue id`);
      }
    }
    return { nomodel: [...(ids as string[])].sort() };
  }
  if (key === "refused") {
    if (typeof v !== "string" || !FULL_ID.test(v)) throw new Refusal(`${where}.${key}: not a full catalogue id`);
    return { refused: v };
  }
  if (key === "unsupported") {
    if (typeof v !== "string" || !isTicketName(v)) throw new Refusal(`${where}.unsupported: not a ticket name`);
    return { unsupported: v };
  }
  if (key === "unwritable") {
    // a table of exactly sort and entry (../SCHEMA.md 2.3). The sort is kept as written, a String of
    // kore.k's answer (sortText); it is not read as KORE here.
    const u = table(v, `${where}.unwritable`);
    const ks = Object.keys(u).sort();
    if (ks.length !== 2 || ks[0] !== "entry" || ks[1] !== "sort") throw new Refusal(`${where}.unwritable: exactly the keys sort and entry, found ${JSON.stringify(Object.keys(u))}`);
    if (typeof u.sort !== "string" || u.sort.length === 0) throw new Refusal(`${where}.unwritable.sort: not a non-empty string`);
    if (typeof u.entry !== "string" || !UNWRITABLE_ENTRY.test(u.entry)) throw new Refusal(`${where}.unwritable.entry: not a full catalogue id, alone or with a part "(N)"`);
    return { unwritable: { sort: u.sort, entry: u.entry } };
  }
  if (key === "undetermined") {
    const u = table(v, `${where}.undetermined`);
    const ks = Object.keys(u);
    if (ks.length !== 1 || ks[0] !== "entry" || typeof u.entry !== "string") {
      throw new Refusal(`${where}.undetermined: a table of the one key entry, a string (${UNDETERMINED_END})`);
    }
    if (u.entry !== UNDETERMINED_ENTRY) throw new Refusal(`${where}.undetermined.entry: ${u.entry}, not ${UNDETERMINED_ENTRY} (${UNDETERMINED_END})`);
    return { undetermined: u.entry };
  }
  throw new Refusal(`${where}: unknown key ${key}`);
}

function sortedDirs(dir: string): string[] {
  return fs.readdirSync(path.join(corpusRoot, dir), { withFileTypes: true })
    .filter((e) => e.isDirectory())
    .map((e) => e.name)
    .sort();
}

// ---------------------------------------------------------------- the hypotheses

// One row of the read-table: the hypothesis id, the open point it is of, and its entry and reading,
// each a whole name; at an entry of several points (../SCHEMA.md 2.4, "Several points"), also
// `at`, the entry's name of the point, one of the reading's `points`, the point being entry/at.
interface Hypothesis {
  id: string;
  point: string;
  entry: string;
  reading: string;
  at?: string;
}

// Whether an entry (its entry.toml, parsed) is of several open points (../SCHEMA.md 2.4, "Several
// points"): its default is [[default]], or a [[reading]] of it has points.
function severalPoints(e: Record<string, unknown>): boolean {
  const readings = Array.isArray(e.reading) ? (e.reading as Record<string, unknown>[]) : [];
  return Array.isArray(e.default) || readings.some((r) => r !== null && typeof r === "object" && "points" in r);
}

// One row of the read-table checked against its entry `e` (its entry.toml, parsed). The reading is
// one of the entry's [[reading]] names. At an entry of one point the id is "kk:" + entry + "#" +
// reading. At an entry of several the point is entry + "/" + p for a p of the reading's points, and
// the id is "kk:" + entry + "/" + p + "#" + reading (../SCHEMA.md 2.4, "Reading ids"): both composed
// from the row's fields and the entry's points, never cut out of an id; a reading there with no
// points is of no point yet, and has no row.
function hypothesisOf(row: Record<string, string>, e: Record<string, unknown>, where: string): Hypothesis {
  const { id, entry, reading, point } = row;
  if (e.id !== entry) throw new Refusal(`${where}: texts/${entry}/entry.toml has another id`);
  const readings = Array.isArray(e.reading) ? (e.reading as Record<string, unknown>[]) : [];
  const r = readings.find((x) => x?.name === reading);
  if (r === undefined) throw new Refusal(`${where}: ${reading} is no [[reading]] name of texts/${entry}`);
  if (!severalPoints(e)) {
    if (id !== `kk:${entry}#${reading}`) throw new Refusal(`${where}: id is not "kk:" + entry + "#" + reading`);
    return { id, point, entry, reading };
  }
  const points = Array.isArray(r.points) ? (r.points as unknown[]).filter((p): p is string => typeof p === "string") : [];
  if (points.length === 0) throw new Refusal(`${where}: ${reading} is a reading of no point of texts/${entry}, an entry of several points, so it has no row`);
  const at = points.find((p) => point === `${entry}/${p}`);
  if (at === undefined) {
    throw new Refusal(`${where}: point is not entry + "/" + one of ${reading}'s points (${points.join(", ")}), texts/${entry} being an entry of several points`);
  }
  if (id !== `kk:${entry}/${at}#${reading}`) throw new Refusal(`${where}: id is not "kk:" + entry + "/" + ${at} + "#" + reading`);
  return { id, point, entry, reading, at };
}

// The read-table, its rows checked against their catalogue entries.
function readingsTable(): Map<string, Hypothesis> {
  const file = path.join(corpusRoot, READINGS_TABLE);
  if (!fs.existsSync(file)) throw new Refusal(`${READINGS_TABLE}: no such file`);
  const doc = readToml(file);
  const keys = Object.keys(doc);
  if (JSON.stringify(keys) !== JSON.stringify(["hypothesis"])) throw new Refusal(`${READINGS_TABLE}: its one key is hypothesis, found ${JSON.stringify(keys)}`);
  const rows = doc.hypothesis;
  if (!Array.isArray(rows) || rows.length === 0) throw new Refusal(`${READINGS_TABLE}: hypothesis is not a non-empty list`);
  const out = new Map<string, Hypothesis>();
  rows.forEach((value, i) => {
    const where = `${READINGS_TABLE} hypothesis[${i}]`;
    const row = table(value, where);
    if (JSON.stringify(Object.keys(row).sort()) !== JSON.stringify(["entry", "id", "point", "reading"])) {
      throw new Refusal(`${where}: keys must be id, entry, reading and point, found ${JSON.stringify(Object.keys(row))}`);
    }
    for (const k of ["id", "entry", "reading", "point"]) {
      if (typeof row[k] !== "string" || row[k] === "") throw new Refusal(`${where}.${k}: not a non-empty string`);
    }
    const { id, entry } = row as Record<string, string>;
    if (out.has(id)) throw new Refusal(`${where}: ${id} listed twice`);
    const entryFile = path.join(corpusRoot, "texts", entry, "entry.toml");
    if (!fs.existsSync(entryFile)) throw new Refusal(`${where}: no catalogue entry texts/${entry}`);
    out.set(id, hypothesisOf(row as Record<string, string>, readToml(entryFile), where));
  });
  return out;
}

// The hypotheses a block declares, checked against the read-table: the ids admitted, in code-unit
// order, with the block's document name (END_BLOCKS), or `inadmissible` where one is unknown
// (UNKNOWN_HYPOTHESIS) or two name one point (READINGS_INADMISSIBLE). An id listed twice is refused.
type Readings = { readings: string[]; document: string } | { inadmissible: string };

function readingIds(value: unknown, where: string): string[] {
  if (!Array.isArray(value) || !value.every((v) => typeof v === "string")) throw new Refusal(`${where}: not a list of hypothesis ids`);
  const ids = value as string[];
  if (new Set(ids).size !== ids.length) throw new Refusal(`${where}: an id listed twice (readings are a set)`);
  return ids;
}

// A hypothesis's part of a document's name (README.md (b), "Documents"), from the row's fields:
// entry.reading at an entry of one point, entry.at.reading at an entry of several, where one reading
// (rest) is of several points and its rows would otherwise give one name.
function documentPart(r: Hypothesis): string {
  return r.at === undefined ? `${r.entry}.${r.reading}` : `${r.entry}.${r.at}.${r.reading}`;
}

function classify(tableOf: Map<string, Hypothesis>, value: unknown, where: string): Readings {
  const ids = readingIds(value, where);
  const points = new Map<string, string>();
  for (const id of ids) {
    const row = tableOf.get(id);
    if (row === undefined) return { inadmissible: `unknown hypothesis ${id} (${UNKNOWN_HYPOTHESIS})` };
    const other = points.get(row.point);
    if (other !== undefined) return { inadmissible: `${other} and ${id} are of one open point, ${row.point}` };
    points.set(row.point, id);
  }
  const sorted = [...ids].sort();
  const document = sorted.length === 0
    ? STRICT_DOCUMENT
    : `kore-k.${sorted.map((id) => documentPart(tableOf.get(id) as Hypothesis)).join("+")}.toml`;
  return { readings: sorted, document };
}

// A control's end.toml keys: module, argument, end, and optionally module_absent = true,
// default_end (CONTROL_DEFAULT_END), [[p3]] records (P3_RECORD) and [[count_release]] records
// (COUNT_RELEASE in native/tools/countopen.ts, which checks them: each names one rewrite axiom of the
// text with its reason, states no end, and moves no document). `readings` outside a block is refused
// here (END_BLOCKS).
function controlKeys(doc: Record<string, unknown>, where: string): void {
  const keys = Object.keys(doc).filter((k) => k !== "module_absent" && k !== "default_end" && k !== "p3" && k !== "count_release").sort();
  if (JSON.stringify(keys) !== JSON.stringify(["argument", "end", "module"])) {
    throw new Refusal(`${where}: keys must be module, argument (${CONTROLS_ARGUE_THEIR_END}) and [[end]] blocks (${END_BLOCKS}), and optionally module_absent, default_end (${CONTROL_DEFAULT_END}), [[p3]] records (P3_RECORD) and [[count_release]] records (COUNT_RELEASE, countopen.ts), found ${JSON.stringify(Object.keys(doc))}`);
  }
  if (doc.module_absent !== undefined && doc.module_absent !== true) throw new Refusal(`${where}: module_absent is written only as true (${MODULE_ABSENT})`);
  if (doc.module_absent !== undefined && doc.default_end !== undefined) throw new Refusal(`${where}: default_end beside module_absent, whose every end is refused (${MODULE_ABSENT})`);
}

// CONTROL_DEFAULT_END (k-rust-a8's ruling (2), 2026-11-29): a control's end.toml may state a
// top-level [default_end] beside its [[end]] blocks: one end key and `defaults`, the table
// parameter = reading of the registry's decided readings that end is taken under (at a policy, a pick
// or the policy's own name, END_DEFAULTS below). The strict block
// then states what the text settles, an open end; the strict document (readings{}()) is written
// from default_end, since kore.k's no-hypothesis run answers each decided point's default, as an
// entry's is (DEFAULT_MODE_DOCUMENT). The defaults then stand in default_end only: the strict block
// stating its own `defaults` beside it is refused, and so is a default_end beside a strict end that
// is neither open, unsupported nor finals. An unsupported strict end (k-rust-a8's ruling on KCore's ENDCHECK
// rerun, 2026-12-05; controls/c20-ends-undecided) is the interim ticket where whether the readings'
// ends differ is a fact the text leaves unstated: the strict end is then neither open nor a value,
// and a decided policy's pick still gives the default mode one end. A strict nomodel, refused,
// undetermined or unwritable end states that the text settles the end, so no default stands beside
// it. A strict finals end may have one beside it, by EXACT_STRICT_DEFAULT (below). The
// rule CONTROL_DEPART_END (k-rust-a8, 2026-11-29), which admitted a default_end
// beside a settled strict end where a registry departure at a settled point decided it, is removed
// (a8, 2026-11-30): its one user, controls/c505-floatslice-t140-inexact-sum, is open on
// kk:t804-float-inexact-arithmetic since KCore's rel61, and no departure decides an alternative only
// an implementation shows. The shape is checked here; tools/check.py checks `defaults` against the
// registry.
const CONTROL_DEFAULT_END =
  "a control's [default_end] (one end key and defaults) is its strict document's end, beside a strict block that states no defaults and whose end is open, unsupported where whether the readings' ends differ is undecided, or exact finals (EXACT_STRICT_DEFAULT)";

// EXACT_STRICT_DEFAULT (DEEPREVIEW Q23 (a), a8, 2026-12-11; ../SCHEMA.md 2.3, "The default-mode end").
// The strict end is the most decided list that the theory with no open point decided fixes. Where a
// decided reading names a value that this theory leaves unnamed (t716's least-first, t143's
// abs-positive-zero, t469's empty-no-value), the strict end is exact finals that hold the unnamed
// application, and the end under the registry's decisions is a more decided list. A control then
// states both: its strict block's finals and a [default_end] whose finals hold in every model of
// those decisions. The strict finals are read as every written end is (WRITTEN_END), though no
// document states them. The default end must differ from the strict end by meaning (ENDS_AGREE
// through the binding). Where the two agree, the strict end is the default-mode end too and is not
// repeated, so the control is refused, with one exception (a8, 2026-12-12, Q23FIN): a naming-only point
// (../../n1/n1met.ts's namingOnly) decided at its unnamed reading (t797's rest) is still a decision
// kore.k must compute, by not naming the value. A [default_end] that agrees with the exact strict end
// is admitted where every parameter its defaults records is such a point's, at that decided reading:
// the control witnesses the point (n1met, form naming). Any other parameter beside agreeing ends would
// claim a decision the end does not rest on, so a mixed table stays refused. Beside strict finals the
// default end is finals. That the
// default list holds in every model of the decisions it names is the control's argument; no
// normal form decides it, and no tool checks it.
const EXACT_STRICT_DEFAULT =
  "a control's [default_end] may stand beside an exact strict finals end, as finals that differ from the strict finals by meaning (ENDS_AGREE through the binding); where they agree it is not repeated (DEEPREVIEW Q23 (a)), unless every parameter its defaults records is a naming-only point's at its decided unnamed reading (Q23FIN)";

// P3_RECORD: a control's [[p3]] records, checked against its strict block's end and its default_end.
const P3_UNDER = ["strict", "default", "reading"];
const P3_POINT = /^kk:t[0-9]+(-[a-z0-9]+)+(\/[a-z0-9]+(-[a-z0-9]+)*)?$/;
const P3_EVIDENCE = ["argued", "certified", "proved", "unknown"];
function checkP3(value: unknown, strict: End | undefined, defaultEnd: End | undefined, where: string): Map<string, string[]> {
  const records = value === undefined ? [] : value;
  if (!Array.isArray(records)) throw new Refusal(`${where}: p3 is written as [[p3]] records (P3_RECORD)`);
  const sets = new Map<string, string>();
  const records_ = new Map<string, string[]>();
  records.forEach((r, i) => {
    const at = `${where}[${i}]`;
    const t = table(r, at);
    for (const k of Object.keys(t)) if (!["nomodel", "under", "evidence", "certificate", "point", "reading"].includes(k)) throw new Refusal(`${at}: unknown key ${k} (P3_RECORD)`);
    const ids = t.nomodel;
    if (!Array.isArray(ids) || ids.length === 0 || ids.some((id) => typeof id !== "string" || !(FULL_ID.test(id) || READING_ID.test(id))) || new Set(ids).size !== ids.length) {
      throw new Refusal(`${at}.nomodel: a non-empty array of distinct full ids (P3_RECORD)`);
    }
    if (typeof t.under !== "string" || !P3_UNDER.includes(t.under)) throw new Refusal(`${at}.under: one of ${P3_UNDER.join(", ")} (P3_RECORD)`);
    // P3_READING (a8, 2026-12-10, on N1B2): under "reading", the record names one reading of one open
    // point (`point`, the point's id as n1met writes it; `reading`, the reading's name) and claims the
    // text has no model under that reading. No run of kore.k is under it, so it stands beside no end of
    // the control's and moves no document; n1met reads it (a p3-only point's non-default readings,
    // n1/INERT.toml).
    let key: string = t.under;
    if (t.under === "reading") {
      if (typeof t.point !== "string" || !P3_POINT.test(t.point)) throw new Refusal(`${at}.point: a point id, kk:<entry>[/<point>] (P3_READING)`);
      if (typeof t.reading !== "string" || !READING_ID.test(`${t.point}#${t.reading}`)) throw new Refusal(`${at}.reading: a reading's name (P3_READING)`);
      key = `reading:${t.point}#${t.reading}`;
    } else if (t.point !== undefined || t.reading !== undefined) {
      throw new Refusal(`${at}: point and reading are written exactly where under is reading (P3_READING)`);
    }
    if (sets.has(key)) throw new Refusal(`${at}: a second record under ${key} (P3_RECORD)`);
    if (typeof t.evidence !== "string" || !P3_EVIDENCE.includes(t.evidence)) throw new Refusal(`${at}.evidence: one of ${P3_EVIDENCE.join(", ")} (P3_RECORD)`);
    if ((t.evidence === "certified") !== (typeof t.certificate === "string" && t.certificate !== "")) throw new Refusal(`${at}: certificate is written exactly where evidence is certified (P3_RECORD)`);
    sets.set(key, JSON.stringify([...ids].sort()));
    records_.set(key, [...ids].sort());
  });
  const needs: [string, End | undefined][] = [["strict", strict], ["default", defaultEnd]];
  for (const [under, end] of needs) {
    if (end?.nomodel === undefined) continue;
    if (sets.get(under) !== JSON.stringify([...end.nomodel].sort())) throw new Refusal(`${where}: the ${under} end is nomodel ${JSON.stringify(end.nomodel)}, and no [[p3]] record under ${under} states that set (P3_RECORD)`);
  }
  return records_;
}

// ENTRY_P3: an entry's or a case's [[ruling.kore.p3]] records, checked as a control's against its end and its
// stated default_end; the ids of the record under the run of the end its document states, where that end
// is nomodel.
function entryP3(entry: Record<string, unknown>, end: End, defaultMode: boolean, where: string): string[] | undefined {
  const kore = table(table(entry.ruling ?? {}, `${where} ruling`).kore, `${where} ruling.kore`);
  const strict = endOf(kore.end, `${where} ruling.kore.end`);
  const stated = kore.default_end === undefined ? undefined : defaultEndOf(kore.default_end, `${where} ruling.kore.default_end`).end;
  const records = checkP3(kore.p3, strict, stated, `${where} ruling.kore.p3`);
  return end.nomodel === undefined ? undefined : records.get(defaultMode ? "default" : "strict");
}

// NOMODEL_BY_KIND: the non-empty subsets of a record's ids, the whole set first, then by size down,
// each in code-unit order and the subsets of one size in the order of their ids.
const NOMODEL_SUBSETS_MAX = 8;
function nomodelSubsets(ids: string[], where: string): string[][] {
  const sorted = [...ids].sort();
  if (sorted.length > NOMODEL_SUBSETS_MAX) throw new Refusal(`${where}: a [[p3]] record of ${sorted.length} ids, over ${NOMODEL_SUBSETS_MAX} (NOMODEL_BY_KIND)`);
  const out: string[][] = [];
  for (let mask = 1; mask < 1 << sorted.length; mask++) out.push(sorted.filter((_, i) => (mask & (1 << i)) !== 0));
  const key = (xs: string[]) => xs.join("\u0000");
  return out.sort((a, b) => b.length - a.length || (key(a) < key(b) ? -1 : key(a) > key(b) ? 1 : 0));
}

function controlDefaultEnd(value: unknown, strict: Block, where: string): End {
  const t = { ...table(value, where) };
  if (t.defaults === undefined) throw new Refusal(`${where}: no defaults (${CONTROL_DEFAULT_END})`);
  defaultsOfBlock(t.defaults, `${where}.defaults`);
  delete t.defaults;
  if (strict.defaults !== undefined) throw new Refusal(`${where}: beside defaults on the strict block; they stand in default_end only (${CONTROL_DEFAULT_END})`);
  if (strict.end.open !== undefined || strict.end.unsupported !== undefined) return endOf(t, where);
  if (strict.end.finals === undefined) throw new Refusal(`${where}: beside a strict end that is neither open, unsupported nor finals (${CONTROL_DEFAULT_END})`);
  const end = endOf(t, where);
  if (end.finals === undefined) throw new Refusal(`${where}: beside an exact strict finals end, the default end is finals (${EXACT_STRICT_DEFAULT})`);
  return end;
}

// EXACT_STRICT_DEFAULT's comparison: why a default end beside an exact strict end is refused, where
// the two agree by meaning (`agree`, ENDS_AGREE) and its `defaults` are not all naming-only points'
// unnamed decisions (`unnamed`, parameter to decided reading), else undefined.
function exactStrictRepeats(strict: End, defaultEnd: End, agree: (a: End, b: End, where: string) => boolean, where: string, defaults: Record<string, string>, unnamed: Map<string, string>): string | undefined {
  if (!agree(strict, defaultEnd, where)) return undefined;
  const others = Object.entries(defaults).filter(([k, v]) => unnamed.get(k) !== v).map(([k]) => k);
  if (Object.keys(defaults).length > 0 && others.length === 0) return undefined;
  return `${where}: the [default_end] agrees by meaning with the exact strict end, which is then the default-mode end as well and is not repeated, its defaults recording ${others.join(", ")}, no naming-only point's unnamed decision (${EXACT_STRICT_DEFAULT})`;
}

// EXACT_STRICT_DEFAULT over the programs: each control document whose strict end is exact finals
// beside its default end, the two compared through the binding; one that agrees is refused unless its
// defaults are naming-only points' unnamed decisions alone (Q23FIN). The counts compared and, of
// them, agreeing.
function exactStrictCheck(binding: Binding, kore: ReturnType<Binding["RunnableDefinition"]["open"]>, progs: Program[]): { compared: number; agreeing: number } {
  const { points, entries } = openPoints((f) => readToml(f), registryFile());
  const unnamed = unnamedNamingParameters(points, entries);
  let compared = 0;
  let agreeing = 0;
  for (const p of progs) {
    if (p.exactStrict === undefined) continue;
    const reader = canonicalReader(binding, kore, { file: path.join(p.id, p.text), excerpt: false });
    let agreed = false;
    const why = exactStrictRepeats(p.exactStrict, p.end, (a, b, w) => (agreed = endsAgree(a, b, reader, binding.kastFirstDifference, w)), `${p.source} default_end`, p.exactDefaults ?? {}, unnamed);
    if (why !== undefined) throw new Refusal(why);
    compared++;
    if (agreed) agreeing++;
  }
  return { compared, agreeing };
}

// A control's blocks (END_BLOCKS), read from its end.toml's `end` value: each block's end and its
// readings as written; the shape is checked here, the readings against the read-table by classify.
// END_DEFAULTS (k-rust-a8's ruling 2, 2026-11-28): the strict block may state `defaults`, a table
// parameter = reading of the decided readings its end rests on (each a registry parameter's default
// reading, or the pick of its policy, or that policy's own name where the end rests on instances at
// which it picks differently: k-rust-a8, 2026-11-30), and `[[end.spurious]]` markers, each exactly `mutant` and
// `reason`, a kill of a decided parameter's alternative mutant that the end does not rest on. Neither
// is a hypothesis: `readings` stays the list a document is run under, and neither changes which
// documents are written or what they hold. Their shape is checked here; tools/check.py checks them
// against the registry and the kills.
interface Block {
  end: End;
  readings: string[];
  defaults?: Record<string, string>;
  spurious?: { mutant: string; reason: string }[];
}

const END_DEFAULTS = "a control's strict block may state defaults (parameter = reading) and [[end.spurious]] markers; neither is a hypothesis";

function defaultsOfBlock(value: unknown, where: string): Record<string, string> {
  if (typeof value !== "object" || value === null || Array.isArray(value)
    || Object.keys(value).length === 0 || !Object.values(value).every((r) => typeof r === "string" && r !== "")) {
    throw new Refusal(`${where}: not a non-empty table of parameter = reading (${END_DEFAULTS})`);
  }
  return value as Record<string, string>;
}

function spuriousOfBlock(value: unknown, where: string): { mutant: string; reason: string }[] {
  if (!Array.isArray(value) || value.length === 0) throw new Refusal(`${where}: not a non-empty array of [[end.spurious]] tables (${END_DEFAULTS})`);
  const out = value.map((v, i) => {
    const t = table(v, `${where}[${i}]`);
    const keys = Object.keys(t).sort();
    if (JSON.stringify(keys) !== JSON.stringify(["mutant", "reason"])
      || typeof t.mutant !== "string" || t.mutant === "" || typeof t.reason !== "string" || t.reason.trim() === "") {
      throw new Refusal(`${where}[${i}]: a marker is exactly a non-empty mutant and a non-empty reason (${END_DEFAULTS})`);
    }
    return { mutant: t.mutant, reason: t.reason };
  });
  if (new Set(out.map((s) => s.mutant)).size !== out.length) throw new Refusal(`${where}: a mutant marked twice (${END_DEFAULTS})`);
  return out;
}

function blocksOf(value: unknown, where: string): Block[] {
  if (!Array.isArray(value)) throw new Refusal(`${where}: a plain [end] table is refused; write [[end]] blocks (${END_BLOCKS})`);
  if (value.length === 0) throw new Refusal(`${where}: no [[end]] block (${END_BLOCKS})`);
  const blocks = value.map((v, i): Block => {
    const w = `${where}[${i}]`;
    const t = { ...table(v, w) };
    const readings = t.readings === undefined ? [] : readingIds(t.readings, `${w}.readings`);
    const defaults = t.defaults === undefined ? undefined : defaultsOfBlock(t.defaults, `${w}.defaults`);
    const spurious = t.spurious === undefined ? undefined : spuriousOfBlock(t.spurious, `${w}.spurious`);
    if ((defaults !== undefined || spurious !== undefined) && readings.length !== 0) {
      throw new Refusal(`${w}: defaults and spurious stand on the strict block only (${END_DEFAULTS})`);
    }
    delete t.readings;
    delete t.defaults;
    delete t.spurious;
    return { end: endOf(t, w, readings), readings, ...(defaults ? { defaults } : {}), ...(spurious ? { spurious } : {}) };
  });
  const strict = blocks.filter((b) => b.readings.length === 0).length;
  if (strict !== 1) throw new Refusal(`${where}: ${strict} strict blocks, exactly one is (${END_BLOCKS})`);
  const sets = blocks.map((b) => JSON.stringify([...b.readings].sort()));
  if (new Set(sets).size !== sets.length) throw new Refusal(`${where}: one set of readings in two blocks (${END_BLOCKS})`);
  return blocks;
}

// The READINGS input of a document: readings{}(..) of the ids, printed by the binding, read back at
// KorePattern by kore.k's grammar, and holding exactly the ids as the binding reads it back.
function readingsText(binding: Binding, kore: ReturnType<Binding["RunnableDefinition"]["open"]>, ids: string[], where: string): string {
  const term: KorePattern = { tag: "App", name: READINGS_SYMBOL, sorts: [], args: ids.map((value) => ({ tag: "String", value })) };
  const text = binding.printKore({ format: "KORE", version: 1, term });
  try {
    kore.parseProgram(text, { sort: "KorePattern" });
  } catch (e) {
    throw new Refusal(`${where}: kore.k's grammar does not read READINGS at KorePattern: ${e}`);
  }
  const back = binding.parseKore(text).kore.term;
  const values = (back.args ?? []).map((a) => (a.tag === "String" ? a.value : undefined));
  if (back.tag !== "App" || back.name !== READINGS_SYMBOL || JSON.stringify(values) !== JSON.stringify(ids)) {
    throw new Refusal(`${where}: READINGS does not read back as the hypotheses written`);
  }
  return text;
}

// ---------------------------------------------------------------- the programs

// WRITTEN_END over a program's end: its finals each in its own normal form, or undefined where the
// end is not `finals`. The start is the program's `start.kore`.
function finalsOf(binding: Binding, def: EndForms, module: string, id: string, end: End, where: string): string[] | undefined {
  if (end.finals === undefined) return undefined;
  return writtenFinals(binding, def, module, endStart(binding, def, module, path.join(id, "start.kore"), where), end.finals, where);
}

// The programs: entries with an end, then malformed programs with end.toml, then the controls, each
// sorted by name. `waiting` receives the program directories left unwritten (a case with no text or
// no start, an llvm text that is not the haskell text's AST), each with the rule; `refused` the controls READINGS_INADMISSIBLE leaves unwritten, each with why.
// `elsewhere` receives the entries REQUEST_IN_A_CONTROL leaves unwritten, each with its control.
function programs(binding: Binding, readingsOf: Map<string, Hypothesis>, waiting: Map<string, string>, refused: Map<string, string>, elsewhere: Map<string, string>, skipped: Map<string, string>): Program[] {
  const out: Program[] = [];
  let registryRead: RegistryRow[] | undefined;
  const registry = (): RegistryRow[] => (registryRead ??= registryRows());
  for (const name of sortedDirs("texts")) {
    const id = `texts/${name}`;
    const entryFile = path.join(corpusRoot, id, "entry.toml");
    if (!fs.existsSync(entryFile)) continue;
    const control = REQUESTS_IN_CONTROLS.get(name);
    if (control !== undefined) {
      const endFile = path.join(corpusRoot, control, "end.toml");
      if (!fs.existsSync(endFile) || readToml(endFile).module_absent !== true) {
        throw new Refusal(`${id}: ${REQUEST_IN_A_CONTROL}, and ${control}/end.toml with module_absent = true is not there`);
      }
      elsewhere.set(id, `${REQUEST_IN_A_CONTROL}: ${control}`);
      continue;
    }
    const entry = readToml(entryFile);
    const kore = (table(entry.ruling ?? {}, `${id}/entry.toml ruling`).kore);
    if (kore === undefined) continue;
    const end = table(kore, `${id}/entry.toml ruling.kore`).end;
    if (end === undefined) continue;
    const files = table(entry.text ?? {}, `${id}/entry.toml text`).files;
    if (!Array.isArray(files) || files.length !== 1 || typeof files[0] !== "string" || !files[0].endsWith(".kore")) {
      throw new Refusal(`${id}/entry.toml: an end needs one .kore file in [text].files`);
    }
    const def = binding.KoreDefinition.parse(read(path.join(id, files[0])));
    const modules = def.moduleNames();
    if (modules.length !== 1) throw new Refusal(`${id}/${files[0]}: ${modules.length} modules; the module is the text's one module`);
    const { end: parsed, defaultMode, decided } = noHypothesisEnd(entry, `${id}/entry.toml`, registry);
    const where = `${id}/entry.toml ruling.kore.${defaultMode ? "default_end" : "end"}`;
    const finals = finalsOf(binding, def, modules[0], id, parsed, where);
    const p3Ids = entryP3(entry, parsed, defaultMode, `${id}/entry.toml`);
    out.push({ id, document: STRICT_DOCUMENT, source: `${id}/entry.toml`, text: files[0], module: modules[0], end: parsed, finals, readings: [], defaultMode, ...(decided ? { decided } : {}), ...(p3Ids === undefined ? {} : { p3Ids }) });
  }
  const rows = (readToml(path.join(corpusRoot, "kompiled.toml")).entry ?? []) as Record<string, unknown>[];
  for (const name of sortedDirs(CASES_DIR)) {
    const id = `${CASES_DIR}/${name}`;
    const entryFile = path.join(corpusRoot, id, "entry.toml");
    if (!fs.existsSync(entryFile)) continue;
    const entry = readToml(entryFile);
    const kore = table(entry.ruling ?? {}, `${id}/entry.toml ruling`).kore;
    if (kore === undefined || table(kore, `${id}/entry.toml ruling.kore`).end === undefined) continue;
    const texts = Object.keys(CASE_TEXT).filter((b) => fs.existsSync(path.join(corpusRoot, id, CASE_TEXT[b])));
    if (texts.length === 0) {
      waiting.set(id, "CASE_TEXTS: no committed kompiled text");
      continue;
    }
    if (!texts.includes("haskell")) throw new Refusal(`${id}: an llvm text with no haskell text (${CASE_TEXTS})`);
    const module = caseMainModule(rows, name);
    if (module === undefined) throw new Refusal(`${id}: no ../kompiled.toml row naming --main-module (${CASE_TEXTS})`);
    const { end: parsed, defaultMode } = caseEnd(entry, `${id}/entry.toml`, registry);
    const p3Ids = entryP3(entry, parsed, defaultMode, `${id}/entry.toml`);
    const where = `${id}/entry.toml ruling.kore.${defaultMode ? "default_end" : "end"}`;
    const defs = new Map<string, ReturnType<Binding["KoreDefinition"]["parse"]>>();
    for (const backend of texts) {
      const text = CASE_TEXT[backend];
      const def = binding.KoreDefinition.parse(read(path.join(id, text)));
      if (!def.moduleNames().includes(module)) {
        throw new Refusal(`${id}/${text}: no module ${module} (${CASE_TEXTS})`);
      }
      defs.set(backend, def);
    }
    // The start is checked last, so that every check above runs on a case that waits for it.
    if (!fs.existsSync(path.join(corpusRoot, id, "start.kore"))) {
      waiting.set(id, "START_FROM_THE_BINDING: no start.kore");
      continue;
    }
    if (!texts.includes("llvm")) skipped.set(id, NO_LLVM_TEXT);
    else if (!oneAst(binding, defs.get("haskell")!, defs.get("llvm")!)) {
      waiting.set(`${id}/${CASE_DOCUMENT.llvm}`, `LLVM_END_FROM_HASKELL: the llvm text is not the haskell text's AST`);
      texts.splice(texts.indexOf("llvm"), 1);
    }
    for (const backend of texts) {
      const text = CASE_TEXT[backend];
      const finals = finalsOf(binding, defs.get(backend)!, module, id, parsed, `${where} (the ${backend} text)`);
      out.push({ id, document: CASE_DOCUMENT[backend], source: `${id}/entry.toml`, text, module, end: parsed, finals, readings: [], defaultMode, backend, ...(p3Ids === undefined ? {} : { p3Ids }) });
    }
  }
  for (const name of sortedDirs("malformed")) {
    const id = `malformed/${name}`;
    const endFile = path.join(corpusRoot, id, "end.toml");
    if (!fs.existsSync(endFile)) continue;
    const doc = readToml(endFile);
    const keys = Object.keys(doc).sort();
    if (JSON.stringify(keys) !== JSON.stringify(["end", "module"])) throw new Refusal(`${id}/end.toml: keys must be module and end, found ${JSON.stringify(keys)}`);
    if (typeof doc.module !== "string") throw new Refusal(`${id}/end.toml: module is not a string`);
    const text = `${name}.kore`;
    const def = binding.KoreDefinition.parse(read(path.join(id, text)));
    if (!def.moduleNames().includes(doc.module)) throw new Refusal(`${id}/${text}: no module ${doc.module}`);
    const where = `${id}/end.toml end`;
    const parsed = endOf(doc.end, where);
    const finals = finalsOf(binding, def, doc.module, id, parsed, where);
    out.push({ id, document: STRICT_DOCUMENT, source: `${id}/end.toml`, text, module: doc.module, end: parsed, finals, readings: [] });
  }
  for (const name of sortedDirs(CONTROLS_DIR)) {
    const id = `${CONTROLS_DIR}/${name}`;
    const endFile = path.join(corpusRoot, id, "end.toml");
    if (!fs.existsSync(endFile)) continue;
    const doc = readToml(endFile);
    controlKeys(doc, `${id}/end.toml`);
    const absent = doc.module_absent === true;
    if (typeof doc.module !== "string") throw new Refusal(`${id}/end.toml: module is not a string`);
    if (typeof doc.argument !== "string" || doc.argument.trim() === "") throw new Refusal(`${id}/end.toml: argument is not a non-empty string`);
    const module = doc.module;
    const argument = doc.argument.trim();
    const text = `${name}.kore`;
    const def = binding.KoreDefinition.parse(read(path.join(id, text)));
    const modules = def.moduleNames();
    if (!absent && !modules.includes(doc.module)) throw new Refusal(`${id}/${text}: no module ${doc.module}`);
    if (absent && modules.includes(doc.module)) throw new Refusal(`${id}/${text}: a module ${doc.module}, against ${MODULE_ABSENT}`);
    const blocks = blocksOf(doc.end, `${id}/end.toml end`);
    const defaultEnd = doc.default_end === undefined
      ? undefined
      : controlDefaultEnd(doc.default_end, blocks.find((b) => b.readings.length === 0)!, `${id}/end.toml default_end`);
    const p3 = checkP3(doc.p3, blocks.find((b) => b.readings.length === 0)?.end, defaultEnd, `${id}/end.toml p3`);
    blocks.forEach((block, i) => {
      const where = `${id}/end.toml end[${i}]`;
      if (absent && block.end.refused !== MODULE_ABSENT_ENTRY) throw new Refusal(`${where}: not refused = "${MODULE_ABSENT_ENTRY}" (${MODULE_ABSENT})`);
      const hyps = classify(readingsOf, block.readings, `${where}.readings`);
      const statesInadmissible = block.end.unsupported === TICKET_INADMISSIBLE;
      if ("inadmissible" in hyps) {
        if (!statesInadmissible) throw new Refusal(`${where}: ${hyps.inadmissible} (${READINGS_INADMISSIBLE}), so its end is unsupported = "${TICKET_INADMISSIBLE}"`);
        refused.set(`${id} end[${i}]`, `${TICKET_INADMISSIBLE}: ${hyps.inadmissible}`);
        return;
      }
      if (statesInadmissible) throw new Refusal(`${where}: its end is ${TICKET_INADMISSIBLE}, but its readings are admissible`);
      // CONTROL_DEFAULT_END: the strict document takes default_end where the control states one.
      const defaultMode = defaultEnd !== undefined && block.readings.length === 0;
      const end = defaultMode ? defaultEnd : block.end;
      const endWhere = defaultMode ? `${id}/end.toml default_end` : where;
      const finals = finalsOf(binding, def, module, id, end, endWhere);
      // EXACT_STRICT_DEFAULT: an exact strict end beside the default end is read as a written end
      // (WRITTEN_END), though no document states it; main compares the two.
      const exact = defaultMode && block.end.finals !== undefined;
      if (exact) finalsOf(binding, def, module, id, block.end, `${where} (${EXACT_STRICT_DEFAULT})`);
      // NOMODEL_BY_KIND: the record of the run this document states (none under readings).
      const record = block.readings.length > 0 || end.nomodel === undefined ? undefined : p3.get(defaultMode ? "default" : "strict");
      out.push({ id, document: hyps.document, source: `${id}/end.toml`, text, module, end, finals, readings: hyps.readings, argument, ...(defaultMode ? { defaultMode } : {}), ...(record === undefined ? {} : { p3Ids: record }), ...(exact ? { exactStrict: block.end, exactDefaults: defaultsOfBlock((doc.default_end as Record<string, unknown>).defaults, `${id}/end.toml default_end.defaults`) } : {}) });
    });
  }
  return out;
}

function read(relative: string): string {
  const file = path.join(corpusRoot, relative);
  if (!fs.existsSync(file)) throw new Refusal(`${relative}: no such file`);
  return fs.readFileSync(file, "utf8");
}

// The content of kore.k's answer cell for an end, as a term.
function answerTerm(binding: Binding, kore: ReturnType<Binding["RunnableDefinition"]["open"]>, end: End, finals: string[] | undefined, where: string): Kast {
  const str = (id: string): Kast => binding.kastToken(`"${id}"`, "String");
  // A ground K Set of the items, in their order: no frame, each item once.
  const setOf = (items: Kast[]): Kast => {
    let set: Kast = binding.kastApply(".Set", []);
    for (let i = items.length - 1; i >= 0; i--) set = i === items.length - 1 ? items[i] : binding.kastApply("_Set_", [items[i], set]);
    return set;
  };
  let answer: Kast;
  if (end.finals !== undefined) {
    if (finals === undefined || finals.length !== end.finals.length) throw new Refusal(`${where}: its finals are not in normal form (${WRITTEN_END})`);
    const items = finals.map((p, i) => {
      try {
        return binding.kastApply("SetItem", [kore.parseProgram(p, { sort: "KorePattern" }).kast]);
      } catch (e) {
        throw new Refusal(`${where}.finals[${i}]: kore.k's grammar does not read it at KorePattern: ${e}`);
      }
    });
    answer = binding.kastApply("done", [setOf(items)]);
  } else if (end.open !== undefined) {
    answer = binding.kastApply("open", [setOf(end.open.map((id) => binding.kastApply("SetItem", [str(id)])))]);
  } else if (end.nomodel !== undefined) {
    answer = binding.kastApply("nomodel", [setOf(end.nomodel.map((id) => binding.kastApply("SetItem", [str(id)])))]);
  } else if (end.refused !== undefined) {
    answer = binding.kastApply("refused", [str(end.refused)]);
  } else if (end.unwritable !== undefined) {
    answer = binding.kastApply("unwritable", [str(end.unwritable.sort), str(end.unwritable.entry)]);
  } else if (end.undetermined !== undefined) {
    answer = binding.kastApply("undetermined", [str(end.undetermined)]);
  } else {
    answer = binding.kastApply("unsupported", [str(end.unsupported as string)]);
  }
  return answer;
}

// BOUNDARY and P3_BESIDE: kore.k's answers `<head>(_, ..)`, one `_` per argument of the head (WILDCARD_ARITY),
// each `_` a KAST variable, built by the binding. Each `_` is an anonymous variable, which kink's front end
// mints fresh (kink-flow README, "anonymous variables"), so `unwritable(_, _)` matches any two arguments.
const WILDCARD_ARITY: Record<string, number> = { done: 1, unsupported: 1, open: 1, undetermined: 1, unwritable: 2 };
function wildcardAnswers(binding: Binding, heads: string[]): Kast[] {
  const any: Kast = { format: "KAST", version: 4, term: { node: "KVariable", name: "_" } };
  return heads.map((h) => {
    const arity = WILDCARD_ARITY[h];
    if (arity === undefined) throw new Refusal(`a wildcard answer of head ${h}, whose arity WILDCARD_ARITY does not state`);
    return binding.kastApply(h, Array.from({ length: arity }, () => any));
  });
}

// The heads of the wildcard answers a document accepts beside its recorded end, each once, in this order:
// P3_BESIDE's (a nomodel end beside its P3 record) done, unsupported, open, undetermined and unwritable, then
// BOUNDARY's (outside or unjudged, except at a refused end) unsupported and open. Each head's
// answers are narrowed by its T3 clause (ACCEPTED_ANSWERS).
const P3_BESIDE_HEADS = ["done", "unsupported", "open", "undetermined", "unwritable"];
function widenByBoundary(verdict: Boundary["verdict"] | undefined, refused: boolean): boolean {
  return !refused && (verdict === "outside" || verdict === "unjudged");
}
function wildcardHeads(p3Beside: boolean, widened: boolean): string[] {
  const heads = [...(p3Beside ? P3_BESIDE_HEADS : []), ...(widened ? ["unsupported", "open"] : [])];
  return heads.filter((h, i) => heads.indexOf(h) === i);
}

// ACCEPTED_ANSWERS (DEEPREVIEW Q1 and Q2, ruled by a8 on 2026-12-11 from OBLIGATIONS.md T3, which is owed
// everywhere): the answers a widened document accepts at each head of wildcardHeads, as kink's ends, each the
// answer cell's content and, where its head's T3 clause constrains an argument the document cannot state
// ground, a `requires` on that argument's variable (kink-flow README, "a table may also state `requires`").
// T3's clauses that are not quantified over models bind on a P3_BESIDE document too (Mod_R = ∅ makes only
// the model-quantified ones vacuous), and on an outside or unjudged one:
//   - open(S) (OPEN_UNDECIDED; P3_BESIDE and BOUNDARY): T3 asks that S be a non-empty set of catalogue ids,
//     each an entry whose point the run reached and that R does not decide. The harness checks all of it
//     but "reached", which depends on the run: S is accepted only where it is non-empty and every id in it
//     is an open point the registry leaves undecided, by N1's own reading of the registry and the
//     catalogue (../../n1/n1met.ts's openPoints: a point is decided where its registry row's status is
//     "decided"; an unsettled entry with no row is undecided, unless all its readings alias a row's point,
//     which then decides it). Every run kink makes is a no-hypothesis default run or one under hypotheses,
//     whose R holds each decided default, so a decided id in S is a false claim in every run. While no point
//     is undecided (since T400DEF every point is decided), no open answer is sound, and no open end is
//     written at all. The written end is `open(S)` with `requires` S -Set U ==K .Set andBool S =/=K .Set,
//     U the undecided ids, built and printed by the binding.
//   - unsupported(T) (P3_BESIDE): T names a row of native/TICKETS.toml, `unsupported(T)` with `requires`
//     T in the rows' tickets. On an outside or unjudged document without P3_BESIDE, BOUNDARY's unsupported(_) is kept
//     as it was (the Q2 ruling is of P3_BESIDE documents); such a document is named on stdout nowhere.
//   - undetermined(E) (P3_BESIDE): E is the entry that rules undetermined, SCHEMA 2.3's one
//     UNDETERMINED_ENTRY, a ground end.
//   - unwritable(S, E) (P3_BESIDE): the text's signature has no symbol of the hook role the value needs at
//     S. The harness reads the text's collection sorts through the binding (KoreDefinition.collections,
//     each sort's unit, element and concat symbols found by hook): where every collection sort has a symbol
//     of each role, no unwritable answer is sound and none is written; otherwise `unwritable(_, _)` is
//     kept. S is not narrowed to the sorts that lack a role, since the binding has no printer of a KORE sort
//     as the String kore.k's answer holds (`sortText`), and expect.ts composes no KORE; nor is E checked
//     (the ruling names S only).
//   - done(Fs) (P3_BESIDE): `done(_)`, T3's clause being wholly model-quantified.
type Accepted = { answer: Kast; requires?: Kast };
const OPEN_UNDECIDED = "an open(S) is accepted only for a non-empty S of open points the registry leaves undecided (T3; DEEPREVIEW Q1, a8 2026-12-11)";
let undecidedRead: string[] | undefined;
function undecidedIds(): string[] {
  if (undecidedRead === undefined) {
    const { points } = openPoints((f) => readToml(f), registryFile());
    undecidedRead = points.filter((p) => p.status !== "decided").map((p) => p.id).sort();
  }
  return undecidedRead;
}
// A ticket name, in the alphabet an `unsupported` end is written in (and so kore.k's tickets):
// capitals and digits in two or more parts joined by `-`. A catalogue id (`kk:...`) and a line of
// prose are none.
function isTicketName(v: string): boolean {
  return /^[A-Z][A-Z0-9]*(-[A-Z0-9]+)+$/.test(v);
}

// TICKET_ROWS (k-rust-a8's ruling, 2026-12-11, on DEEPREVIEW Q2's refuted P3 baselines): every
// ticket kore.k can answer is a row of native/TICKETS.toml, so that an answer unsupported(T) is a
// tracked gap (OBLIGATIONS.md T3: T is a TICKETS row) and no ticket kore.k answers is an untracked
// one. kore.k produces a ticket in one place, a nullary function whose one equation's right side is
// the ticket's string (`ticketCycle() => "KK-EQ-CYCLE"`), which the answer unsupported(T) carries;
// a string written as unsupported's argument would be one too. The tickets it can answer are read
// from the compiled definition (--definition DIR, DIR/definition.kore, which must be compiled from
// this tree's kore.k), by the binding's reader (KoreDefinition.parse): the string value of every
// nullary function equated to a string domain value, and every string domain value applied by
// `unsupported`, that is a ticket name (isTicketName: a catalogue id, which the same constants hold
// for refused and open answers, and prose are none). A row with no such constant is allowed: a
// work ticket no run answers yet.
type KoreSentenceJson = { tag?: string; name?: string; argumentSorts?: unknown[]; pattern?: KorePatternJson };
type KorePatternJson = { tag: string; name?: string; value?: string; sort?: { name?: string }; args?: KorePatternJson[]; patterns?: KorePatternJson[]; arg?: KorePatternJson; first?: KorePatternJson; second?: KorePatternJson; source?: KorePatternJson; dest?: KorePatternJson; argss?: KorePatternJson[] };
function koreSubpatterns(p: KorePatternJson): KorePatternJson[] {
  switch (p.tag) {
    case "App": return p.args ?? [];
    case "And": case "Or": return p.patterns ?? [];
    case "Not": case "Exists": case "Forall": case "Mu": case "Nu": case "Ceil": case "Floor": return p.arg === undefined ? [] : [p.arg];
    case "Next": return p.dest === undefined ? [] : [p.dest];
    case "Implies": case "Iff": case "Equals": case "In": return [p.first, p.second].filter((x): x is KorePatternJson => x !== undefined);
    case "Rewrites": return [p.source, p.dest].filter((x): x is KorePatternJson => x !== undefined);
    case "LeftAssoc": case "RightAssoc": return p.argss ?? [];
    default: return [];
  }
}
// The string values kore.k's compiled definition can carry as a ticket (TICKET_ROWS), unfiltered.
function koreTicketValues(binding: Binding, definition: string): string[] {
  const file = path.join(definition, "definition.kore");
  let d: ReturnType<Binding["KoreDefinition"]["parse"]>;
  try {
    d = binding.KoreDefinition.parse(fs.readFileSync(file, "utf8"));
  } catch (e) {
    throw new Refusal(`${file}: the binding does not read it (TICKET_ROWS): ${e}`);
  }
  const symbols = d.sentences({ kind: "Symbol" }).map((s) => s.sentence as KoreSentenceJson);
  const nullary = new Set(symbols.filter((s) => s.argumentSorts?.length === 0).map((s) => s.name));
  const unsupported = new Set(symbols.map((s) => s.name).filter((n): n is string => n !== undefined && binding.decodeKoreLabel(n) === "unsupported"));
  if (unsupported.size === 0) throw new Refusal(`${file}: no symbol unsupported, the answer of a ticket (TICKET_ROWS)`);
  const isString = (p: KorePatternJson | undefined): p is KorePatternJson => p?.tag === "DV" && p.sort?.name === "SortString" && typeof p.value === "string";
  const values = new Set<string>();
  for (const s of d.sentences({ kind: "Axiom" })) {
    const p = (s.sentence as KoreSentenceJson).pattern;
    if (p === undefined) continue;
    // A nullary function's equation: \implies(_, \equals(f(), \and(V, ...))) or \equals(f(), V).
    const eq = p.tag === "Implies" ? p.second : p;
    const head = eq?.tag === "Equals" ? eq.first : undefined;
    if (head?.tag === "App" && (head.args ?? []).length === 0 && head.name !== undefined && nullary.has(head.name)) {
      const r = eq?.second?.tag === "And" ? (eq.second.patterns ?? []).find((x) => x.tag !== "Top") : eq?.second;
      if (isString(r)) values.add(r.value as string);
    }
    const walk = (q: KorePatternJson): void => {
      const first = q.args?.[0];
      if (q.tag === "App" && q.name !== undefined && unsupported.has(q.name) && isString(first)) values.add(first.value as string);
      koreSubpatterns(q).forEach(walk);
    };
    walk(p);
  }
  return [...values].sort();
}
// The tickets among `values` that are no row of `rows` (TICKET_ROWS).
function ticketsWithoutRow(values: string[], rows: string[]): string[] {
  const known = new Set(rows);
  return values.filter((v) => isTicketName(v) && !known.has(v));
}

let ticketsRead: string[] | undefined;
function ticketRows(): string[] {
  if (ticketsRead === undefined) {
    const rows = readToml(path.join(corpusRoot, "native", "TICKETS.toml")).ticket;
    if (!Array.isArray(rows) || rows.length === 0) throw new Refusal(`native/TICKETS.toml: no [[ticket]] rows (ACCEPTED_ANSWERS)`);
    ticketsRead = rows.map((r, i) => {
      const t = (r as Record<string, unknown>).ticket;
      if (typeof t !== "string" || t.length === 0) throw new Refusal(`native/TICKETS.toml: ticket ${i}: no ticket name (ACCEPTED_ANSWERS)`);
      return t;
    }).sort();
  }
  return ticketsRead;
}
// Whether the text of `p` declares a collection sort lacking a symbol of some role (unit, element or
// concat, by hook), where an unwritable answer may be sound.
const lacksRoleRead = new Map<string, boolean>();
function lacksRole(binding: Binding, p: Program): boolean {
  const textFile = path.join(p.id, p.text);
  let lacks = lacksRoleRead.get(textFile);
  if (lacks === undefined) {
    const collections = binding.KoreDefinition.parse(read(textFile)).collections();
    lacks = collections.some((c) => c.unit.length === 0 || c.element.length === 0 || c.concat.length === 0);
    lacksRoleRead.set(textFile, lacks);
  }
  return lacks;
}
function acceptedAnswers(binding: Binding, p: Program, heads: string[], p3Beside: boolean): Accepted[] {
  const str = (s: string): Kast => binding.kastToken(`"${s}"`, "String");
  const variable = (name: string): Kast => ({ format: "KAST", version: 4, term: { node: "KVariable", name } });
  const setOf = (ids: string[]): Kast => {
    const items = ids.map((id) => binding.kastApply("SetItem", [str(id)]));
    let set: Kast = binding.kastApply(".Set", []);
    for (let i = items.length - 1; i >= 0; i--) set = i === items.length - 1 ? items[i] : binding.kastApply("_Set_", [items[i], set]);
    return set;
  };
  const out: Accepted[] = [];
  for (const h of heads) {
    if (h === "open") {
      const undecided = undecidedIds();
      if (undecided.length === 0) continue;
      const s = variable("S");
      const empty = binding.kastApply(".Set", []);
      out.push({
        answer: binding.kastApply("open", [s]),
        requires: binding.kastApply("_andBool_", [
          binding.kastApply("_==K_", [binding.kastApply("Set:difference", [s, setOf(undecided)]), empty]),
          binding.kastApply("_=/=K_", [s, empty]),
        ]),
      });
    } else if (h === "unsupported" && p3Beside) {
      const t = variable("T");
      out.push({ answer: binding.kastApply("unsupported", [t]), requires: binding.kastApply("Set:in", [t, setOf(ticketRows())]) });
    } else if (h === "undetermined" && p3Beside) {
      out.push({ answer: binding.kastApply("undetermined", [str(UNDETERMINED_ENTRY)]) });
    } else if (h === "unwritable" && p3Beside) {
      if (lacksRole(binding, p)) out.push({ answer: wildcardAnswers(binding, [h])[0] });
    } else {
      out.push({ answer: wildcardAnswers(binding, [h])[0] });
    }
  }
  return out;
}

// BOUNDARY_FILE: native/BOUNDARY.toml, every program's verdict and reasons, sorted by program.
const BOUNDARY_FILE = "native/BOUNDARY.toml";
function boundaryFile(progs: Program[]): string {
  const toml = (s: string): string => JSON.stringify(s);
  const seen = new Map<string, Boundary>();
  for (const p of progs) if (p.boundary !== undefined) seen.set(p.id, p.boundary);
  const ids = [...seen.keys()].sort();
  const count = (v: string) => ids.filter((id) => seen.get(id)!.verdict === v).length;
  const lines = [
    `# Where kore.k owes a value, by program: native/tools/boundary.ts's verdict on each program's text and`,
    `# start (DECISIONS.md, 2026-12-09; tracker 3.11 Q12). Written by native/tools/expect.ts (rule BOUNDARY);`,
    `# do not edit it by hand. An outside or unjudged program accepts unsupported(_) and, for S a non-empty set of open points`,
    `# the registry leaves undecided, open(S) beside its recorded end in each of its documents (but at a recorded`,
    `# refused end; expect.ts's ACCEPTED_ANSWERS); inside ones state the end alone.`,
    `# Each program's reasons are grouped by clause and kind: the count, and the first one's detail. A reason's`,
    `# clause is the boundary's clause it is a failure of; one with no clause is a limit of the checker.`,
    `# inside is inside per the checker's slice named below, an upper bound until the checker is complete.`,
    `# Programs: ${ids.length}; inside ${count("inside")}, outside ${count("outside")}, unjudged ${count("unjudged")}.`,
    ``,
    `checker = ${toml(BOUNDARY_CHECKER)}`,
  ];
  for (const id of ids) {
    const b = seen.get(id)!;
    // Reasons grouped by clause and kind, in first-seen order: the count, and the first one's detail.
    const groups = new Map<string, { clause: string | null; kind: string; count: number; detail: string }>();
    for (const r of b.reasons) {
      const key = `${r.clause ?? ""}\u0000${r.kind}`;
      const g = groups.get(key);
      if (g === undefined) groups.set(key, { clause: r.clause, kind: r.kind, count: 1, detail: r.detail });
      else g.count++;
    }
    lines.push(``, `[[program]]`, `id = ${toml(id)}`, `verdict = ${toml(b.verdict)}`);
    if (groups.size > 0) {
      lines.push(`reasons = [`);
      for (const g of groups.values()) {
        lines.push(`  { ${g.clause === null ? "" : `clause = ${toml(g.clause)}, `}kind = ${toml(g.kind)}, count = ${g.count}, first = ${toml(g.detail)} },`);
      }
      lines.push(`]`);
    }
  }
  return lines.join("\n") + "\n";
}

// OWED: whether the program `p` owes a value, kink's id of its document, and native/OWED.toml.
const OWED_FILE = "native/OWED.toml";
const OWED_DIRS = ["texts", "malformed", CONTROLS_DIR];   // FLOW.toml's [[program]] patterns
function owesValue(p: Program): boolean {
  return p.boundary?.verdict === "inside" && p.document === STRICT_DOCUMENT && p.readings.length === 0 && p.end.finals !== undefined;
}
function owedId(p: Program): string {
  return `${p.id}/${p.document}`;
}
function owedFile(progs: Program[]): string {
  const toml = (s: string): string => JSON.stringify(s);
  const ids = progs.filter((p) => owesValue(p) && OWED_DIRS.some((d) => p.id.startsWith(`${d}/`))).map(owedId).sort();
  if (new Set(ids).size !== ids.length) throw new Refusal(`${OWED_FILE}: a program listed twice`);
  return [
    `# The programs of FLOW.toml that owe a value (OWED; DECISIONS.md, "Mutation kills on owed values" and`,
    `# "Argued value end"): inside per native/BOUNDARY.toml, with a finals end in the no-hypothesis document.`,
    `# Written by native/tools/expect.ts (rule OWED); do not edit it by hand. Programs: ${ids.length}.`,
    ``,
    `source = ${toml(`native/tools/expect.ts, rule OWED: the default run's argued end is finals, the verdict inside per ${BOUNDARY_CHECKER}`)}`,
    `programs = [`,
    ...ids.map((id) => `  ${toml(id)},`),
    `]`,
  ].join("\n") + "\n";
}

// RULED: whether the document of `p` is P3_BESIDE's and one FLOW.toml runs, and native/RULED.toml.
const RULED_FILE = "native/RULED.toml";
function inFlow(p: Program): boolean {
  if (p.id.startsWith(`${CONTROLS_DIR}/`)) return /^kore-k(\..+)?\.toml$/.test(p.document);
  return OWED_DIRS.some((d) => p.id.startsWith(`${d}/`)) && p.document === STRICT_DOCUMENT;
}
// Why a document is listed: "p3", a P3_BESIDE document; "ticket-value", an outside or unjudged document whose
// end is value-bearing (TICKET_VALUE: finals, undetermined or unwritable); undefined where it is not
// listed.
type RuledWhy = "p3" | "ticket-value";
// TICKET_VALUE's value-bearing ends: each claims something of Fin in every model (T3), which a
// mutant's done(Fs) contradicts. open, unsupported, refused and nomodel do not.
function valueBearing(end: End): boolean {
  return end.finals !== undefined || end.undetermined !== undefined || end.unwritable !== undefined;
}
function ruledWhy(p: Program): RuledWhy | undefined {
  if (!inFlow(p)) return undefined;
  if (p.p3Ids !== undefined) return "p3";
  if (p.boundary && widenByBoundary(p.boundary.verdict, p.end.refused !== undefined) && valueBearing(p.end)) return "ticket-value";
  return undefined;
}
function ruledByRuling(p: Program): boolean {
  return ruledWhy(p) !== undefined;
}
function ruledFile(progs: Program[]): string {
  const toml = (s: string): string => JSON.stringify(s);
  const listed = progs.flatMap((p) => {
    const why = ruledWhy(p);
    return why === undefined ? [] : [{ id: owedId(p), why }];
  }).sort((a, b) => (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));
  const ids = listed.map((l) => l.id);
  if (new Set(ids).size !== ids.length) throw new Refusal(`${RULED_FILE}: a program listed twice`);
  const owed = new Set(progs.filter((p) => owesValue(p) && OWED_DIRS.some((d) => p.id.startsWith(`${d}/`))).map(owedId));
  const both = ids.filter((id) => owed.has(id));
  if (both.length > 0) throw new Refusal(`${RULED_FILE}: ${both[0]} is listed in ${OWED_FILE} too (an owed value is one value)`);
  const count = (why: RuledWhy): number => listed.filter((l) => l.why === why).length;
  return [
    `# The programs of FLOW.toml judged by their ruling (RULED; tracker Q37c, KILLDOC): kink kills a mutant on one only`,
    `# where the mutant's ends do not meet the document (kink-flow's README, "Programs judged by their ruling").`,
    `# why = "p3": a P3_BESIDE document, a nomodel end beside its [[p3]] record, whose accepted answers are equally sound:`,
    `# each meets T3, its arguments held to T3's clauses that do not quantify over models (expect.ts's ACCEPTED_ANSWERS),`,
    `# up to what the harness cannot check (that an open id's point was reached).`,
    `# why = "ticket-value": an outside or unjudged document whose end is value-bearing (TICKET_VALUE: finals, undetermined`,
    `# or unwritable), which accepts that end, unsupported(_) and an open(S) of undecided open points, and refutes every`,
    `# other value and every other open set, whatever the baseline answers.`,
    `# Written by native/tools/expect.ts (rule RULED); do not edit it by hand. Programs: ${ids.length} (p3 ${count("p3")}, ticket-value ${count("ticket-value")}).`,
    ``,
    `source = ${toml("native/tools/expect.ts, rule RULED: P3_BESIDE documents (a strict or default nomodel end beside its [[p3]] record) and TICKET_VALUE documents (outside or unjudged, a value-bearing end: finals, undetermined or unwritable)")}`,
    `programs = [`,
    ...listed.map((l) => `  { program = ${toml(l.id)}, why = ${toml(l.why)} },`),
    `]`,
  ].join("\n") + "\n";
}

function documentOf(binding: Binding, kore: ReturnType<Binding["RunnableDefinition"]["open"]>, p: Program): string {
  const token = binding.kastToken(p.module, "KoreId");
  let read: Kast;
  try {
    read = kore.parseProgram(p.module, { sort: "KoreId" }).kast;
  } catch (e) {
    throw new Refusal(`${p.id}: the module name ${p.module} does not read at KoreId: ${e}`);
  }
  if (binding.kastFirstDifference(read, token) !== null) throw new Refusal(`${p.id}: the module name ${p.module} does not read as its KoreId token`);
  const term = answerTerm(binding, kore, p.end, p.finals, p.source);
  const content = binding.printKast(term);
  if (binding.kastFirstDifference(binding.parseKast(content).kast, term) !== null) {
    throw new Refusal(`${p.id}: the printed answer does not read back as the term built`);
  }
  const readings = readingsText(binding, kore, p.readings, `${p.source} readings`);
  const toml = (s: string): string => JSON.stringify(s);   // a TOML basic string
  const ends: { answer: string; requires?: string }[] = [{ answer: content }];
  if (p.p3Ids !== undefined) {
    const whole = JSON.stringify([...p.end.nomodel!].sort());
    for (const subset of nomodelSubsets(p.p3Ids, p.id)) {
      if (JSON.stringify(subset) === whole) continue;   // the recorded end, already first
      const term = answerTerm(binding, kore, { nomodel: subset }, undefined, p.source);
      const printed = binding.printKast(term);
      if (binding.kastFirstDifference(binding.parseKast(printed).kast, term) !== null) throw new Refusal(`${p.id}: a printed nomodel subset does not read back as the term built (NOMODEL_BY_KIND)`);
      ends.push({ answer: printed });
    }
  }
  const widened = widenByBoundary(p.boundary?.verdict, p.end.refused !== undefined);
  const p3Beside = p.p3Ids !== undefined;
  const printedBack = (term: Kast, what: string): string => {
    const printed = binding.printKast(term);
    if (binding.kastFirstDifference(binding.parseKast(printed).kast, term) !== null) throw new Refusal(`${p.id}: a printed ${what} does not read back as the term built (BOUNDARY, P3_BESIDE, ACCEPTED_ANSWERS)`);
    return printed;
  };
  const accepted = acceptedAnswers(binding, p, wildcardHeads(p3Beside, widened), p3Beside);
  for (const a of accepted) {
    ends.push({ answer: printedBack(a.answer, "wildcard answer"), ...(a.requires === undefined ? {} : { requires: printedBack(a.requires, "wildcard condition") }) });
  }
  const listed = (xs: string[]): string => xs.length < 2 ? xs.join("") : `${xs.slice(0, -1).join(", ")} and ${xs[xs.length - 1]}`;
  const acceptedHeads = (h: string): boolean => accepted.some((a) => (a.answer as { term: { label?: { name: string } } }).term.label?.name === h);
  const boundaryLine = !widened ? [] : [
    `# ${p.boundary?.verdict === "outside" ? "Outside the boundary" : "Unjudged"} (expect.ts's rule BOUNDARY; native/BOUNDARY.toml): ${p3Beside ? "unsupported(T), T a row of TICKETS.toml (P3_BESIDE)," : "unsupported(_)"} is accepted beside the recorded end${acceptedHeads("open") ? ", and open(S) for S a non-empty set of open points the registry leaves undecided (ACCEPTED_ANSWERS)" : "; no open answer is, since the registry leaves no open point undecided (ACCEPTED_ANSWERS)"}.`,
  ];
  const p3Line = !p3Beside ? [] : [
    `# Its end is nomodel beside its [[p3]] record (expect.ts's rule P3_BESIDE): ${listed([
      "done(_)",
      "unsupported(T) for T a row of TICKETS.toml",
      ...(acceptedHeads("open") ? ["open(S) for S a non-empty set of undecided open points"] : []),
      `undetermined at ${UNDETERMINED_ENTRY}`,
      ...(acceptedHeads("unwritable") ? ["unwritable(_, _) (the text has a collection sort lacking a role's symbol)"] : []),
    ])} are accepted as answers that stand beside the record, which the state view reports as information; each argument is held to its T3 clause (ACCEPTED_ANSWERS).`,
  ];
  const argument = p.argument === undefined
    ? []
    : [`#`, `# Why this end (end.toml's argument, by native/tools/expect.ts's rule CONTROLS_ARGUE_THEIR_END):`, ...p.argument.split("\n").map((l) => `#   ${l}`)];
  return [
    `# A kink case of the native kore.k (${p.id.startsWith(`${CASES_DIR}/`) ? "native/LEGACY-FLOW.toml" : "native/FLOW.toml"}): ${p.id}.`,
    `# Its text, its start, the module whose theory is read, the hypotheses, and the answer cell kore.k must end with.`,
    `# Written by native/tools/expect.ts from ${path.basename(p.source)}; do not edit it by hand.`,
    ...(p.defaultMode && p.backend === undefined && p.argument === undefined && !p.decided ? [`# Its end is [ruling.kore.default_end]: the entry has a [default] (expect.ts's rule DEFAULT_MODE_DOCUMENT).`] : []),
    ...(p.defaultMode && p.decided ? [`# Its end is [ruling.kore.default_end]: the entry has no [default], and its readings name the decided registry defaults of its open ids (expect.ts's rule DEFAULT_END_DECIDED).`] : []),
    ...(p.defaultMode && p.argument !== undefined ? [`# Its end is end.toml's [default_end], the end under the registry's defaults it names (expect.ts's rule CONTROL_DEFAULT_END).`] : []),
    ...(p.defaultMode && p.backend !== undefined ? [`# Its end is [ruling.kore.default_end]: the case states one (expect.ts's rule CASE_DEFAULT_END).`] : []),
    ...(p.backend !== undefined ? [`# Its text is the case's ${p.backend} kompiled text (expect.ts's rule CASE_TEXTS).`] : []),
    ...boundaryLine,
    ...p3Line,
    ...(p.p3Ids !== undefined && p.p3Ids.length > 1 ? [`# Its end is nomodel: kore.k's nomodel(S) is accepted for every non-empty S among the [[p3]] record's ids (expect.ts's rule NOMODEL_BY_KIND).`] : []),
    ...argument,
    ``,
    `[inputs]`,
    `DEF = { "$file" = ${toml(p.text)} }`,
    `PGM = { "$file" = "start.kore" }`,
    `MODULE = ${toml(p.module)}`,
    `READINGS = ${toml(readings)}`,
    ``,
    `[expect]`,
    `ends = [${ends.map((e) => `{ cells = { answer = ${toml(e.answer)} }${e.requires === undefined ? "" : `, requires = ${toml(e.requires)}`} }`).join(", ")}]`,
    ``,
  ].join("\n");
}

// ---------------------------------------------------------------- --canonical

// CANONICAL_FIXED_POINT over the programs' finals ends: the count of patterns that move or that the
// binding does not order, each named on stdout by its program, document and index (no pattern is
// printed here). Every program reached here has passed WRITTEN_END in `programs`, so each final was
// read against its module at its start's sort before orderCollections takes it to a canonical form.
function canonicalCheck(binding: Binding, kore: ReturnType<Binding["RunnableDefinition"]["open"]>, progs: Program[]): number {
  type TextDefinition = ReturnType<Binding["KoreDefinition"]["parse"]>;
  const texts = new Map<string, TextDefinition>();
  let checked = 0;
  let moved = 0;
  let unordered = 0;
  for (const p of progs) {
    if (p.end.finals === undefined) continue;
    const textFile = path.join(p.id, p.text);
    let def = texts.get(textFile);
    if (def === undefined) {
      def = binding.KoreDefinition.parse(read(textFile));
      texts.set(textFile, def);
    }
    const textDef = def;
    p.end.finals.forEach((pattern, i) => {
      const where = `${p.id}/${p.document} finals[${i}]`;
      checked++;
      let written: Kast;
      let canonical: Kast;
      try {
        written = kore.parseProgram(pattern, { sort: "KorePattern" }).kast;
      } catch (e) {
        throw new Refusal(`${where}: kore.k's grammar does not read it at KorePattern: ${e}`);
      }
      try {
        canonical = kore.parseProgram(textDef.orderCollections(pattern), { sort: "KorePattern" }).kast;
      } catch (e) {
        unordered++;
        process.stdout.write(`unordered: ${where} (the binding gives no canonical form kore.k's grammar reads: ${e})\n`);
        return;
      }
      const difference = binding.kastFirstDifference(written, canonical);
      if (difference !== null) {
        moved++;
        process.stdout.write(`moves: ${where} (first difference at ${JSON.stringify(difference)})\n`);
      }
    });
  }
  process.stdout.write(`${checked} finals patterns, ${moved} move, ${unordered} unordered (${CANONICAL_FIXED_POINT})\n`);
  return moved + unordered;
}

// ---------------------------------------------------------------- DEFAULT_END_RESTATES

// The reader of ENDS_AGREE's finals: a pattern's own normal form (WRITTEN_END: read against the
// text's one module at the sort of the start beside the text, then its shape and the fixed point,
// then normalizeEnd), read at KorePattern by kore.k's grammar. A text that does not read is
// refused, never thrown as a binding error. EXCERPT_TEXT: a case's kore.txt is a bare sequence of
// sentences, no definition; it is read by the binding's sentence reader (parseKoreSentences) and
// held as one module of exactly those sentences (KoreDefinition.fromJson, typed KORE JSON). An
// excerpt leaves declarations out, so it is no signature: the sort check, which comes before the
// normal form, cannot be made against it, and a finals pattern over an excerpt is refused
// (NoSignature) once the excerpt reads. No entry reaches it today: a case has no [default] of its
// own, so DEFAULT_END_RESTATES compares no case's ends.
class NoSignature extends Refusal {}
function canonicalReader(binding: Binding, kore: ReturnType<Binding["RunnableDefinition"]["open"]>, text: TextRef | undefined): (pattern: string, where: string) => Kast {
  let frame: { def: EndForms; module: string; end: EndStart } | undefined;
  return (pattern, where) => {
    if (text === undefined) throw new Refusal(`${where}: no text to read a finals pattern against`);
    if (frame === undefined) {
      let def: ReturnType<Binding["KoreDefinition"]["parse"]> | undefined;
      try {
        if (text.excerpt) {
          binding.KoreDefinition.fromJson({
            format: "KORE-DEFINITION",
            version: 1,
            definition: { attributes: [], modules: [{ name: EXCERPT_MODULE, attributes: [], sentences: binding.parseKoreSentences(read(text.file)).sentences.map((s) => s.sentence) }] },
          });
        } else {
          def = binding.KoreDefinition.parse(read(text.file));
        }
      } catch (e) {
        throw new Refusal(`${where}: ${text.file} does not read as ${text.excerpt ? "a sentence excerpt (parseKoreSentences)" : "a KORE definition"}: ${e}`);
      }
      if (def === undefined) throw new NoSignature(`${where}: ${text.file} is an excerpt, no signature, so its finals cannot be read against one (${WRITTEN_END}; EXCERPT_TEXT)`);
      const modules = def.moduleNames();
      if (modules.length !== 1) throw new Refusal(`${where}: ${text.file} has ${modules.length} modules; its finals are read against its one module`);
      frame = { def, module: modules[0], end: endStart(binding, def, modules[0], path.join(path.dirname(text.file), "start.kore"), where) };
    }
    const [normal] = writtenFinals(binding, frame.def, frame.module, frame.end, [pattern], where);
    try {
      return kore.parseProgram(normal, { sort: "KorePattern" }).kast;
    } catch (e) {
      throw new Refusal(`${where}: kore.k's grammar does not read its normal form: ${e}`);
    }
  };
}

// DEFAULT_END_RESTATES over every text and case entry: each mismatch and each unchecked entry named
// on stdout, and each entry under a policy's own name (DEFAULT_END_POLICY_COUNTED); the count of
// mismatches.
function restatementCheck(binding: Binding, kore: ReturnType<Binding["RunnableDefinition"]["open"]>): number {
  let mismatches = 0;
  let agreed = 0;
  let unchecked = 0;
  let policyTexts = 0;
  let policyCases = 0;
  const entryFile = (id: string): string => path.join(corpusRoot, id, "entry.toml");
  const policies = policiesOf(sortedDirs("texts").map((name) => entryFile(`texts/${name}`)).filter((f) => fs.existsSync(f)).map(readToml));
  for (const dir of ["texts", "cases"]) {
    for (const name of sortedDirs(dir)) {
      const id = `${dir}/${name}`;
      const file = entryFile(id);
      if (!fs.existsSync(file)) continue;
      const entry = readToml(file);
      const named = policyNamed(entry, policies);
      if (named.length > 0) {
        if (dir === "texts") policyTexts++;
        else policyCases++;
        process.stdout.write(`policy: ${id} (${named.map((p) => `${p} = ${policies.get(p)}`).join(", ")}; ${DEFAULT_END_POLICY})\n`);
      }
      const reader = canonicalReader(binding, kore, entryText(entry, id));
      const r = restatement(entry, `${id}/entry.toml`, (a, b, w) => endsAgree(a, b, reader, binding.kastFirstDifference, w));
      if (r.kind === "unchecked") {
        unchecked++;
        process.stdout.write(`unchecked: ${id} (${r.why})\n`);
      } else if (r.kind === "agrees") {
        agreed++;
      } else if (r.kind === "mismatch") {
        mismatches++;
        process.stdout.write(`mismatch: ${id}: default ${r.parameter} = ${r.reading}: default_end ${JSON.stringify(r.defaultEnd)}, the reading's end ${JSON.stringify(r.readingEnd)} (${DEFAULT_END_RESTATES})\n`);
      }
    }
  }
  process.stdout.write(`${restatementSummary({ agreed, mismatches, unchecked, policyTexts, policyCases })}\n`);
  return mismatches;
}

// ---------------------------------------------------------------- --self-test

// DEFAULT_MODE_DOCUMENT and DEFAULT_END_RESTATES on fixture entries. The finals fixtures need the
// binding and kore.k's grammar (`run`); without them they are skipped and named so. The count of
// failures, and of cases run, are returned.
function defaultEndSelfTest(run?: { binding: Binding; kore: ReturnType<Binding["RunnableDefinition"]["open"]> }): { failed: number; cases: number } {
  const own = "kk:t90-fixture";
  const other = "kk:t91-fixture";
  const openOwn = { open: own };
  const entryOf = (end: unknown, defaultEnd: unknown, def: unknown, readings: Record<string, unknown>[] = []): Record<string, unknown> => {
    const kore: Record<string, unknown> = { end };
    if (defaultEnd !== undefined) kore.default_end = defaultEnd;
    const out: Record<string, unknown> = { id: "t90-fixture", ruling: { status: "unsettled", kore }, reading: readings };
    if (def !== undefined) out.default = def;
    return out;
  };
  const single = { parameter: "fixture-point", reading: "first", decided_by: "KCore", reason: "r" };
  const policy = { parameter: "fixture-point", policy: "least-candidate", picks: ["first", "second"], decided_by: "KCore", reason: "r" };
  const several = [{ ...single, point: "one" }, { parameter: "fixture-other", point: "two", reading: "second", decided_by: "KCore", reason: "r" }];
  const nomodelEnd = { nomodel: ["kk:t92-fixture"] };
  let failed = 0;
  let cases = 0;
  const report = (ok: boolean, name: string, got: string, want: string): void => {
    cases++;
    if (!ok) failed++;
    process.stdout.write(`${ok ? "ok" : "FAIL"}: ${name}: ${got}${ok ? "" : `, expected ${want}`}\n`);
  };
  // DEFAULT_MODE_DOCUMENT: which end the no-hypothesis document takes, or "refused".
  const modes: [string, Record<string, unknown>, string][] = [
    ["a [default] and a default_end: default_end", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single), JSON.stringify({ end: nomodelEnd, defaultMode: true })],
    ["[[default]] and a default_end: default_end", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, several), JSON.stringify({ end: nomodelEnd, defaultMode: true })],
    ["a policy default and a default_end: default_end", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "second" } }, policy), JSON.stringify({ end: nomodelEnd, defaultMode: true })],
    ["a [default] and no default_end: the strict end", entryOf(openOwn, undefined, single), JSON.stringify({ end: { open: [own] }, defaultMode: false })],
    ["no default and no default_end: the strict end", entryOf(nomodelEnd, undefined, undefined), JSON.stringify({ end: nomodelEnd, defaultMode: false })],
    ["a default_end beside an end that is not open", entryOf(nomodelEnd, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single), "refused"],
    ["a default_end with no readings", entryOf(openOwn, { ...nomodelEnd }, single), "refused"],
  ];
  // DEFAULT_END_DECIDED: at an entry with no [default], the registry decides which end the document
  // takes. Its strict ruling is never silently replaced: default_end is taken where every open id
  // has a decided registry default and the readings name exactly those; a missing default_end or a
  // mismatched reading there is refused; an undecided id keeps the strict end. The fixtures above
  // read no registry (it refuses if read), these the fixture registry.
  const noRegistry = (): RegistryRow[] => { throw new Refusal("the registry is read"); };
  const decidedRows: RegistryRow[] = [
    { name: "fixture-point", entry: own, status: "decided", default: "first" },
    { name: "other-point", entry: other, status: "decided", default: "x" },
  ];
  const undecidedRows: RegistryRow[] = [decidedRows[0], { name: "other-point", entry: other, status: "undecided" }];
  const bothNamed = { ...nomodelEnd, readings: { "fixture-point": "first", "other-point": "x" } };
  const decidedModes: [string, Record<string, unknown>, RegistryRow[], string][] = [
    ["no [default], every open id decided, the readings its defaults: default_end", entryOf({ open: [own, other] }, bothNamed, undefined), decidedRows, JSON.stringify({ end: nomodelEnd, defaultMode: true, decided: true })],
    ["no [default], every open id decided, no default_end: refused", entryOf({ open: [own, other] }, undefined, undefined), decidedRows, "refused"],
    ["no [default], every open id decided, a reading not the decided default: refused", entryOf({ open: [own, other] }, { ...nomodelEnd, readings: { "fixture-point": "second", "other-point": "x" } }, undefined), decidedRows, "refused"],
    ["no [default], every open id decided, a decided default not named: refused", entryOf({ open: [own, other] }, { ...nomodelEnd, readings: { "other-point": "x" } }, undefined), decidedRows, "refused"],
    ["no [default], an open id with no decided default: keeps the strict end", entryOf({ open: [own, other] }, bothNamed, undefined), undecidedRows, JSON.stringify({ end: { open: [own, other] }, defaultMode: false })],
  ];
  for (const [name, entry, want, rows] of [
    ...modes.map(([n, e, w]): [string, Record<string, unknown>, string, () => RegistryRow[]] => [n, e, w, noRegistry]),
    ...decidedModes.map(([n, e, r, w]): [string, Record<string, unknown>, string, () => RegistryRow[]] => [n, e, w, () => r]),
  ]) {
    let got: string;
    try {
      got = JSON.stringify(noHypothesisEnd(entry, name, rows));
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      got = "refused";
    }
    report(got === want, `default-mode document: ${name}`, got, want);
  }
  // CASE_DEFAULT_END: a case has no [default] of its own; default_end is its document's end where stated.
  // Its readings are checked against the registry rows of its open ids (DEEPREVIEW K120).
  const caseModes: [string, Record<string, unknown>, () => RegistryRow[], string][] = [
    ["a case with a default_end and no [default], every open id decided, the readings its defaults: default_end", entryOf({ open: [own, other] }, bothNamed, undefined), () => decidedRows, JSON.stringify({ end: nomodelEnd, defaultMode: true })],
    ["a case with no default_end, an open id with no decided default: the strict open end", entryOf({ open: [own, other] }, undefined, undefined), () => undecidedRows, JSON.stringify({ end: { open: [own, other] }, defaultMode: false })],
    ["a case with no default_end: the strict finals end", entryOf({ finals: [] }, undefined, undefined), noRegistry, JSON.stringify({ end: { finals: [] }, defaultMode: false })],
    ["a case's default_end beside an end that is not open", entryOf({ finals: [] }, { ...nomodelEnd, readings: { "other-point": "x" } }, undefined), noRegistry, "refused"],
    ["a case's default_end with no readings", entryOf(openOwn, { ...nomodelEnd }, undefined), () => decidedRows, "refused"],
    ["a case with every open id decided and no default_end: refused", entryOf({ open: [own, other] }, undefined, undefined), () => decidedRows, "refused"],
    ["a case's default_end with a reading not the decided default: refused", entryOf({ open: [own, other] }, { ...nomodelEnd, readings: { "fixture-point": "second", "other-point": "x" } }, undefined), () => decidedRows, "refused"],
    ["a case's default_end with a decided default not named: refused", entryOf({ open: [own, other] }, { ...nomodelEnd, readings: { "other-point": "x" } }, undefined), () => decidedRows, "refused"],
    ["a case's default_end beside an open id with no decided default: refused", entryOf({ open: [own, other] }, bothNamed, undefined), () => undecidedRows, "refused"],
  ];
  for (const [name, entry, rows, want] of caseModes) {
    let got: string;
    try {
      got = JSON.stringify(caseEnd(entry, name, rows));
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      got = "refused";
    }
    report(got === want, `case document: ${name}`, got, want);
  }
  // CONTROL_DEFAULT_END: a control's [default_end] beside its strict block.
  const strictBlock = (end: End, defaults?: Record<string, string>): Block => ({ end, readings: [], ...(defaults ? { defaults } : {}) });
  const fixtureDefaults = { "fixture-point": "first" };
  const controlModes: [string, unknown, Block, string][] = [
    ["a default_end beside an open strict block: its end", { ...nomodelEnd, defaults: fixtureDefaults }, strictBlock({ open: [own] }), JSON.stringify(nomodelEnd)],
    ["a finals default_end: its end", { finals: [], defaults: fixtureDefaults }, strictBlock({ open: [own, other] }), JSON.stringify({ finals: [] })],
    ["a default_end with no defaults", { ...nomodelEnd }, strictBlock({ open: [own] }), "refused"],
    ["a default_end with empty defaults", { ...nomodelEnd, defaults: {} }, strictBlock({ open: [own] }), "refused"],
    ["a default_end with `readings` for defaults", { ...nomodelEnd, readings: fixtureDefaults }, strictBlock({ open: [own] }), "refused"],
    ["a default_end with two end keys", { ...nomodelEnd, finals: [], defaults: fixtureDefaults }, strictBlock({ open: [own] }), "refused"],
    ["a nomodel default_end beside an exact strict finals end", { ...nomodelEnd, defaults: fixtureDefaults }, strictBlock({ finals: [] }), "refused"],
    ["a finals default_end beside an exact strict finals end: its end (EXACT_STRICT_DEFAULT)", { finals: [], defaults: fixtureDefaults }, strictBlock({ finals: ["fixture"] }), JSON.stringify({ finals: [] })],
    ["a default_end beside a strict nomodel end", { finals: [], defaults: fixtureDefaults }, strictBlock({ ...nomodelEnd }), "refused"],
    ["a default_end beside a strict refused end", { finals: [], defaults: fixtureDefaults }, strictBlock({ refused: own }), "refused"],
    ["a default_end beside an unsupported strict end: its end", { finals: [], defaults: fixtureDefaults }, strictBlock({ unsupported: "KK-FIXTURE" }), JSON.stringify({ finals: [] })],
    ["a default_end beside a strict block's own defaults", { ...nomodelEnd, defaults: fixtureDefaults }, strictBlock({ open: [own] }, fixtureDefaults), "refused"],
  ];
  for (const [name, value, strict, want] of controlModes) {
    let got: string;
    try {
      got = JSON.stringify(controlDefaultEnd(value, strict, name));
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      got = "refused";
    }
    report(got === want, `control document: ${name}`, got, want);
  }
  // controlKeys: default_end is admitted, and refused beside module_absent.
  const keysOf = (doc: Record<string, unknown>): string => {
    try {
      controlKeys(doc, "fixture");
      return "admitted";
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      return "refused";
    }
  };
  const base = { module: "M", argument: "a", end: [] };
  report(keysOf({ ...base, default_end: {} }) === "admitted", "control keys: default_end admitted", keysOf({ ...base, default_end: {} }), "admitted");
  report(keysOf({ ...base, module_absent: true, default_end: {} }) === "refused", "control keys: default_end beside module_absent", keysOf({ ...base, module_absent: true, default_end: {} }), "refused");
  report(keysOf({ ...base, defaults: {} }) === "refused", "control keys: a top-level defaults", keysOf({ ...base, defaults: {} }), "refused");
  // P3_RECORD: a nomodel end needs its record under its run; a record may stand with no nomodel end.
  const p3Of = (value: unknown, strict: End | undefined, def: End | undefined): string => {
    try {
      checkP3(value, strict, def, "fixture");
      return "admitted";
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      return "refused";
    }
  };
  const nm = { nomodel: ["kk:t836-written-facts-no-denotation"] } as End;
  const fin = { finals: [] } as unknown as End;
  const rec = (under: string, extra: Record<string, unknown> = {}) => ({ nomodel: ["kk:t836-written-facts-no-denotation"], under, evidence: "argued", ...extra });
  const p3Cases: [string, unknown, End | undefined, End | undefined, string][] = [
    ["a strict nomodel end with no record", undefined, nm, undefined, "refused"],
    ["a strict nomodel end with its record", [rec("strict")], nm, undefined, "admitted"],
    ["a strict nomodel end with a record under default", [rec("default")], nm, undefined, "refused"],
    ["a default nomodel end with its record", [rec("default")], { open: ["kk:t400-ctor-functional"] } as unknown as End, nm, "admitted"],
    ["a record beside a finals end", [rec("strict")], fin, undefined, "admitted"],
    ["a record of another set", [{ ...rec("strict"), nomodel: ["kk:t35-inj-erratum"] }], nm, undefined, "refused"],
    ["evidence certified with no certificate", [rec("strict", { evidence: "certified" })], nm, undefined, "refused"],
    ["evidence certified with a certificate", [rec("strict", { evidence: "certified", certificate: "p3.cert" })], nm, undefined, "admitted"],
    ["an unknown evidence", [rec("strict", { evidence: "believed" })], nm, undefined, "refused"],
    ["two records under one run", [rec("strict"), rec("strict")], nm, undefined, "refused"],
    ["a record under a reading beside a finals end", [rec("reading", { point: "kk:t770-io-result-error-sorts", reading: "exhaustive" })], fin, undefined, "admitted"],
    ["a record under a reading does not stand for a strict nomodel end", [rec("reading", { point: "kk:t770-io-result-error-sorts", reading: "exhaustive" })], nm, undefined, "refused"],
    ["a record under a reading with no point", [rec("reading", { reading: "exhaustive" })], fin, undefined, "refused"],
    ["a record under a reading with no reading", [rec("reading", { point: "kk:t770-io-result-error-sorts" })], fin, undefined, "refused"],
    ["a point on a record under strict", [rec("strict", { point: "kk:t770-io-result-error-sorts" })], nm, undefined, "refused"],
    ["two records under one reading", [rec("reading", { point: "kk:t770-io-result-error-sorts", reading: "exhaustive" }), rec("reading", { point: "kk:t770-io-result-error-sorts", reading: "exhaustive" })], fin, undefined, "refused"],
    ["records under two readings", [rec("reading", { point: "kk:t770-io-result-error-sorts", reading: "exhaustive" }), rec("reading", { point: "kk:t764-array-sort", reading: "maps" })], fin, undefined, "admitted"],
  ];
  // NOMODEL_BY_KIND: the subsets a nomodel document accepts.
  const subsetsOf = (ids: string[]): string => {
    try {
      return JSON.stringify(nomodelSubsets(ids, "fixture"));
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      return "refused";
    }
  };
  const subsetCases: [string, string[], string][] = [
    ["one id: itself alone", ["kk:a"], JSON.stringify([["kk:a"]])],
    ["two ids: the whole set first, then each id", ["kk:b", "kk:a"], JSON.stringify([["kk:a", "kk:b"], ["kk:a"], ["kk:b"]])],
    ["three ids: seven subsets, by size down", ["kk:c", "kk:a", "kk:b"], JSON.stringify([["kk:a", "kk:b", "kk:c"], ["kk:a", "kk:b"], ["kk:a", "kk:c"], ["kk:b", "kk:c"], ["kk:a"], ["kk:b"], ["kk:c"]])],
    ["over the bound", ["kk:1", "kk:2", "kk:3", "kk:4", "kk:5", "kk:6", "kk:7", "kk:8", "kk:9"], "refused"],
  ];
  for (const [name, ids, want] of subsetCases) {
    const got = subsetsOf(ids);
    report(got === want, `NOMODEL_BY_KIND: ${name}`, got, want);
  }
  for (const [name, value, strict, def, want] of p3Cases) {
    const got = p3Of(value, strict, def);
    report(got === want, `p3: ${name}`, got, want);
  }
  // ENTRY_P3: an entry's [[ruling.kore.p3]] records, checked against its end as a control's.
  const entryP3Of = (kore: Record<string, unknown>): string => {
    try {
      const end = endOf(kore.end, "fixture");
      return JSON.stringify(entryP3({ ruling: { kore } }, end, false, "fixture") ?? null);
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      return "refused";
    }
  };
  const entryCases: [string, Record<string, unknown>, string][] = [
    ["a nomodel end with no record", { end: nm }, "refused"],
    ["a nomodel end with its record", { end: nm, p3: [rec("strict")] }, JSON.stringify(["kk:t836-written-facts-no-denotation"])],
    ["a nomodel end with a record of another set", { end: nm, p3: [{ ...rec("strict"), nomodel: ["kk:t840-axiom-denotes-empty-set"] }] }, "refused"],
    ["an open end with no record", { end: { open: ["kk:t400-ctor-functional"] } }, "null"],
  ];
  for (const [name, kore, want] of entryCases) {
    const got = entryP3Of(kore);
    report(got === want, `ENTRY_P3: ${name}`, got, want);
  }
  // P3_BESIDE beside BOUNDARY: the wildcard heads a document accepts after its recorded end.
  const headCases: [string, boolean, Boundary["verdict"], boolean, string[]][] = [
    ["inside, no record: none", false, "inside", false, []],
    ["inside, nomodel beside its record: done, unsupported, open, undetermined and unwritable", true, "inside", false, ["done", "unsupported", "open", "undetermined", "unwritable"]],
    ["outside, no record: unsupported and open", false, "outside", false, ["unsupported", "open"]],
    ["unjudged, no record: unsupported and open", false, "unjudged", false, ["unsupported", "open"]],
    ["unjudged, a refused end: none", false, "unjudged", true, []],
    ["outside, nomodel beside its record: done, unsupported, open, undetermined and unwritable, each once", true, "outside", false, ["done", "unsupported", "open", "undetermined", "unwritable"]],
    ["outside, a refused end: none", false, "outside", true, []],
  ];
  for (const [name, p3Beside, verdict, isRefused, want] of headCases) {
    const got = JSON.stringify(wildcardHeads(p3Beside, widenByBoundary(verdict, isRefused)));
    report(got === JSON.stringify(want), `P3_BESIDE: ${name}`, got, JSON.stringify(want));
  }
  // RULED: a P3_BESIDE document FLOW.toml runs is listed; a legacy case's, an unrecorded one's and a
  // texts/ document other than the strict one are not.
  const ruledCases: [string, Partial<Program>, boolean][] = [
    ["a control's strict document beside its record", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, p3Ids: ["kk:a"] }, true],
    ["a control's document under readings beside a record", { id: `${CONTROLS_DIR}/c1`, document: "kore-k.kk:a.r.toml", p3Ids: ["kk:a"] }, true],
    ["a control's strict document with no record", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT }, false],
    ["an entry's strict document beside its record", { id: "texts/t1", document: STRICT_DOCUMENT, p3Ids: ["kk:a"] }, true],
    ["a legacy case's document beside its record", { id: `${CASES_DIR}/k1`, document: STRICT_DOCUMENT, p3Ids: ["kk:a"] }, false],
    ["an entry's llvm document beside its record", { id: "texts/t1", document: CASE_DOCUMENT.llvm, p3Ids: ["kk:a"] }, false],
  ];
  for (const [name, p, want] of ruledCases) {
    const got = ruledByRuling(p as Program);
    report(got === want, `RULED: ${name}`, String(got), String(want));
  }
  // TICKET_VALUE: an outside or unjudged document FLOW.toml runs whose end is value-bearing (finals, undetermined or
  // unwritable) is listed "ticket-value"; an inside one, an outside one with a refused, open or ticket end,
  // and a legacy case's are not.
  const end = (e: Partial<End>): End => e as End;
  const outside = { verdict: "outside" } as Boundary;
  const inside = { verdict: "inside" } as Boundary;
  const unjudged = { verdict: "unjudged" } as Boundary;
  const ticketValueCases: [string, Partial<Program>, RuledWhy | undefined][] = [
    ["an unjudged control with a finals end", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: unjudged, end: end({ finals: [] }) }, "ticket-value"],
    ["an outside control with a finals end", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: outside, end: end({ finals: [] }) }, "ticket-value"],
    ["an outside entry's strict document with a finals end", { id: "texts/t1", document: STRICT_DOCUMENT, boundary: outside, end: end({ finals: [] }) }, "ticket-value"],
    ["an inside control with a finals end", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: inside, end: end({ finals: [] }) }, undefined],
    ["an outside control with a refused end beside", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: outside, end: end({ finals: [], refused: "kk:a" }) }, undefined],
    ["an outside control with an undetermined end", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: outside, end: end({ undetermined: "kk:t423-unstated-fact-conditional-end (7)" }) }, "ticket-value"],
    ["an outside control with an unwritable end", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: outside, end: end({ unwritable: { sort: "SortList{}", entry: "kk:a" } }) }, "ticket-value"],
    ["an outside control with an open end", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: outside, end: end({ open: ["kk:a"] }) }, undefined],
    ["an outside control with a ticket end", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: outside, end: end({ unsupported: "KK-X" }) }, undefined],
    ["an inside control with an undetermined end", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, boundary: inside, end: end({ undetermined: "kk:t423-unstated-fact-conditional-end (7)" }) }, undefined],
    ["an outside legacy case with a finals end", { id: `${CASES_DIR}/k1`, document: STRICT_DOCUMENT, boundary: outside, end: end({ finals: [] }) }, undefined],
    ["a P3_BESIDE document", { id: `${CONTROLS_DIR}/c1`, document: STRICT_DOCUMENT, p3Ids: ["kk:a"], boundary: outside, end: end({ nomodel: ["kk:a"] }) }, "p3"],
  ];
  for (const [name, p, want] of ticketValueCases) {
    const got = ruledWhy(p as Program);
    report(got === want, `TICKET_VALUE: ${name}`, String(got), String(want));
  }
  // DEFAULT_END_RESTATES without the binding: ends of keys other than finals, and the outcome's kind.
  const noFinals = (a: End, b: End, w: string): boolean => endsAgree(a, b, () => { throw new Refusal(`${w}: finals read without the binding`); }, () => null, w);
  const kindOf = (r: Restatement): string => r.kind === "agrees" ? `agrees:${r.reading}` : r.kind === "mismatch" ? `mismatch:${r.reading}` : r.kind;
  const reading = (name: string, end?: unknown): Record<string, unknown> => end === undefined ? { name } : { name, kore: { end } };
  // A reading with [reading.kore.end] and [reading.kore.default_end] (DEFAULT_END_UNDER_A_READING).
  const below = (name: string, end: unknown, defaultEnd: unknown): Record<string, unknown> => ({ name, kore: { end, default_end: defaultEnd } });
  const openBoth = { open: [own, other] };
  const both = { "fixture-point": "first", "other-point": "x" };
  const otherOnly = { "other-point": "x" };
  const restates: [string, Record<string, unknown>, string][] = [
    ["no default: none", entryOf(openOwn, { ...nomodelEnd, readings: { "other-point": "x" } }, undefined, [reading("first", nomodelEnd)]), "none"],
    ["no default_end: none", entryOf(openOwn, undefined, single, [reading("first", nomodelEnd)]), "none"],
    ["the reading's end is default_end's", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [reading("first", nomodelEnd), reading("second", { refused: "kk:t93-fixture" })]), "agrees:first"],
    ["the reading's end is another", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [reading("first", { refused: "kk:t93-fixture" }), reading("second", nomodelEnd)]), "mismatch:first"],
    ["open ends agree as sets", entryOf(openOwn, { open: [other, "kk:t94-fixture"], readings: { "fixture-point": "first" } }, single, [reading("first", { open: ["kk:t94-fixture", other] })]), "agrees:first"],
    ["a policy: the pick readings names", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "second" } }, policy, [reading("first", { refused: "kk:t93-fixture" }), reading("second", nomodelEnd)]), "agrees:second"],
    ["a policy: the pick's end is another", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "second" } }, policy, [reading("first", nomodelEnd), reading("second", { refused: "kk:t93-fixture" })]), "mismatch:second"],
    ["a reading with no structured end", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [reading("first")]), "unchecked"],
    ["a reading's end outside kore is none", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [{ name: "first", end: nomodelEnd }]), "unchecked"],
    ["under two readings", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first", "other-point": "x" } }, single, [reading("first", nomodelEnd)]), "unchecked"],
    ["under another entry's default only", entryOf(openOwn, { ...nomodelEnd, readings: { "other-point": "x" } }, single, [reading("first", nomodelEnd)]), "unchecked"],
    ["a reading that is not the default's", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "second" } }, single, [reading("second", nomodelEnd)]), "refused"],
    // TAKEN_NOMODEL: a reading's end may name its own id in nomodel (a default-mode end names an
    // entry, so the two differ), never another reading's
    ["a reading's nomodel names its own id", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [reading("first", { nomodel: ["kk:t90-fixture#first"] })]), "mismatch:first"],
    ["a reading's nomodel names another reading", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [reading("first", { nomodel: ["kk:t90-fixture#second"] })]), "refused"],
    ["an alias's nomodel names its target", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [{ name: "first", same_as: "kk:t92-fixture#maps", kore: { end: { nomodel: ["kk:t92-fixture#maps"] } } }]), "mismatch:first"],
    // NOMODEL_SET: at an entry's end too, the plain string is refused (the earlier spelling)
    ["an entry reading's nomodel as a plain string", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [reading("first", { nomodel: "kk:t90-fixture#first" })]), "refused"],
    ["a default_end's nomodel names a reading", entryOf(openOwn, { nomodel: ["kk:t90-fixture#first"], readings: { "fixture-point": "first" } }, single, [reading("first", nomodelEnd)]), "refused"],
    // DEFAULT_END_POLICY: the policy's own name is unchecked, whatever its picks' ends; another
    // name is refused, and so is a policy's name at a default of one reading.
    ["a policy: its own name", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "least-candidate" } }, policy, [reading("first", { refused: "kk:t93-fixture" }), reading("second", nomodelEnd)]), "unchecked"],
    ["a policy: its own name, no reading stating an end", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "least-candidate" } }, policy, [reading("first"), reading("second")]), "unchecked"],
    ["a policy: a name that is neither a pick nor the policy", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "rest" } }, policy, [reading("first", nomodelEnd)]), "refused"],
    ["a policy's name at a default of one reading", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "least-candidate" } }, { ...single, policy: "least-candidate" }, [reading("first", nomodelEnd)]), "refused"],
    // DEFAULT_END_UNDER_A_READING: default_end under the entry's own default and another entry's;
    // the reading's end is open on that other id, and its [reading.kore.default_end] is the comparand.
    ["under a reading: its default_end is default_end's", entryOf(openBoth, { ...nomodelEnd, readings: both }, single, [below("first", { open: other }, { ...nomodelEnd, readings: otherOnly }), reading("second", { open: other })]), "agrees:first"],
    ["under a reading: its default_end is another", entryOf(openBoth, { ...nomodelEnd, readings: both }, single, [below("first", { open: other }, { refused: "kk:t93-fixture", readings: otherOnly })]), "mismatch:first"],
    ["under a reading: a policy's pick", entryOf(openBoth, { ...nomodelEnd, readings: { "fixture-point": "second", "other-point": "x" } }, policy, [reading("first", { open: other }), below("second", { open: other }, { ...nomodelEnd, readings: otherOnly })]), "agrees:second"],
    ["under a reading: no default_end of the reading", entryOf(openBoth, { ...nomodelEnd, readings: both }, single, [reading("first", { open: other })]), "unchecked"],
    ["under a reading: its readings name another reading", entryOf(openBoth, { ...nomodelEnd, readings: both }, single, [below("first", { open: other }, { ...nomodelEnd, readings: { "other-point": "y" } })]), "refused"],
    ["under a reading: its readings name one more", entryOf(openBoth, { ...nomodelEnd, readings: both }, single, [below("first", { open: other }, { ...nomodelEnd, readings: { ...otherOnly, "third-point": "z" } })]), "refused"],
    ["under a reading: its readings name the entry's own", entryOf(openBoth, { ...nomodelEnd, readings: both }, single, [below("first", { open: other }, { ...nomodelEnd, readings: both })]), "refused"],
    ["under a reading: beside a reading end that is not open", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "first" } }, single, [below("first", nomodelEnd, { ...nomodelEnd, readings: otherOnly })]), "refused"],
    ["under a reading: no readings in its default_end", entryOf(openBoth, { ...nomodelEnd, readings: both }, single, [below("first", { open: other }, { ...nomodelEnd })]), "refused"],
  ];
  for (const [name, entry, want] of restates) {
    let got: string;
    try {
      got = kindOf(restatement(entry, name, noFinals));
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      got = "refused";
    }
    report(got === want, `restates: ${name}`, got, want);
  }
  // DEFAULT_END_POLICY_COUNTED: which parameters are policies' (a default with a policy and no
  // reading), which parameters an entry or a case names by its policy's own name, and the line.
  const policies = policiesOf([
    entryOf(openOwn, undefined, policy),
    entryOf(openOwn, undefined, { ...single, parameter: "fixture-single", policy: "least-candidate" }),
    entryOf(openOwn, undefined, [{ parameter: "fixture-other", point: "two", policy: "per-case", picks: ["third", "fourth"], decided_by: "KCore", reason: "r" }]),
    entryOf(openOwn, undefined, undefined),
  ]);
  const policyMap = JSON.stringify([...policies].sort());
  const wantMap = JSON.stringify([["fixture-other", "per-case"], ["fixture-point", "least-candidate"]]);
  report(policyMap === wantMap, "policy count: the policies' parameters", policyMap, wantMap);
  const named: [string, Record<string, unknown>, string][] = [
    ["an entry under its own policy's name", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "least-candidate" } }, policy), "fixture-point"],
    ["an entry under a pick", entryOf(openOwn, { ...nomodelEnd, readings: { "fixture-point": "second" } }, policy), ""],
    ["a case under another entry's policy's name", entryOf({ open: [own, other] }, { ...nomodelEnd, readings: { "fixture-point": "least-candidate" } }, undefined), "fixture-point"],
    ["a case under two policies' names and a pick", entryOf({ open: [own, other] }, { ...nomodelEnd, readings: { "fixture-point": "least-candidate", "fixture-other": "per-case", "fixture-single": "first" } }, undefined), "fixture-other,fixture-point"],
    ["a policy's name at a default of one reading", entryOf({ open: [own, other] }, { ...nomodelEnd, readings: { "fixture-single": "least-candidate" } }, undefined), ""],
    ["another policy's name", entryOf({ open: [own, other] }, { ...nomodelEnd, readings: { "fixture-point": "per-case" } }, undefined), ""],
    ["no default_end", entryOf(openOwn, undefined, policy), ""],
  ];
  for (const [name, entry, want] of named) {
    const got = policyNamed(entry, policies).join(",");
    report(got === want, `policy count: ${name}`, got, want);
  }
  const line = restatementSummary({ agreed: 2, mismatches: 0, unchecked: 1, policyTexts: 1, policyCases: 3 });
  const wantLine = `default_end restatements: 2 agree, 0 mismatch, 1 unchecked (${DEFAULT_END_RESTATES}); under a policy's own name: 1 text entries, 3 cases (${DEFAULT_END_POLICY_COUNTED})`;
  report(line === wantLine, "policy count: the summary line", line, wantLine);
  // ENDS_AGREE over finals, through the binding: patterns built as typed KORE JSON of t410's
  // constants and printed by the binding.
  if (run === undefined) {
    process.stdout.write(`skipped: the finals fixtures of ${ENDS_AGREE.split(" by ")[0]} (they need --binding and --definition)\n`);
    return { failed, cases };
  }
  // R13A-05/07. Absence of a schematic reason alone would let an unjudged
  // verdict pass, admitting a ticket. Each twin states a real schematic pair.
  for (const id of ["c9270-boundary3-claim", "c9271-boundary3-payload"]) {
    const dir = `${CONTROLS_DIR}/${id}`;
    const text = read(`${dir}/${id}.kore`);
    const start = read(`${dir}/start.kore`);
    const original = boundaryOf(run.binding, text, "MAIN", start);
    report(original.verdict === "inside", `${id} owes its end`, original.verdict, "inside");
    const pairs = run.binding.KoreDefinition.parse(text).sentences({ kind: "Axiom", attribute: "subsort" });
    const twin = run.binding.replaceKoreAttributes(text, pairs.map(({ module, index, sentence }) => ({
      module, index, attributes: (sentence as { attributes: KorePattern[] }).attributes
        .filter((a) => a.name !== "simplification")
        .map((a) => a.name === "subsort" ? { ...a, args: [] } : a),
    })));
    const actual = boundaryOf(run.binding, twin, "MAIN", start);
    report(actual.verdict === "outside" && actual.reasons.some((r) => r.kind === "schematic-subsort"),
      `${id} with a schematic pair`, actual.verdict, "outside with schematic-subsort");
  }
  // The ground pair on c7135's claim must also be absent from the closure.
  // Dropping only the missing-sentence diagnostic would conceal this use.
  {
    const id = "c7135-readord3-claim-subsort-no-link";
    const dir = `${CONTROLS_DIR}/${id}`;
    const actual = boundaryOf(run.binding, read(`${dir}/${id}.kore`), "C7135-READORD3-CLAIM-SUBSORT-NO-LINK", read(`${dir}/start.kore`));
    const kinds = actual.reasons.map((r) => r.kind);
    report(actual.verdict === "unjudged" && kinds.includes("injection-off-relation") && !kinds.includes("subsort-axiom-not-injection"),
      id, `${actual.verdict}: ${kinds.join(", ")}`, "unjudged with injection-off-relation");
  }
  // c8110 states the pair by attribute alone. In c8113, removing the
  // attributes leaves the one-value sentence. Neither route needs a value run.
  for (const [id, attributeOnly] of [["c8110-naming4-unit-void", true], ["c8113-naming4-overload-cycle", false]] as const) {
    const dir = `${CONTROLS_DIR}/${id}`;
    const text = read(`${dir}/${id}.kore`);
    const start = read(`${dir}/start.kore`);
    const pairs = run.binding.KoreDefinition.parse(text).sentences({ kind: "Axiom", attribute: "subsort" });
    const without = run.binding.replaceKoreAttributes(text, pairs.map(({ module, index }) => ({ module, index, attributes: [] })));
    const payload = run.binding.replaceKoreAttributes(text, pairs.map(({ module, index, sentence }) => ({
      module, index, attributes: (sentence as { attributes: KorePattern[] }).attributes
        .map((a) => a.name === "subsort" ? { ...a, args: [{ tag: "String", value: "note" }] } : a),
    })));
    const claims = run.binding.replaceKoreAttributes(text, pairs.map(({ module, index, sentence }) => ({
      module, index, attributes: [...(sentence as { attributes: unknown[] }).attributes,
        { tag: "App", name: "simplification", sorts: [], args: [] }],
    })));
    for (const [source, label, want] of [
      [text, "as written", true], [without, "without attributes", !attributeOnly],
      [payload, "with a payload", !attributeOnly], [claims, "on claims", false],
    ] as const) {
      const verdict = boundaryOf(run.binding, source, "M", start);
      const got = verdict.verdict === "outside" && verdict.reasons.some((r) => r.kind === "schematic-subsort");
      report(got === want, `schematic subsort in ${id} ${label}`, String(got), String(want));
    }
  }
  const constant = (name: string): string => run.binding.printKore({ format: "KORE", version: 1, term: { tag: "App", name, sorts: [], args: [] } });
  const [b, c] = ["Lblb", "Lblc"].map(constant);
  const reader = canonicalReader(run.binding, run.kore, { file: FIXTURE_TEXT, excerpt: false });
  const agree = (x: End, y: End, w: string): boolean => endsAgree(x, y, reader, run.binding.kastFirstDifference, w);
  const finals: [string, End, End, boolean][] = [
    ["one final, the same", { finals: [b] }, { finals: [b] }, true],
    ["one final, another", { finals: [b] }, { finals: [c] }, false],
    ["two finals in two orders", { finals: [b, c] }, { finals: [c, b] }, true],
    ["one final against two", { finals: [b] }, { finals: [b, c] }, false],
    ["one final repeated against two", { finals: [b, b] }, { finals: [b, c] }, false],
    ["no final against none", { finals: [] }, { finals: [] }, true],
    ["finals against open", { finals: [b] }, { open: [own] }, false],
  ];
  for (const [name, x, y, want] of finals) {
    const got = agree(x, y, name);
    report(got === want, `${ENDS_AGREE.split(" by ")[0]}: ${name}`, got ? "agree" : "differ", want ? "agree" : "differ");
  }
  // EXACT_STRICT_DEFAULT: a default end beside an exact strict end is admitted where the two differ by
  // meaning, and refused where they agree (the strict end is then the default-mode end, not repeated).
  // Q23FIN: an agreeing default end is admitted where every parameter its defaults record is a
  // naming-only point's at its unnamed decided reading.
  const unnamedNaming = new Map([["p-unnamed", "rest"]]);
  const otherDefaults = { q: "x" };
  const exactCases: [string, End, End, Record<string, string>, string][] = [
    ["a default end that names what the strict end leaves unnamed", { finals: [b] }, { finals: [c] }, otherDefaults, "admitted"],
    ["a default end with no final beside a strict final", { finals: [b] }, { finals: [] }, otherDefaults, "admitted"],
    ["a default end equal to the strict end", { finals: [b] }, { finals: [b] }, otherDefaults, "refused"],
    ["a default end equal to the strict end in another order", { finals: [b, c] }, { finals: [c, b] }, otherDefaults, "refused"],
    ["a default end equal to the strict end at a naming-only point's unnamed decision", { finals: [b] }, { finals: [b] }, { "p-unnamed": "rest" }, "admitted"],
    ["a default end equal to the strict end at that parameter's other reading", { finals: [b] }, { finals: [b] }, { "p-unnamed": "named" }, "refused"],
    ["a default end equal to the strict end at that decision and another parameter", { finals: [b] }, { finals: [b] }, { "p-unnamed": "rest", ...otherDefaults }, "refused"],
  ];
  for (const [name, strict, def, defaults, want] of exactCases) {
    const got = exactStrictRepeats(strict, def, agree, name, defaults, unnamedNaming) === undefined ? "admitted" : "refused";
    report(got === want, `EXACT_STRICT_DEFAULT: ${name}`, got, want);
  }
  // WRITTEN_END on fixed ends over t410's text, at its start's sort: patterns built as typed KORE
  // JSON and printed by the binding.
  {
    const S = { tag: "SortApp", name: "SortS", args: [] };
    const K = { tag: "SortApp", name: "SortK", args: [] };
    const app = (name: string): KorePattern => ({ tag: "App", name, sorts: [], args: [] }) as KorePattern;
    const print = (term: unknown): string => run.binding.printKore({ format: "KORE", version: 1, term: term as KorePattern });
    const and = (...patterns: unknown[]) => ({ tag: "And", sort: S, patterns });
    const def = run.binding.KoreDefinition.parse(read(FIXTURE_TEXT));
    const module = def.moduleNames()[0];
    const frame = endStart(run.binding, def, module, path.join(path.dirname(FIXTURE_TEXT), "start.kore"), "WRITTEN_END fixture");
    const ends: [string, unknown[], "written" | "refused"][] = [
      ["a term", [app("Lblb")], "written"],
      ["W1's conditioned final", [and(app("Lblb"), { tag: "Not", sort: S, arg: app("Lbla") })], "written"],
      ["an \\or final", [{ tag: "Or", sort: S, patterns: [app("Lblb"), app("Lblc")] }], "refused"],
      ["a \\bottom final", [{ tag: "Bottom", sort: S }], "refused"],
      ["a final written twice", [app("Lblb"), app("Lblb")], "refused"],
      ["a \\ceil absorption removes", [and(app("Lblb"), { tag: "Ceil", argSort: S, sort: S, arg: app("Lblb") })], "refused"],
      ["a condition of an undeclared symbol", [and(app("Lblb"), { tag: "Not", sort: S, arg: app("Lblz") })], "refused"],
      ["a condition at an undeclared sort", [and(app("Lblb"), { tag: "Top", sort: K })], "refused"],
      // t410's start is ground, so a final's free variable is an unbound name.
      ["a free variable the start lacks", [and(app("Lblb"), { tag: "Not", sort: S, arg: { tag: "EVar", name: "X", sort: S } })], "refused"],
    ];
    for (const [name, terms, want] of ends) {
      let got: string;
      try {
        writtenFinals(run.binding, def, module, frame, terms.map(print), name);
        got = "written";
      } catch (e) {
        if (!(e instanceof Refusal)) throw e;
        got = "refused";
      }
      report(got === want, `written end: ${name}`, got, want);
    }
  }
  const t410Like =(defaultEnd: string[], readingEnd: string[]): Record<string, unknown> =>
    entryOf(openOwn, { finals: defaultEnd, readings: { "fixture-point": "first" } }, single, [reading("first", { finals: readingEnd }), reading("second", { finals: [c] })]);
  const t410Below = (defaultEnd: string[], readingEnd: string[]): Record<string, unknown> =>
    entryOf(openBoth, { finals: defaultEnd, readings: both }, single, [below("first", { open: other }, { finals: readingEnd, readings: otherOnly }), below("second", { open: other }, { finals: [c], readings: otherOnly })]);
  for (const [name, entry, want] of [
    ["finals: default_end is the reading's", t410Like([b], [b]), "agrees:first"],
    ["finals: default_end is another reading's", t410Like([c], [b]), "mismatch:first"],
    // DEFAULT_END_UNDER_A_READING, t410's shape since T400RECF: each reading's end open on another
    // id, its finals in its [reading.kore.default_end] under that id's default.
    ["finals under a reading: default_end is the reading's default_end", t410Below([b], [b]), "agrees:first"],
    ["finals under a reading: default_end is another", t410Below([c], [b]), "mismatch:first"],
  ] as [string, Record<string, unknown>, string][]) {
    const got = kindOf(restatement(entry, name, agree));
    report(got === want, `restates: ${name}`, got, want);
  }
  // EXCERPT_TEXT: a case's kore.txt is named as an excerpt and read as one; a file that reads as
  // neither a definition nor an excerpt is refused (a Refusal, not the binding's error).
  const excerpt = entryText(readToml(path.join(corpusRoot, FIXTURE_EXCERPT_CASE, "entry.toml")), FIXTURE_EXCERPT_CASE);
  report(excerpt !== undefined && excerpt.excerpt && excerpt.file === path.join(FIXTURE_EXCERPT_CASE, "kore.txt"), `excerpt: ${FIXTURE_EXCERPT_CASE} names its kore.txt as an excerpt`, JSON.stringify(excerpt), "its kore.txt, excerpt");
  const readsAs = (text: TextRef): string => {
    try {
      canonicalReader(run.binding, run.kore, text)(b, `excerpt fixture ${text.file}`);
      return "read";
    } catch (e) {
      if (e instanceof NoSignature) return "no signature";
      if (e instanceof Refusal) return "refused";
      return `thrown: ${e}`;
    }
  };
  for (const [name, text, want] of [
    [`${FIXTURE_EXCERPT_CASE}'s kore.txt reads as an excerpt, no signature for a final`, excerpt ?? { file: "", excerpt: true }, "no signature"],
    [`${FIXTURE_NOT_KORE} as a definition is refused`, { file: FIXTURE_NOT_KORE, excerpt: false }, "refused"],
    [`${FIXTURE_NOT_KORE} as an excerpt is refused`, { file: FIXTURE_NOT_KORE, excerpt: true }, "refused"],
  ] as [string, TextRef, string][]) {
    const got = readsAs(text);
    report(got === want, `excerpt: ${name}`, got, want);
  }
  // P3_BESIDE's wildcard answers, through the binding: each head applied to one KAST variable `_` per
  // argument (WILDCARD_ARITY), printed and read back as the term built.
  for (const [h, arity] of [["done", 1], ["unsupported", 1], ["open", 1], ["undetermined", 1], ["unwritable", 2]] as [string, number][]) {
    const [term] = wildcardAnswers(run.binding, [h]);
    const t = (term as { term: { node: string; label?: { name: string }; args?: { node: string; name?: string }[] } }).term;
    const shape = t.node === "KApply" && t.label?.name === h && t.args?.length === arity && t.args.every((a) => a.node === "KVariable" && a.name === "_");
    const back = run.binding.kastFirstDifference(run.binding.parseKast(run.binding.printKast(term)).kast, term) === null;
    report(shape && back, `P3_BESIDE: the wildcard answer ${h} has ${arity} argument(s), each _, and reads back`, `${shape},${back}`, "true,true");
  }
  // ACCEPTED_ANSWERS through the binding, on a P3_BESIDE control's text: each accepted answer as printed,
  // and its condition's head; open with a fixture registry that leaves one point undecided and with none.
  {
    const b = run.binding;
    const shown = (a: Accepted): string => `${b.printKast(a.answer)}${a.requires === undefined ? "" : ` requires ${(a.requires as { term: { label?: { name: string } } }).term.label?.name}`}`;
    const p3Program = { id: `${CONTROLS_DIR}/c102-kerr-t35-implies-kept`, text: "c102-kerr-t35-implies-kept.kore" } as Program;
    const unwritable = lacksRole(b, p3Program) ? ["unwritable(_,_)"] : [];
    const saved = undecidedRead;
    for (const [name, undecided, heads, p3, want] of [
      ["P3_BESIDE, no point undecided", [], P3_BESIDE_HEADS, true, ["done(_)", "unsupported(T) requires Set:in", b.printKast(b.kastApply("undetermined", [b.kastToken(`"${UNDETERMINED_ENTRY}"`, "String")])), ...unwritable]],
      ["P3_BESIDE, one point undecided", ["kk:t1-x"], ["open"], true, ["open(S) requires _andBool_"]],
      ["outside alone, no point undecided", [], ["unsupported", "open"], false, ["unsupported(_)"]],
      ["outside alone, one point undecided", ["kk:t1-x"], ["unsupported", "open"], false, ["unsupported(_)", "open(S) requires _andBool_"]],
    ] as [string, string[], string[], boolean, string[]][]) {
      undecidedRead = undecided;
      const got = JSON.stringify(acceptedAnswers(b, p3Program, heads, p3).map(shown));
      report(got === JSON.stringify(want), `ACCEPTED_ANSWERS: ${name}`, got, JSON.stringify(want));
    }
    undecidedRead = saved;
  }
  return { failed, cases };
}

// The rules UNKNOWN_HYPOTHESIS and READINGS_INADMISSIBLE on fixed cases, against the read-table.
// Each case: the ids, and what classify must give: the admitted ids, "inadmissible", or "refused".
function selfTest(run?: { binding: Binding; kore: ReturnType<Binding["RunnableDefinition"]["open"]> }): number {
  const tableOf = readingsTable();
  const blocks = "kk:t03-applied-rule-blocks#applied-blocks";
  const noBlock = "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block";
  const cases: [string, string[], string[] | "inadmissible" | "refused"][] = [
    ["none: the strict run", [], []],
    ["applied-blocks alone", [blocks], [blocks]],
    ["undefined-rhs-does-not-block alone", [noBlock], [noBlock]],
    ["both readings of t03's point", [blocks, noBlock], "inadmissible"],
    ["both readings, the other order", [noBlock, blocks], "inadmissible"],
    ["a reading of kk:t411, in no row", ["kk:t411-rewrite-free-set-variable#model-condition"], "inadmissible"],
    ["a reading t03 does not have", ["kk:t03-applied-rule-blocks#blocks"], "inadmissible"],
    ["an unknown id beside a known one", [blocks, "kk:t214-eq-nonexec-owise#in-order"], "inadmissible"],
    ["one id listed twice", [blocks, blocks], "refused"],
  ];
  let failed = 0;
  // END_BLOCKS's shape: the `end` value of an end.toml, and the document names blocksOf and classify
  // give, or "refused".
  const shapes: [string, unknown, string[] | "refused"][] = [
    ["a plain [end]", { finals: [] }, "refused"],
    ["no block", [], "refused"],
    ["one strict block", [{ finals: [] }], [STRICT_DOCUMENT]],
    ["strict with readings = []", [{ finals: [], readings: [] }], [STRICT_DOCUMENT]],
    ["two strict blocks", [{ finals: [] }, { open: "kk:t03-applied-rule-blocks" }], "refused"],
    ["no strict block", [{ finals: [], readings: [blocks] }], "refused"],
    ["one set of readings twice, in two orders", [{ finals: [] }, { finals: [], readings: [blocks, noBlock] }, { finals: [], readings: [noBlock, blocks] }], "refused"],
    ["strict and each t03 reading", [{ open: "kk:t03-applied-rule-blocks" }, { finals: [], readings: [blocks] }, { unsupported: "KK-PLACEHOLDER", readings: [noBlock] }],
      [STRICT_DOCUMENT, "kore-k.t03-applied-rule-blocks.applied-blocks.toml", "kore-k.t03-applied-rule-blocks.undefined-rhs-does-not-block.toml"]],
    ["a block with two end keys", [{ finals: [], open: "kk:t03-applied-rule-blocks" }], "refused"],
    // END_DEFAULTS: the keys change no document
    ["strict with defaults", [{ finals: [], defaults: { "constructor-term-value-count": "one-value" } }], [STRICT_DOCUMENT]],
    ["strict with defaults and a marker, beside a reading block",
      [{ open: "kk:t03-applied-rule-blocks", defaults: { "constructor-term-value-count": "one-value" }, spurious: [{ mutant: "t400-at-least-one-taken", reason: "r" }] }, { finals: [], readings: [blocks] }],
      [STRICT_DOCUMENT, "kore-k.t03-applied-rule-blocks.applied-blocks.toml"]],
    ["defaults empty", [{ finals: [], defaults: {} }], "refused"],
    ["defaults not a table", [{ finals: [], defaults: ["one-value"] }], "refused"],
    ["a default's reading not a string", [{ finals: [], defaults: { "constructor-term-value-count": 1 } }], "refused"],
    ["defaults on a reading block", [{ finals: [] }, { finals: [], readings: [blocks], defaults: { "constructor-term-value-count": "one-value" } }], "refused"],
    ["a marker with no reason", [{ finals: [], spurious: [{ mutant: "t400-at-least-one-taken" }] }], "refused"],
    ["a marker with a blank reason", [{ finals: [], spurious: [{ mutant: "t400-at-least-one-taken", reason: " " }] }], "refused"],
    ["a marker with another key", [{ finals: [], spurious: [{ mutant: "m", reason: "r", readings: [] }] }], "refused"],
    ["one mutant marked twice", [{ finals: [], spurious: [{ mutant: "m", reason: "r" }, { mutant: "m", reason: "s" }] }], "refused"],
    // TAKEN_NOMODEL: a block under a reading names that reading in nomodel; the strict block, and a
    // block under another reading, do not
    ["a reading block's nomodel names its reading", [{ open: "kk:t03-applied-rule-blocks" }, { nomodel: [blocks], readings: [blocks] }],
      [STRICT_DOCUMENT, "kore-k.t03-applied-rule-blocks.applied-blocks.toml"]],
    ["a reading block's nomodel names an entry", [{ open: "kk:t03-applied-rule-blocks" }, { nomodel: ["kk:t03-applied-rule-blocks"], readings: [blocks] }],
      [STRICT_DOCUMENT, "kore-k.t03-applied-rule-blocks.applied-blocks.toml"]],
    ["a reading block's nomodel names another reading", [{ open: "kk:t03-applied-rule-blocks" }, { nomodel: [noBlock], readings: [blocks] }], "refused"],
    ["the strict block's nomodel names a reading", [{ nomodel: [blocks] }], "refused"],
    // NOMODEL_SET: a control's nomodel is an array of distinct ids, a set; the plain string is refused
    ["a nomodel of two ids", [{ nomodel: ["kk:t210-eq-several-owise", "kk:t12-eq-priority-owise"] }], [STRICT_DOCUMENT]],
    ["a control's nomodel as a plain string", [{ nomodel: "kk:t12-eq-priority-owise" }], "refused"],
    ["a nomodel naming an id twice", [{ nomodel: ["kk:t12-eq-priority-owise", "kk:t12-eq-priority-owise"] }], "refused"],
    ["an empty nomodel", [{ nomodel: [] }], "refused"],
    ["a reading block's refused names its reading", [{ open: "kk:t03-applied-rule-blocks" }, { refused: blocks, readings: [blocks] }], "refused"],
  ];
  for (const [name, value, want] of shapes) {
    let got: string[] | "refused";
    try {
      got = blocksOf(value, name).map((b) => {
        const r = classify(tableOf, b.readings, name);
        return "inadmissible" in r ? "inadmissible" : r.document;
      });
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      got = "refused";
    }
    const ok = JSON.stringify(got) === JSON.stringify(want);
    if (!ok) failed++;
    process.stdout.write(`${ok ? "ok" : "FAIL"}: ${name}: ${JSON.stringify(got)}${ok ? "" : `, expected ${JSON.stringify(want)}`}\n`);
  }
  // The keys of an end.toml (controlKeys): `readings` outside a block, module_absent.
  const keyCases: [string, Record<string, unknown>, boolean][] = [
    ["module, argument, end", { module: "M", argument: "a", end: [] }, true],
    ["readings outside a block", { module: "M", argument: "a", end: [], readings: [blocks] }, false],
    ["module_absent = true", { module: "M", argument: "a", end: [], module_absent: true }, true],
    ["[[p3]] records", { module: "M", argument: "a", end: [], p3: [] }, true],
    ["module_absent = false", { module: "M", argument: "a", end: [], module_absent: false }, false],
  ];
  for (const [name, doc, want] of keyCases) {
    let got = true;
    try {
      controlKeys(doc, name);
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      got = false;
    }
    if (got !== want) failed++;
    process.stdout.write(`${got === want ? "ok" : "FAIL"}: ${name}: ${got ? "admitted" : "refused"}\n`);
  }
  for (const [name, ids, want] of cases) {
    let got: string[] | "inadmissible" | "refused";
    try {
      const r = classify(tableOf, ids, name);
      got = "inadmissible" in r ? "inadmissible" : r.readings;
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      got = "refused";
    }
    const ok = JSON.stringify(got) === JSON.stringify(want);
    if (!ok) failed++;
    process.stdout.write(`${ok ? "ok" : "FAIL"}: ${name}: ${JSON.stringify(got)}${ok ? "" : `, expected ${JSON.stringify(want)}`}\n`);
  }
  // Reading ids at an entry of several points (../SCHEMA.md 2.4, "Reading ids"): rows checked
  // against an entry of t143's shape, given here as its parsed entry.toml, and against the
  // committed t143 itself; then classify over the rows admitted.
  const E = "t143-float-special-operands";
  const ALL = ["abs-zero", "abs-infinity", "abs-nan", "neg-zero", "neg-infinity", "neg-nan"];
  const shaped: Record<string, unknown> = {
    id: E,
    default: [{ parameter: "float-abs-zero", point: "abs-zero", reading: "abs-positive-zero" }],
    reading: [
      { name: "signed-limits" },
      { name: "rest", points: ALL },
      { name: "abs-positive-zero", points: ["abs-zero"] },
      { name: "keeps-zero", points: ["abs-zero"] },
      { name: "neg-flip-zero", points: ["neg-zero"] },
    ],
  };
  const oneShaped: Record<string, unknown> = { id: "t03-applied-rule-blocks", reading: [{ name: "applied-blocks" }] };
  const row = (id: string, entry: string, reading: string, point: string) => ({ id, entry, reading, point });
  const at = (p: string, r: string) => row(`kk:${E}/${p}#${r}`, E, r, `${E}/${p}`);
  const committed = readToml(path.join(corpusRoot, "texts", E, "entry.toml"));
  const rowCases: [string, Record<string, string>, Record<string, unknown>, boolean][] = [
    ["a reading at its point", at("abs-zero", "abs-positive-zero"), shaped, true],
    ["rest at abs-zero", at("abs-zero", "rest"), shaped, true],
    ["rest at neg-nan", at("neg-nan", "rest"), shaped, true],
    ["rest at abs-zero, the committed t143", at("abs-zero", "rest"), committed, true],
    ["neg-flip-zero at neg-zero, the committed t143", at("neg-zero", "neg-flip-zero"), committed, true],
    ["a reading at a point it is not of", at("neg-zero", "abs-positive-zero"), shaped, false],
    ["a reading of no point", at("abs-zero", "signed-limits"), shaped, false],
    ["the one-point id at an entry of several", row(`kk:${E}#rest`, E, "rest", `${E}/abs-zero`), shaped, false],
    ["the one-point id and point at an entry of several", row(`kk:${E}#rest`, E, "rest", E), shaped, false],
    ["id and point of two points", row(`kk:${E}/abs-zero#rest`, E, "rest", `${E}/neg-zero`), shaped, false],
    ["the several-point id at an entry of one", row("kk:t03-applied-rule-blocks/p#applied-blocks", "t03-applied-rule-blocks", "applied-blocks", "t03-applied-rule-blocks/p"), oneShaped, false],
    ["the one-point id at an entry of one", row("kk:t03-applied-rule-blocks#applied-blocks", "t03-applied-rule-blocks", "applied-blocks", "t03-applied-rule-blocks"), oneShaped, true],
  ];
  const several = new Map<string, Hypothesis>();
  for (const [name, r, e, want] of rowCases) {
    let got = true;
    try {
      const h = hypothesisOf(r, e, name);
      if (e === shaped) several.set(h.id, h);
    } catch (err) {
      if (!(err instanceof Refusal)) throw err;
      got = false;
    }
    if (got !== want) failed++;
    process.stdout.write(`${got === want ? "ok" : "FAIL"}: ${name}: ${got ? "admitted" : "refused"}\n`);
  }
  const zero = `kk:${E}/abs-zero#abs-positive-zero`, restZero = `kk:${E}/abs-zero#rest`, restNan = `kk:${E}/neg-nan#rest`;
  const severalCases: [string, string[], string | "inadmissible"][] = [
    ["two readings of one point, abs-zero", [zero, restZero], "inadmissible"],
    ["rest at two points", [restZero, restNan], `kore-k.${E}.abs-zero.rest+${E}.neg-nan.rest.toml`],
    ["readings of two points", [restNan, zero], `kore-k.${E}.abs-zero.abs-positive-zero+${E}.neg-nan.rest.toml`],
    ["rest at one point", [restNan], `kore-k.${E}.neg-nan.rest.toml`],
  ];
  for (const [name, ids, want] of severalCases) {
    const r = classify(several, ids, name);
    const got = "inadmissible" in r ? "inadmissible" : r.document;
    const ok = got === want;
    if (!ok) failed++;
    process.stdout.write(`${ok ? "ok" : "FAIL"}: ${name}: ${got}${ok ? "" : `, expected ${want}`}\n`);
  }
  // The batched TOML read (prefetchToml) gives each committed file what a single read gives, and a
  // file it was not given is not in its answer.
  const tomlFiles = [path.join(corpusRoot, READINGS_TABLE), path.join(corpusRoot, "texts", E, "entry.toml"), path.join(corpusRoot, CONTROLS_DIR, "c232-collslice-cell-map-order", "end.toml")];
  const batch = readTomlMany(tomlFiles.slice(0, 2));
  const tomlCases: [string, boolean][] = [
    ...tomlFiles.slice(0, 2).map((f): [string, boolean] => [`batched read of ${path.relative(corpusRoot, f)} equals its single read`, batch.get(f) !== undefined && JSON.stringify(JSON.parse(batch.get(f) as string)) === JSON.stringify(readTomlOne(f))]),
    [`a file not given to the batch is not in its answer`, !batch.has(tomlFiles[2])],
  ];
  for (const [name, ok] of tomlCases) {
    if (!ok) failed++;
    process.stdout.write(`${ok ? "ok" : "FAIL"}: ${name}\n`);
  }
  // TICKET_ROWS: a ticket kore.k can answer needs a row; a catalogue id or prose a constant holds,
  // and a row no constant answers (a work ticket), are no refusal.
  const ticketRowCases: [string, string[], string[], string[]][] = [
    ["every ticket a row", ["KK-EQ-CYCLE", "KK-WAVE0-S2-HOOK"], ["KK-EQ-CYCLE", "KK-WAVE0-S2-HOOK"], []],
    ["a ticket with no row", ["KK-EQ-CYCLE", "KK-EQ-OFF-FORM"], ["KK-EQ-CYCLE"], ["KK-EQ-OFF-FORM"]],
    ["a catalogue id and prose are no tickets", ["kk:t409-priority-not-numeral", "hasDomainValues or INT.Int", "kk:t423-unstated-fact-conditional-end (7)"], [], []],
    ["a row no constant answers", [], ["KK-READER-RAW-LITERAL"], []],
  ];
  for (const [name, values, rows, want] of ticketRowCases) {
    const got = ticketsWithoutRow(values, rows);
    const ok = JSON.stringify(got) === JSON.stringify(want);
    if (!ok) failed++;
    process.stdout.write(`${ok ? "ok" : "FAIL"}: ${name}: ${JSON.stringify(got)}${ok ? "" : `, expected ${JSON.stringify(want)}`}\n`);
  }
  // PROVENANCE: a binding is refused unless the digest it was built from is the tree's.
  const built = (identity: string, tree: string | null): Provenance => ({ buildIdentity: () => identity, sourceDigestOf: () => tree });
  const provenanceCases: [string, Provenance, boolean][] = [
    ["a binding built from this tree's digest", built("0.8.0+src.aa11", "aa11"), false],
    ["a binding built before the tree's last source change", built("0.8.0+src.aa11", "bb22"), true],
    ["a binding with no build identity", {}, true],
    ["a binding whose identity is unverified", built("0.8.0+unverified", "aa11"), true],
    ["a tree whose digest cannot be had", built("0.8.0+src.aa11", null), true],
  ];
  for (const [name, b, refused] of provenanceCases) {
    const got = provenanceRefusal(b, "/tree") !== undefined;
    if (got !== refused) failed++;
    process.stdout.write(`${got === refused ? "ok" : "FAIL"}: ${name}: ${got ? "refused" : "admitted"}\n`);
  }
  const defaults = defaultEndSelfTest(run);
  failed += defaults.failed;
  const total = cases.length + shapes.length + keyCases.length + rowCases.length + severalCases.length + tomlCases.length + ticketRowCases.length + provenanceCases.length + defaults.cases;
  process.stdout.write(`${total} cases, ${failed} failed\n`);
  return failed === 0 ? 0 : 1;
}

// PROVENANCE (FEED3, 2026-12-11): every verdict this file writes (BOUNDARY, OWED, RULED, each
// document's head) is the binding's reading of the texts, so a binding built from other sources
// than this tree's writes another corpus's files with no error: one built before 00abc50a51
// (ANYWHERE1, crates/k-rust-kore's boundary) regenerates an OWED without c5787. The binding states
// the source digest it was built from, the suffix of its build identity after `+src.`
// (buildIdentity), and computes the digest of a checkout by the same code (sourceDigestOf); the
// digest covers crates/k-rust-kore, the boundary's crate, with the other crates k-rust is built
// from and the registry table. Regenerating, --check and --canonical refuse (exit 2) a binding
// whose digest is not this tree's (realpath of the checkout's root, uncommitted changes
// included), or of which either digest cannot be had. The binding's own crate (crates/k-rust-napi)
// is not in the digest: an edit there alone is not seen.
type Provenance = { buildIdentity?: () => string; sourceDigestOf?: (checkoutRoot: string) => string | null };

// Why the binding `b` does not read this checkout's sources (rooted at `root`), or undefined.
function provenanceRefusal(b: Provenance, root: string): string | undefined {
  if (typeof b.buildIdentity !== "function" || typeof b.sourceDigestOf !== "function") {
    return "the binding exports no build identity (buildIdentity, sourceDigestOf): it is built from a tree before KOREROOT";
  }
  const identity = b.buildIdentity();
  const cut = identity.lastIndexOf("+src.");
  if (cut < 0) return `the binding's build identity ${identity} carries no source digest`;
  const built = identity.slice(cut + "+src.".length);
  const tree = b.sourceDigestOf(root);
  if (tree === null) return `the binding cannot compute the source digest of ${root} (no workspace layout, or an unreadable registry)`;
  if (tree !== built) return `the binding is built from sources of digest ${built}, and ${root}'s sources have digest ${tree}: build it from this tree`;
  return undefined;
}

const CHECKOUT_ROOT = path.resolve(corpusRoot, "..", "..", "..");

// The binding and kore.k's compiled grammar, checked to be KORE-NATIVE over KORE-NATIVE-SYNTAX.
function openKore(bindingPath: string, definition: string): { binding: Binding; kore: ReturnType<Binding["RunnableDefinition"]["open"]> } {
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
  const kore = binding.RunnableDefinition.open(path.resolve(definition));
  if (kore.mainModule !== "KORE-NATIVE" || kore.syntaxModule !== "KORE-NATIVE-SYNTAX") {
    usage(`${definition} is ${kore.mainModule} over ${kore.syntaxModule}, not KORE-NATIVE over KORE-NATIVE-SYNTAX`);
  }
  return { binding, kore };
}

function main(): number {
  const args = process.argv.slice(2);
  let bindingPath: string | undefined;
  let definition: string | undefined;
  let check = false;
  let canonical = false;
  let self = false;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--binding") bindingPath = args[++i];
    else if (args[i] === "--definition") definition = args[++i];
    else if (args[i] === "--check") check = true;
    else if (args[i] === "--canonical") canonical = true;
    else if (args[i] === "--self-test") self = true;
    else usage(`unknown argument ${args[i]}`);
  }
  if (check && canonical) usage("--check and --canonical are two runs");
  if (self) {
    if (check || canonical) usage("--self-test takes no other run");
    if ((bindingPath === undefined) !== (definition === undefined)) usage("--self-test takes --binding and --definition together, or neither");
    try {
      return selfTest(bindingPath === undefined || definition === undefined ? undefined : openKore(bindingPath, definition));
    } catch (e) {
      if (e instanceof Refusal) {
        process.stderr.write(`expect.ts: ${e.message}\n`);
        return 2;
      }
      throw e;
    }
  }
  if (bindingPath === undefined || definition === undefined) usage("--binding and --definition are required");
  const { binding, kore } = openKore(bindingPath, definition);
  const stale = provenanceRefusal(binding as unknown as Provenance, fs.realpathSync(CHECKOUT_ROOT));
  if (stale !== undefined) {
    process.stderr.write(`expect.ts: ${bindingPath}: ${stale}\n`);
    return 2;
  }
  prefetchToml(corpusTomlFiles());
  let progs: Program[];
  let mismatches = 0;
  const docs = new Map<string, string>();
  const waiting = new Map<string, string>();
  const refused = new Map<string, string>();
  const elsewhere = new Map<string, string>();
  const skipped = new Map<string, string>();
  try {
    progs = programs(binding, readingsTable(), waiting, refused, elsewhere, skipped);
    if (canonical) return canonicalCheck(binding, kore, progs) === 0 ? 0 : 1;
    const missing = missingCheckers(binding as unknown as Record<string, unknown>);
    if (missing.length > 0) throw new Refusal(`${bindingPath}: the binding has no ${missing.join(", ")} (BOUNDARY): build it from this tree`);
    const unrowed = ticketsWithoutRow(koreTicketValues(binding, definition), ticketRows());
    if (unrowed.length > 0) throw new Refusal(`native/TICKETS.toml: kore.k can answer ${unrowed.join(", ")}, which no row names (TICKET_ROWS)`);
    const verdicts = new Map<string, Boundary>();
    for (const p of progs) {
      const key = `${p.id}/${p.text}\u0000${p.module}`;
      let v = verdicts.get(key);
      if (v === undefined) {
        v = boundaryOf(binding, read(`${p.id}/${p.text}`), p.module, read(`${p.id}/start.kore`));
        verdicts.set(key, v);
      }
      p.boundary = v;
    }
    docs.set(BOUNDARY_FILE, boundaryFile(progs));
    docs.set(OWED_FILE, owedFile(progs));
    docs.set(RULED_FILE, ruledFile(progs));
    for (const p of progs) {
      const file = `${p.id}/${p.document}`;
      if (docs.has(file)) throw new Refusal(`${file}: written twice`);
      docs.set(file, documentOf(binding, kore, p));
    }
    mismatches = restatementCheck(binding, kore);
    const exactCount = exactStrictCheck(binding, kore, progs);
    process.stdout.write(`exact strict ends: ${exactCount.compared} beside a default end, ${exactCount.compared - exactCount.agreeing} differing by meaning and ${exactCount.agreeing} agreeing at a naming-only point's unnamed decision (${EXACT_STRICT_DEFAULT.split(",")[0]})\n`);
  } catch (e) {
    if (e instanceof Refusal) {
      process.stderr.write(`expect.ts: ${e.message}\n`);
      return 2;
    }
    throw e;
  }
  for (const [id, why] of waiting) process.stdout.write(`waiting: ${id} (${why})\n`);
  for (const [id, why] of refused) process.stdout.write(`refused: ${id} (${why})\n`);
  for (const [id, why] of elsewhere) process.stdout.write(`elsewhere: ${id} (${why})\n`);
  if (skipped.size > 0) process.stdout.write(`skipped: the llvm document of ${skipped.size} cases (${NO_LLVM_TEXT})\n`);
  const owing = progs.filter(owesValue);
  const legacyOwing = owing.filter((p) => p.id.startsWith(`${CASES_DIR}/`)).length;
  process.stdout.write(`owed: ${owing.length - legacyOwing} programs of FLOW.toml (${OWED_FILE}); ${legacyOwing} legacy cases meet the same test, listed nowhere (LEGACY-FLOW.toml judges no mutant)\n`);
  const ruledBy = (why: RuledWhy): number => progs.filter((p) => ruledWhy(p) === why).length;
  process.stdout.write(`ruled: ${progs.filter(ruledByRuling).length} programs of FLOW.toml (${RULED_FILE}), judged by their ruling: p3 ${ruledBy("p3")}, ticket-value ${ruledBy("ticket-value")}\n`);
  // P3_BESIDE: a nomodel end with no [[p3]] record is compared exactly; it needs a record first.
  const unrecorded = progs.filter((p) => p.end.nomodel !== undefined && p.p3Ids === undefined);
  for (const p of unrecorded) {
    const why = p.readings.length > 0 ? "under readings" : p.backend !== undefined ? "a case's" : p.argument !== undefined ? "a control's" : p.id.startsWith("malformed/") ? "a malformed program's" : "an entry's";
    process.stdout.write(`unrecorded nomodel: ${p.id}/${p.document} (${why} nomodel end ${JSON.stringify(p.end.nomodel)}, no [[p3]] record: compared exactly, P3_BESIDE)\n`);
  }
  const counts = `${waiting.size} waiting, ${refused.size} refused, ${elsewhere.size} elsewhere, ${unrecorded.length} unrecorded nomodel`;
  if (!check) {
    if (mismatches > 0) {
      process.stdout.write(`wrote nothing: ${mismatches} default_end mismatch (${DEFAULT_END_RESTATES})\n`);
      return 1;
    }
    for (const [file, text] of docs) fs.writeFileSync(path.join(corpusRoot, file), text);
    process.stdout.write(`wrote ${docs.size} documents, ${counts}\n`);
    return 0;
  }
  let differ = mismatches;
  for (const [file, text] of docs) {
    const full = path.join(corpusRoot, file);
    if (!fs.existsSync(full)) {
      process.stdout.write(`missing: ${file}\n`);
      differ++;
    } else if (fs.readFileSync(full, "utf8") !== text) {
      process.stdout.write(`differs: ${file}\n`);
      differ++;
    }
  }
  for (const dir of PROGRAM_DIRS) {
    for (const name of sortedDirs(dir)) {
      const id = `${dir}/${name}`;
      const names = fs.readdirSync(path.join(corpusRoot, id)).filter((f) => DOCUMENT_NAME.test(f)).sort();
      for (const f of names) {
        const file = `${id}/${f}`;
        if (docs.has(file)) continue;
        const why = waiting.get(id) ?? waiting.get(file) ?? elsewhere.get(id)
          ?? ([...refused.keys()].some((k) => k.startsWith(`${id} `)) ? `a block refused (${TICKET_INADMISSIBLE})` : "no end states it");
        process.stdout.write(`unwritten: ${file} (${why})\n`);
        differ++;
      }
    }
  }
  process.stdout.write(`${docs.size} documents, ${differ} differ, ${counts}\n`);
  return differ === 0 ? 0 : 1;
}

process.exit(main());
