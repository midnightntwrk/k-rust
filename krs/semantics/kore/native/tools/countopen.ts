// COUNTOPEN (STRICTSWEEP, DEEPREVIEW K021, K095, K104): the ids a control's strict end must name
// where a constructor term's count, or its being one element, decides the end.
//
//   node native/tools/countopen.ts --binding BINDING [--check] [--json] [--naming-parts] [--count-unwritten] [ID...]
//   node native/tools/countopen.ts --binding BINDING --self-test
//
// Run from krs/semantics/kore. BINDING is the napi binding's entry (dist/index.js), as for
// native/tools/expect.ts. Every KORE question is put to the binding: KoreDefinition.parse reads the
// control's text into structured sentences and parseKore reads its start and its finals into KORE JSON
// v1, whose tree the walk below follows by its tags. No KORE or K text is read, split, searched or
// compared here; TOML is read by Python's tomllib, plumbing as in expect.ts.
//
// The criterion (kk:t400-ctor-functional [ruling.kore] (1)-(4), kk:t397-functional-attribute-alone
// [ruling.kore] (1) and its readings, kk:t493-injective-attribute-alone reason (6), (9); SCHEMA.md 2.3
// "Where a point bears"):
//   - The counted symbols. A symbol t400's reader's test selects ([ruling.kore] (3): a symbol sentence,
//     not a hooked-symbol sentence, at a result sort other than SortK, with none of function{}(),
//     sortInjection{}(), anywhere{}(), macro{}(), macro-rec{}(), alias{}() and alias-rec{}()), and a
//     symbol at SortK carrying constructor{}() (kseq and dotk, which t400 [ruling.kore] (2) reaches by
//     the bridge). At such a symbol c, a term c(..) at arguments of one element each has at least one
//     element under every reading (t400 reason (2); kk:t396-ctor-attribute-alone (5)); at most one is
//     stated by t400's one-value, by t397's functional-axiom where c carries functional{}(), and by
//     t493's unique-output where c carries injective{}() (its scope, (9): no function{}(), or
//     anywhere{}(); the test leaves out both). No other reading of the three states it. So where the
//     end turns on c(..) being one element, the three part it together, and each of them that applies
//     at c is an id of the strict end's open set: ids(c) = {t400} + {t397 if functional{}()} +
//     {t493 if injective{}()}.
//   - A written one-value sentence fixes the count (a8, T400-END reversed, 2026-12-12; T400SWEEP). Where
//     the text writes c's one-value sentence, \exists Val. \equals(Val, c(X0, ..)) with Val an element
//     variable (F1 of k-rust-kore's stated-fact reader, read through the binding's statedFactAxioms:
//     fact form "one-value", no erratum, no silence), c(..) at arguments of one element each is one
//     element in every model, and c is no counted symbol. By D0 the theory is the text's sentences plus
//     what its attributes state: a reading adds hypotheses or changes a convention's form, and none
//     deletes a written sentence, so what Th_∅ fixes stays fixed under every reading of t397, t400 and
//     t493. An erratum is admitted only as a registered repair where the output contradicts itself
//     (rule 5), and a one-value sentence contradicts nothing; the reader returns no fact where a
//     registered erratum or silence matches the axiom, and the count of such a symbol stays open. This
//     replaces the criterion under which the count was open "whether or not the one-value axiom is
//     written", its at-most part read as an erratum under at-least-one (t400 [ruling.kore] (1), (4)
//     before T400SWEEP). A one-value sentence written at some instances only (form "one-value-at")
//     fixes no count here: the symbol stays counted.
//   - The count (rule 1). A final of the default-mode end that is not the start as written was
//     written by the step that reached it (KORE rewrites at the top, kk:t02-step-successors). A counted
//     term a step writes may denote two elements v1 and v2 under the other readings, and the step
//     reaches v1 alone in one model and both in another (a8's t400 parting test 3(a), 2026-11-30;
//     T400-END b21213e468), so no list gives the finals in every model: a difference of models. A
//     step writes a counted term where a rewrite axiom's right side applies its symbol at the top or
//     below counted terms, collection hooks (COLLECTION_HOOKS) and sort injections. Two places are not
//     a step's: below an unhooked function{}() symbol, whose equations' values that attribute's
//     convention bounds to one element (kk:t244-eq-many-valued-no-functional); and a variable, a term
//     copied from the state before (the start's own states split with it).
//   - Rule 1b, at a strict open end: under another reading of its open points a rule the default run
//     does not apply may apply. A counted term that a rewrite axiom writes whose left side's head the
//     run can reach (the start's head, and the heads of the right sides of rules it can reach) is then
//     at the end, and asks the same ids. The rule reads the stated strict end's form and asks nothing at
//     an exact end. That is right only where the argument shows the rule applies under no assignment of
//     any open point (STRICTSWEEP2, 2026-12-11, at c2130 and c2133: the left side is apart from the start
//     under every reading, the constructors being one way under each reading of t396 by its reason (4)).
//     There no point bears, the count included, and the strict end is the start held as written.
//     Rule 1b asks the count's ids only where some assignment of the open points puts a counted term
//     a step writes in a final (a8's joint-bearing ruling; DEEPREVIEW K151, 2026-12-11): an end that
//     is {} under every reading has no counted term for the count to part. The rule therefore releases
//     a control whose text has one rewrite with a fixed result, whose [default_end] states finals [], and whose
//     strict open set names kk:t03-applied-rule-blocks and no other point besides the count's.
//     t03 must actually bear. An empty final set alone also follows from a loop with an inhabited
//     right side (c9132, c9133), where removing the count bounds can make another successor final.
//     A single axiom may first write a term and then block at that term (c9310).
//     Require a closed right side with no schema parameters, so every application in a model
//     has the same result. In the blocking case it is empty already at the start. t03's
//     readings decide only whether that rule blocks, giving {} or {go}, the start as written; under
//     neither does it write. --check fails a released control whose strict open set names a count
//     id (surplus=). A functional sortInjection in the result is outside the counted class.
//     Off the subsort relation t397 may supply its very existence (t413, c9102), so an open
//     t397 there does not imply an unnecessary constructor count.
//   - COUNT_RELEASE, argued per control (a8's ruling on K233B, 2026-12-12, at c4940 and c4944). Rule 1b
//     reads which heads the run can reach, not whether a reachable rule can apply. Where the control's
//     argument shows that a rewrite axiom r applies under no assignment of the open points that leaves
//     a model (written sentences and settled entries keep the states the run reaches apart from r's
//     left side under every reading, and under the readings that would not keep them apart the text
//     has no model), r's right side is in no final of any model, and a counted term only r writes
//     parts nothing (K151's joint-bearing ruling): its ids never go in the open set. The control's
//     end.toml records that as a [[count_release]] record: `rule`, r as written (a KORE pattern the
//     binding parses, matched to exactly one rewrite axiom of the text by structure, its \forall
//     binders aside), and `reason`, a short pointer to the argument's paragraph that shows it. Rule 1b
//     then neither reaches through r nor reads r's right side; the ids it no longer asks are the
//     release's (released=). A release fails --check where it matches no rewrite axiom or several, has
//     other keys or an empty reason, stands at a strict end that is not open (rule 1b reads only
//     those), frees no id (an idle release states nothing and is removed), where a default final that
//     is not the start holds a counted symbol r writes (r then applied in the default model), and where
//     the strict open set names an id only r would ask (surplus=, as K151's). The summary line counts
//     the releases and names their controls, so they stay rare and visible.
//   - Bounded (no id): a constant some symbol's unit{}() names. The unit laws give it one element under
//     every reading (a8, T400REGEN, 2026-11-30, at c98: with U = {e1, e2} the two laws put c(e1, e2)
//     within {e2} and within {e1}, so it is empty, which t400 (2)'s at-least-one forbids).
//   - The held start (rule 2; K104, K095; a8's ruling (B) of 2026-12-02 at c291, a993ed801d). Where the
//     text has no rewrite axiom, the run applies no rule: the finals are exactly the states the start
//     denotes, and the start as written is one list right under every assignment. An application
//     denotes the union of its values at the elements its arguments denote, so a value the end states
//     holds pointwise wherever each counted term occurs once (STRICTSWEEP2, 2026-12-11). Where the stated
//     end is not the start as written, and within one argument of the start's head (the whole start
//     where the head is a function) one counted term occurs twice, below a function whose value turns on
//     which elements its arguments denote (a Set, Map, RangeMap or KEQUAL hook, LIST.in, or an unhooked
//     function{}() symbol), the values hold only where the two occurrences are one element. Whether that
//     parts the end is NAMING_PARTS's question (below), ruled (a), false: the strict end is the start
//     with those arguments held as written, exact, beside a [default_end] of the values
//     (EXACT_STRICT_DEFAULT, lane STRICTFORM; ruling (B) at c291, whose ticket
//     E5-SCHEMA-EXACT-STRICT-DEFAULT the form settled). --check fails a held control whose strict block
//     states the values with no [default_end] beside it.
//   - Exemptions (EXEMPT below): none at the sweep; c403 since K177 (a set variable in the right side
//     makes the step reach every element of the written term, so the count parts no end); c402 since
//     RECFIX2 (t411's readings give undetermined or no model, each under both readings of t400).
// What the criterion does not reach: a start-written counted term whose being one element a rule's
// left side or condition asks of two occurrences after a step. It is no syntactic fact of the text,
// and stays the argument's.
//
// Every control under native/controls is read, owed or not (RECFIX2, 2026-12-12): an unowed control's
// end is a record all the same, and a wrong one counts (BLIND-2's ruling that the T400 criterion
// applies to unowed controls); before, --check read OWED.toml's controls only, and the unowed ones the
// criterion names went unchecked (RECFIX (2), a1f94abc21).
// Output: one line per control the criterion names, `<id> <kind> strict=<form> missing=<ids>
// terms=<symbols>`; kind `count` (rules 1, 1b) or `held` (rule 2); a control with a [[count_release]]
// record is listed with `released=<ids>` (or `release-fault=`) whatever its kind, and the summary line
// counts and names those controls. --check fails a release-fault. --check exits 1 where a `count`
// control's strict end lacks an id, and where a `held` one's strict end is bare finals with no
// [default_end] (with --naming-parts, where a `held` one's lacks an id); 0 otherwise; 2 on a
// usage error or a file the binding does not read. --self-test runs SELF_CASES under both settings of
// the switch.

import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const nativeDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const CONTROLS = path.join(nativeDir, "controls");

export const T397 = "kk:t397-functional-attribute-alone";
export const T400 = "kk:t400-ctor-functional";
export const T493 = "kk:t493-injective-attribute-alone";
export const T03 = "kk:t03-applied-rule-blocks";

// Controls the criterion names whose argument rules the count out, each with the reason. Keyed by
// the control's directory name.
export const EXEMPT: Record<string, string> = {
  "c402-setvar-rhs-both-sides":
    "RECFIX2 (2026-12-12; flagged for a8): kk:t411-rewrite-free-set-variable's two readings give an end the count does not move. Under model-condition the argument's two models keep every a-term and b-term one element, so they satisfy t400's one-value as well as at-least-one, and the end is undetermined under both; under outside-step r still holds and asks a(z)'s element, at least one under either reading, for a successor that no rule gives, so no model under both (end.toml's argument, \"The strict end.\"). so at each reading of t411 every reading of t400 gives the same end, and the count parts nothing",
  "c403-setvar-rhs-only":
    "K177: r = a => \\and(b, @X) under t411's model-condition asks, at each valuation {e} with e an element of b, every element of a for a successor in {e}, so every element of a steps to every element of b and the finals are all of b's elements in every model, whatever a's and b's counts (end.toml's argument)",
};

type P = any;

const children = (p: P): P[] => {
  switch (p?.tag) {
    case "App": return p.args;
    case "And": case "Or": return p.patterns;
    case "Not": case "Exists": case "Forall": case "Mu": case "Nu": case "Ceil": case "Floor": return [p.arg];
    case "Next": return [p.dest];
    case "Implies": case "Iff": case "Equals": case "In": return [p.first, p.second];
    case "Rewrites": return [p.source, p.dest];
    case "LeftAssoc": case "RightAssoc": return p.argss;
    default: return [];
  }
};

// Structural equality of two KORE JSON values, whatever their keys' order.
const canon = (x: P): string =>
  Array.isArray(x)
    ? "[" + x.map(canon).join(",") + "]"
    : x && typeof x === "object"
      ? "{" + Object.keys(x).sort().map((k) => JSON.stringify(k) + ":" + canon(x[k])).join(",") + "}"
      : JSON.stringify(x);

// The symbols a pattern applies (an App's name, an assoc notation's symbol).
function applied(p: P, out: Set<string> = new Set()): Set<string> {
  if (p?.tag === "App") out.add(p.name);
  if (p?.tag === "LeftAssoc" || p?.tag === "RightAssoc") out.add(p.symbol);
  for (const c of children(p)) applied(c, out);
  return out;
}

function stripForall(p: P): P {
  while (p?.tag === "Forall") p = p.arg;
  return p;
}

// The head of a rewrite axiom's left side, read through \and with a term first (K's \and(L, R)).
function rewriteLeftHead(axiom: P): string | null {
  const p = stripForall(axiom);
  if (p?.tag !== "Rewrites") return null;
  let l = p.source;
  while (l?.tag === "And") l = l.patterns.find((q: P) => q?.tag === "App") ?? l.patterns[0];
  return l?.tag === "App" ? l.name : null;
}

const attrNames = (s: P): string[] => s.attributes.map((a: P) => a.name);
const EXCLUDED = ["function", "sortInjection", "anywhere", "macro", "macro-rec", "alias", "alias'Kywd'", "alias-rec"];

export interface Counted { name: string; ids: string[] }

// The symbols whose one-value sentence the text writes (F1 of k-rust-kore's stated-fact reader, through
// the binding): their count is fixed in every model, whatever any reading of t397, t400 and t493.
export function oneValueWritten(binding: P, text: string): Set<string> {
  const out = new Set<string>();
  for (const a of binding.statedFactAxioms(text)) if (a.fact?.form === "one-value") for (const s of a.fact.symbols) out.add(s);
  return out;
}

// The counted symbols of a definition, each with the ids that state its at-most-one value. A symbol in
// `fixed` (its one-value sentence written) is not counted.
export function countedSymbols(d: P, fixed: Set<string> = new Set()): Map<string, string[]> {
  const out = new Map<string, string[]>();
  // A unit a symbol's unit{}() names is bounded by the unit laws (a8, T400REGEN, 2026-11-30, at c98):
  // with U = {e1, e2}, the left law at X = e2 puts c(e1, e2) within {e2} and the right law at X = e1
  // within {e1}, so c(e1, e2) is empty, which the at-least-one value every reading of t400 states
  // forbids. So the theory gives U one element, and no reading parts its count.
  const units = new Set<string>();
  for (const s of d.sentences({ kind: "Symbol" })) {
    for (const a of s.sentence.attributes) if (a.name === "unit") for (const u of a.args ?? []) if (u?.tag === "App") units.add(u.name);
  }
  for (const s of d.sentences({ kind: "Symbol" })) {
    const sym = s.sentence;
    const attrs = attrNames(sym);
    const atK = sym.resultSort?.tag === "SortApp" && sym.resultSort.name === "SortK";
    const selected = !sym.hooked && !atK && !EXCLUDED.some((a) => attrs.includes(a));
    const bridged = atK && attrs.includes("constructor") && !attrs.includes("function");
    if ((!selected && !bridged) || units.has(sym.name) || fixed.has(sym.name)) continue;
    const ids = [T400];
    if (attrs.includes("functional")) ids.push(T397);
    if (attrs.includes("injective")) ids.push(T493);
    out.set(sym.name, ids.sort());
  }
  return out;
}

export interface Verdict {
  id: string;
  namingParts: boolean;     // the switch NAMING_PARTS the verdict was taken under
  writtenFixes: boolean;    // the switch WRITTEN_FIXES the verdict was taken under
  kind: "count" | "held" | "none";
  required: string[];       // the ids rule 1 asks of the strict end
  named: string[];          // the strict end's open set (empty for a finals strict end)
  strictForm: string;       // the strict block's key
  missing: string[];
  terms: string[];          // the counted symbols that ask
  reachedOnly: string[];    // those rule 1b alone names
  surplus: string[];        // rule 1b released (K151): the count's ids the strict open set names all the same
  readers: string[];        // rule 2: the functions whose application holds a counted term
  exactBeside: boolean;     // rule 2: a [default_end] stands beside the strict block
  released: string[];       // COUNT_RELEASE: the ids rule 1b asks only through a released rule
  releaseFault?: string;    // COUNT_RELEASE: why a [[count_release]] record does not stand
  exempt?: string;
  skipped?: string;         // a start the binding refuses as invalid KORE, beside a refused strict end: no count to check
}

// COUNT_RELEASE: the rewrite axioms a control's [[count_release]] records name (indices into the
// text's axioms), or the fault that stops them standing.
function releasedAxioms(binding: P, axioms: P[], records: unknown): { idx: Set<number>; fault?: string } {
  const idx = new Set<number>();
  if (records === undefined) return { idx };
  if (!Array.isArray(records) || records.length === 0) return { idx, fault: "count_release is written as [[count_release]] records" };
  for (const [i, r] of records.entries()) {
    if (r === null || typeof r !== "object" || Array.isArray(r)) return { idx, fault: `count_release[${i}] is no table` };
    const keys = Object.keys(r).sort();
    if (keys.join(",") !== "reason,rule") return { idx, fault: `count_release[${i}] has keys ${keys.join(",")}; its keys are rule and reason` };
    if (typeof r.reason !== "string" || r.reason.trim() === "") return { idx, fault: `count_release[${i}].reason is empty` };
    if (typeof r.rule !== "string") return { idx, fault: `count_release[${i}].rule is no string` };
    let want: string;
    try {
      want = canon(stripForall(binding.parseKore(r.rule).kore.term));
    } catch (e) {
      return { idx, fault: `count_release[${i}].rule does not parse: ${e}` };
    }
    const hits = axioms.flatMap((ax: P, j: number) => (rewriteRight(ax) !== null && canon(stripForall(ax)) === want ? [j] : []));
    if (hits.length !== 1) return { idx, fault: `count_release[${i}].rule matches ${hits.length} rewrite axioms of the text, not one` };
    if (idx.has(hits[0])) return { idx, fault: `count_release[${i}] names a rule another record names` };
    idx.add(hits[0]);
  }
  return { idx };
}

// The counted terms a rewrite axiom's right side writes (rule 1): from the root, through counted
// applications, collection hooks (COLLECTION_HOOKS) and sort injections, and through \and and \or; an application of an unhooked
// symbol that carries function{}() stops the walk (its value is at most one element under every
// reading, kk:t244-eq-many-valued-no-functional's convention, so what its equations write is
// bounded), as does a variable (a term copied from the state before the step).
function directCounted(p: P, counted: Map<string, string[]>, passes: Set<string>, out: Set<string>): void {
  if (p?.tag === "App") {
    if (counted.has(p.name)) out.add(p.name);
    else if (!passes.has(p.name)) return;
    for (const c of p.args) directCounted(c, counted, passes, out);
  } else if (p?.tag === "LeftAssoc" || p?.tag === "RightAssoc") {
    if (counted.has(p.symbol)) out.add(p.symbol);
    else if (!passes.has(p.symbol)) return;
    for (const c of p.argss) directCounted(c, counted, passes, out);
  } else if (p?.tag === "And" || p?.tag === "Or") {
    for (const c of p.patterns) directCounted(c, counted, passes, out);
  }
}

// The functions whose value turns on which elements their arguments denote (rule 2): a hook of the
// Set, Map and RangeMap libraries (membership, keys, overlap), of KEQUAL, and LIST.in; and an unhooked
// symbol carrying function{}(), whose equations match its arguments. A List hook other than LIST.in,
// and a hook of a domain library, keeps its arguments' elements apart by position or reads domain
// values only, so a counted term below it gives the same denotation either way.
export const COMPARING_HOOKS = ["SET.", "MAP.", "RANGEMAP.", "KEQUAL."];
export const COMPARING_HOOKS_EXACT = ["LIST.in"];
// The hooks of the collection libraries: a collection built at a counted term holds that term's
// elements, so the count passes through it into the final. A hook of a domain library gives a domain
// value, which is no counted term.
export const COLLECTION_HOOKS = ["SET.", "MAP.", "LIST.", "RANGEMAP."];
function hookOf(sym: P): string | null {
  const hook = sym.attributes.find((a: P) => a.name === "hook")?.args?.[0];
  return hook?.tag === "String" ? hook.value : null;
}
function comparingFunctions(d: P): Set<string> {
  const out = new Set<string>();
  for (const s of d.sentences({ kind: "Symbol" })) {
    const attrs = attrNames(s.sentence);
    const hookName = hookOf(s.sentence);
    if (hookName !== null) {
      if (COMPARING_HOOKS.some((h) => hookName.startsWith(h)) || COMPARING_HOOKS_EXACT.includes(hookName)) out.add(s.sentence.name);
    } else if (!s.sentence.hooked && attrs.includes("function")) out.add(s.sentence.name);
  }
  return out;
}

// The counted terms of a pattern, by their structure, each with how often it occurs and the functions
// its occurrences stand below.
type Occ = { name: string; n: number; readers: Set<string> };
function countedOccurrences(p: P, counted: Map<string, string[]>, functions: Set<string>, above: string[], out: Map<string, Occ> = new Map()): Map<string, Occ> {
  const head = p?.tag === "App" ? p.name : p?.tag === "LeftAssoc" || p?.tag === "RightAssoc" ? p.symbol : null;
  if (head !== null && counted.has(head)) {
    const k = canon(p);
    const o = out.get(k) ?? { name: head, n: 0, readers: new Set<string>() };
    o.n++;
    for (const f of above) o.readers.add(f);
    out.set(k, o);
  }
  const next = head !== null && functions.has(head) ? [...above, head] : above;
  for (const c of children(p)) countedOccurrences(c, counted, functions, next, out);
  return out;
}

// Rule 2's counted symbols: within one argument of the start's head (the whole start where the head is
// a function), a counted term that occurs twice, below a comparing function.
function countedRepeatedUnderFunction(start: P, counted: Map<string, string[]>, functions: Set<string>, readers: Set<string>): Set<string> {
  const out = new Set<string>();
  const parts = start?.tag === "App" && !functions.has(start.name) ? start.args : [start];
  for (const part of parts) {
    for (const o of countedOccurrences(part, counted, functions, []).values()) {
      if (o.n < 2 || o.readers.size === 0) continue;
      out.add(o.name);
      for (const f of o.readers) readers.add(f);
    }
  }
  return out;
}

function rewriteRight(axiom: P): P | null {
  const p = stripForall(axiom);
  return p?.tag === "Rewrites" ? p.dest : null;
}

// NAMING_PARTS (DEEPREVIEW Q23, RULINGS-NEEDED.md; SCHEMA 2.3 "Where a point bears"): whether a reading
// under which a list names values parts the end from one under which only an unnamed list holds, where
// the unnamed list holds in every model of the naming reading. Rule 2 is the one test that turns on it:
// the held start pattern is such an unnamed list, and the values under the defaults name what it leaves
// unnamed. false is a8's ruling (a) of Q23 (2026-12-11; with ruling (B) of 2026-12-02 at c291): a strict
// end is the most decided list Th_∅ fixes, so naming alone parts nothing, a held control's strict end
// holds the start as written where the count parts the values, and it owes no id. That end is an
// exact strict finals list beside a more decided default end (EXACT_STRICT_DEFAULT, lane STRICTFORM),
// and --check fails a held control that states the values as its strict end. true (the reading (a) set aside, kept for comparison): the values
// part it at the three ids, and a held control's strict end must be open on them. Rule 1 does not turn
// on it: a counted term a step writes makes the finals differ from model to model, a difference of
// models, not of naming (Q10 stands: the end opens). --naming-parts sets it to true for one run.
export let NAMING_PARTS = false;

// WRITTEN_FIXES (a8, T400-END reversed, 2026-12-12): whether a written one-value sentence fixes its
// symbol's count (the criterion above). true is the ruling. --count-unwritten sets it to false for one
// run, the criterion before T400SWEEP (the count open whether or not the sentence is written), kept to
// measure what the ruling moves; --check under it reports the strict ends as they stood.
export let WRITTEN_FIXES = true;

// The verdict of one control, from its text, start, end.toml (as JSON) and the binding.
export function verdictOf(binding: P, id: string, text: string, start: string, end: P, namingParts: boolean = NAMING_PARTS, writtenFixes: boolean = WRITTEN_FIXES): Verdict {
  const d = binding.KoreDefinition.parse(text);
  const fixed = writtenFixes ? oneValueWritten(binding, text) : new Set<string>();
  const counted = countedSymbols(d, fixed);
  const passes = new Set<string>();
  const functionalInjections = new Set<string>();
  for (const s of d.sentences({ kind: "Symbol" })) {
    const attrs = attrNames(s.sentence);
    const hook = hookOf(s.sentence);
    if (attrs.includes("sortInjection") && attrs.includes("functional") && !fixed.has(s.sentence.name))
      functionalInjections.add(s.sentence.name);
    if (attrs.includes("sortInjection") || (hook !== null && COLLECTION_HOOKS.some((h) => hook.startsWith(h)))) passes.add(s.sentence.name);
  }
  // A symbol whose count its written one-value sentence fixes is one element at arguments of one
  // element each, and the union of those at arguments of several: a counted term below it still parts
  // the term's elements, so the walk passes through it as through a counted symbol.
  for (const name of countedSymbols(d).keys()) if (!counted.has(name)) passes.add(name);
  const functions = comparingFunctions(d);
  const sentences = d.sentences({ kind: "Axiom" });
  const axioms = sentences.map((s: P) => s.sentence.pattern);
  const written = new Set<string>();
  for (const ax of axioms) {
    const r = rewriteRight(ax);
    if (r !== null) directCounted(r, counted, passes, written);
  }
  const blocks: P[] = Array.isArray(end.end) ? end.end : [];
  const strict = blocks.find((b: P) => !b.readings || b.readings.length === 0) ?? {};
  const strictForm = ["finals", "open", "nomodel", "refused", "unsupported", "unwritable", "undetermined"].find((k) => k in strict) ?? "none";
  // A start the binding refuses as no valid KORE pattern (MINTCENSUS3: c6942's and c6951's raw é,
  // kk:t492-raw-non-ascii-literal) has no term whose count could decide an end; its strict end is a
  // refusal, which names no count entry. Any other strict end beside such a start is an error.
  let startP: P;
  try {
    startP = binding.parseKore(start).kore.term;
  } catch (e) {
    if (strictForm !== "refused") throw e;
    return { id, namingParts, writtenFixes, kind: "none", required: [], named: [], strictForm, missing: [], terms: [], reachedOnly: [], surplus: [], readers: [], exactBeside: false, released: [], skipped: `${e}` };
  }
  const startKey = canon(startP);
  const stepped = axioms.some((ax: P) => rewriteRight(ax) !== null);
  const named: string[] = strictForm === "open" ? (Array.isArray(strict.open) ? strict.open : [strict.open]) : [];
  const finals: P[] = (end.default_end?.finals ?? strict.finals ?? []).map((f: string) => binding.parseKore(f).kore.term);
  const exactBeside = strictForm === "finals" && end.default_end !== undefined;
  const heldAsWritten = finals.length === 1 && canon(finals[0]) === startKey;

  const required = new Set<string>();
  const terms = new Set<string>();
  const reachedOnly = new Set<string>();
  let readersOf: string[] = [];
  const injectionMayNeedValue = functionalInjections.size > 0 && axioms.some((ax: P) => {
    const rhs = rewriteRight(ax);
    return rhs !== null && [...applied(rhs)].some((name) => functionalInjections.has(name));
  });
  const countIds = injectionMayNeedValue ? [T400, T493] : [T397, T400, T493];
  const rewrites = sentences.filter((s: P) => rewriteRight(s.sentence.pattern) !== null);
  const release = releasedAxioms(binding, axioms, end.count_release);
  const releasedIds = new Set<string>();
  let releaseFault = release.fault;
  const released = strictForm === "open" && rewrites.length === 1 &&
    Array.isArray(end.default_end?.finals) && end.default_end.finals.length === 0 &&
    named.includes(T03) && named.every((i) => countIds.includes(i) || i === T03) &&
    rewrites[0].sentence.parameters.length === 0 &&
    binding.freeVariables({ format: "KORE", version: 1, term: rewriteRight(rewrites[0].sentence.pattern) }).length === 0;
  if (stepped) {
    // Rule 1: a counted term a step writes, in a final that is not the start as written.
    for (const f of finals) {
      if (canon(f) === startKey) continue;
      for (const name of applied(f)) {
        if (!written.has(name)) continue;
        terms.add(name);
        for (const i of counted.get(name)!) required.add(i);
      }
    }
    // Rule 1b: at a strict open end, another assignment of its open points may let a rule apply that
    // the default run does not: a counted term that a rule whose left side's head the run can reach
    // writes may then be at the end. The heads the run can reach are the start's and those of the
    // right sides of the rules it can reach.
    // A rule COUNT_RELEASE releases (skip) neither extends the reach nor writes.
    const rule1b = (skip: Set<number>): { terms: Set<string>; ids: Set<string> } => {
      const out = { terms: new Set<string>(), ids: new Set<string>() };
      const reach = new Set<string>();
      const head = (p: P): string | null => {
        while (p?.tag === "And") p = p.patterns.find((q: P) => q?.tag === "App") ?? p.patterns[0];
        return p?.tag === "App" ? p.name : null;
      };
      const sh = head(startP);
      if (sh !== null) reach.add(sh);
      let grew = true;
      while (grew) {
        grew = false;
        for (const [j, ax] of axioms.entries()) {
          if (skip.has(j)) continue;
          const l = rewriteLeftHead(ax), r = rewriteRight(ax);
          if (l === null || r === null || !reach.has(l)) continue;
          const rh = head(r);
          if (rh !== null && !reach.has(rh)) { reach.add(rh); grew = true; }
        }
      }
      for (const [j, ax] of axioms.entries()) {
        if (skip.has(j)) continue;
        const l = rewriteLeftHead(ax), r = rewriteRight(ax);
        if (l === null || r === null || !reach.has(l)) continue;
        directCounted(r, counted, passes, out.terms);
      }
      for (const name of out.terms) for (const i of counted.get(name)!) out.ids.add(i);
      return out;
    };
    if (strictForm === "open" && !released) {
      const unreleased = release.idx.size > 0 ? rule1b(new Set()).ids : new Set<string>();
      const got = rule1b(release.idx);
      for (const name of got.terms) {
        if (!terms.has(name)) reachedOnly.add(name);
        terms.add(name);
      }
      for (const i of got.ids) required.add(i);
      for (const i of unreleased) if (!required.has(i)) releasedIds.add(i);
    }
  } else if (!heldAsWritten) {
    // Rule 2: no step; the stated end is not the start as written, and the start holds a counted term
    // as an argument, at any depth, of a function's application (an unhooked symbol carrying
    // function{}(), or a hooked symbol), whose value then turns on that term's elements.
    const readers = new Set<string>();
    for (const name of countedRepeatedUnderFunction(startP, counted, functions, readers)) {
      terms.add(name);
      for (const i of counted.get(name)!) required.add(i);
    }
    readersOf = [...readers].sort();
  }
  const req = [...required].sort();
  const kind: Verdict["kind"] = req.length === 0 ? "none" : stepped ? "count" : "held";
  const missing = kind === "count" || (kind === "held" && namingParts) ? req.filter((i) => !named.includes(i)) : [];
  const v: Verdict = { id, namingParts, writtenFixes, kind, required: req, named, strictForm, missing, terms: [...terms].sort(), reachedOnly: [...reachedOnly].sort(), surplus: released ? named.filter((i) => countIds.includes(i)) : [], readers: readersOf, exactBeside, released: [] };
  if (release.idx.size > 0 && releaseFault === undefined) {
    const rWrites = new Set<string>();
    for (const j of release.idx) directCounted(rewriteRight(axioms[j]), counted, passes, rWrites);
    const appliedInDefault = finals.filter((f) => canon(f) !== startKey).flatMap((f) => [...applied(f)].filter((n) => rWrites.has(n)));
    if (strictForm !== "open") releaseFault = `a release at a strict ${strictForm} end, which rule 1b does not read`;
    else if (released) releaseFault = "a release beside K151's, which already reads no rule 1b";
    else if (appliedInDefault.length > 0) releaseFault = `a default final holds ${[...new Set(appliedInDefault)].join(",")}, which the released rule writes`;
    else if (releasedIds.size === 0) releaseFault = "the release frees no id";
  }
  v.released = [...releasedIds].sort();
  if (releaseFault !== undefined) v.releaseFault = releaseFault;
  else v.surplus.push(...named.filter((i) => releasedIds.has(i)));
  if (EXEMPT[id] !== undefined) v.exempt = EXEMPT[id];
  return v;
}

// A verdict that fails the check.
export function fails(v: Verdict): boolean {
  if (v.releaseFault !== undefined) return true;
  if (v.exempt !== undefined) return false;
  if (v.surplus.length > 0) return true;
  if (v.kind === "count") return v.missing.length > 0;
  if (v.kind === "held") return v.namingParts ? v.missing.length > 0 : v.strictForm === "finals" && !v.exactBeside;
  return false;
}


// ---------------------------------------------------------------- --self-test
// Fixed texts, one per rule and exemption, each with the verdict the criterion gives. The texts are
// fixture data handed to the binding as written; nothing here reads them.
const CTOR = "[constructor{}(), functional{}(), injective{}()]";
const module = (body: string[]) => ["[]", "module M", "  sort SortS{} []", ...body.map((l) => "  " + l), "endmodule []", ""].join("\n");
const endOf = (strict: P, finals?: string[], argument = "") =>
  finals === undefined ? { argument, end: [strict] } : { argument, end: [strict], default_end: { finals, defaults: {} } };
const ALL3 = [T397, T400, T493];
// COUNT_RELEASE: the end with [[count_release]] records naming the given rules.
const releasing = (end: P, ...rules: string[]) => ({ ...end, count_release: rules.map((rule) => ({ rule, reason: "self-test" })) });
const ST_BAD = "\\rewrites{SortS{}}(Lblst{}(Lbla{}()), Lblbad{}())";
const ST_TEXT = module([`symbol Lblst{}(SortS{}) : SortS{} ${CTOR}`, `symbol Lbla{}() : SortS{} ${CTOR}`, `symbol Lblbad{}() : SortS{} ${CTOR}`, "axiom{} \\rewrites{SortS{}}(Lblst{}(Lbla{}()), Lblbad{}()) []"]);
const ST_TWO = module([`symbol Lblst{}(SortS{}) : SortS{} ${CTOR}`, `symbol Lbla{}() : SortS{} ${CTOR}`, `symbol Lblbad{}() : SortS{} ${CTOR}`, "symbol Lblok{}() : SortS{} []",
  "axiom{} \\rewrites{SortS{}}(Lblst{}(Lbla{}()), Lblbad{}()) []", "axiom{} \\rewrites{SortS{}}(Lblst{}(Lbla{}()), Lblok{}()) []"]);

interface SelfCase { name: string; text: string; start: string; end: P; kind: Verdict["kind"]; required: string[]; fails: boolean; fails_naming?: boolean; unwritten?: { kind: Verdict["kind"]; required: string[]; fails: boolean } }
// A written one-value sentence of c (F1), fixture text handed to the binding as written.
const oneValue = (c: string) => `axiom{R} \\exists{R}(Val:SortS{}, \\equals{SortS{}, R}(Val:SortS{}, ${c})) []`;
export const SELF_CASES: SelfCase[] = [
  {
    name: "rule 1: go => c(b), bare finals strict end",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lblb{}() : SortS{} ${CTOR}`, `symbol Lblc{}(SortS{}) : SortS{} ${CTOR}`, "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblb{}())) []"]),
    start: "Lblgo{}()", end: endOf({ finals: ["Lblc{}(Lblb{}())"] }), kind: "count", required: ALL3, fails: true,
  },
  {
    name: "rule 1: the same, open on the three",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lblb{}() : SortS{} ${CTOR}`, `symbol Lblc{}(SortS{}) : SortS{} ${CTOR}`, "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblb{}())) []"]),
    start: "Lblgo{}()", end: endOf({ open: ALL3 }, ["Lblc{}(Lblb{}())"]), kind: "count", required: ALL3, fails: false,
  },
  {
    name: "written one-value: go => c(b), c's and b's one-value sentences written, finals strict end",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lblb{}() : SortS{} ${CTOR}`, `symbol Lblc{}(SortS{}) : SortS{} ${CTOR}`, "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblb{}())) []", oneValue("Lblb{}()"), oneValue("Lblc{}(K0:SortS{})")]),
    start: "Lblgo{}()", end: endOf({ finals: ["Lblc{}(Lblb{}())"] }), kind: "none", required: [], fails: false,
    unwritten: { kind: "count", required: ALL3, fails: true },
  },
  {
    name: "written one-value: c's alone written, b still counted",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lblb{}() : SortS{} ${CTOR}`, `symbol Lblc{}(SortS{}) : SortS{} ${CTOR}`, "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblb{}())) []", oneValue("Lblc{}(K0:SortS{})")]),
    start: "Lblgo{}()", end: endOf({ finals: ["Lblc{}(Lblb{}())"] }), kind: "count", required: ALL3, fails: true,
  },
  {
    name: "written one-value: an attribute-free constant with its sentence written (c1's shape)",
    text: module(["symbol Lbla{}() : SortS{} []", "symbol Lblb{}() : SortS{} []", "axiom{} \\rewrites{SortS{}}(Lbla{}(), Lblb{}()) []", oneValue("Lbla{}()"), oneValue("Lblb{}()")]),
    start: "Lbla{}()", end: endOf({ finals: ["Lblb{}()"] }), kind: "none", required: [], fails: false,
    unwritten: { kind: "count", required: [T400], fails: true },
  },
  {
    name: "written one-value at one argument only fixes no count",
    text: module(["symbol Lbla{}() : SortS{} []", "symbol Lblb{}() : SortS{} []", "symbol Lblc{}(SortS{}) : SortS{} []", "axiom{} \\rewrites{SortS{}}(Lbla{}(), Lblc{}(Lblb{}())) []", oneValue("Lblb{}()"), oneValue("Lblc{}(Lblb{}())")]),
    start: "Lbla{}()", end: endOf({ finals: ["Lblc{}(Lblb{}())"] }), kind: "count", required: [T400], fails: true,
  },
  {
    name: "rule 1: a hand-written constant with no attribute asks t400 alone",
    text: module(["symbol Lblgo{}() : SortS{} []", "symbol Lbld{}() : SortS{} []", "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lbld{}()) []"]),
    start: "Lblgo{}()", end: endOf({ open: "kk:t999-other" }, ["Lbld{}()"]), kind: "count", required: [T400], fails: true,
  },
  {
    name: "rule 1: a function{}() equation's value is bounded",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lbla{}() : SortS{} ${CTOR}`, `symbol Lblb{}() : SortS{} ${CTOR}`, "symbol Lblf{}(SortS{}) : SortS{} [function{}()]",
      "axiom{R} \\implies{R}(\\in{SortS{}, R}(X0:SortS{}, Lbla{}()), \\equals{SortS{}, R}(Lblf{}(X0:SortS{}), Lblb{}())) []", "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lblf{}(Lbla{}())) []"]),
    start: "Lblgo{}()", end: endOf({ finals: ["Lblb{}()"] }), kind: "none", required: [], fails: false,
  },
  {
    name: "rule 1: a unit{}() constant is bounded by the unit laws",
    text: module(["symbol Lblx{}() : SortS{} []", "symbol Lble{}() : SortS{} []", "symbol Lblplus{}(SortS{}, SortS{}) : SortS{} [unit{}(Lble{}())]", "axiom{} \\rewrites{SortS{}}(Lblx{}(), Lble{}()) []"]),
    start: "Lblx{}()", end: endOf({ finals: ["Lble{}()"] }), kind: "none", required: [], fails: false,
  },
  {
    name: "rule 1: the start held as written asks nothing",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lblb{}() : SortS{} ${CTOR}`, "axiom{} \\rewrites{SortS{}}(Lblb{}(), Lblgo{}()) []"]),
    start: "Lblgo{}()", end: endOf({ finals: ["Lblgo{}()"] }), kind: "none", required: [], fails: false,
  },
  {
    name: "rule 1b: a rule the run reaches writes bad under another reading of the open point",
    text: module([`symbol Lblst{}(SortS{}) : SortS{} ${CTOR}`, `symbol Lbla{}() : SortS{} ${CTOR}`, `symbol Lblbad{}() : SortS{} ${CTOR}`, "axiom{} \\rewrites{SortS{}}(Lblst{}(Lbla{}()), Lblbad{}()) []"]),
    start: "Lblst{}(Lbla{}())", end: endOf({ open: "kk:t999-other" }, ["Lblst{}(Lbla{}())"]), kind: "count", required: ALL3, fails: true,
  },
  {
    name: "rule 1b: a loop under the defaults with only count points open still writes its result",
    text: module(["symbol Lbla{}() : SortS{} []", "symbol Lblb{}() : SortS{} []", "axiom{R} \\in{SortS{}, R}(Lbla{}(), Lblb{}()) []", "axiom{} \\rewrites{SortS{}}(Lbla{}(), Lblb{}()) []"]),
    start: "Lbla{}()", end: endOf({ open: T400 }, []), kind: "count", required: [T400], fails: false,
  },
  ...[true, false].map((includeCount): SelfCase => ({
    name: "rule 1b: a second application can block at the first result, count " + (includeCount ? "present" : "missing"),
    text: module(["symbol go{}(SortS{}) : SortS{} []", "symbol f{}(SortS{}) : SortS{} [function{}()]", "axiom{} \\rewrites{SortS{}}(go{}(X:SortS{}), go{}(f{}(X:SortS{}))) []"]),
    start: "go{}(Y:SortS{})", end: endOf({ open: includeCount ? [T03, T400] : T03 }, []),
    kind: "count", required: [T400], fails: !includeCount,
  })),
  {
    name: "rule 1b released: one rule, {} under the defaults, t03 alone open (K151)",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lblc{}(SortS{}) : SortS{} ${CTOR}`, "symbol Lblf{}() : SortS{} [function{}()]", "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblf{}())) []"]),
    start: "Lblgo{}()", end: endOf({ open: T03 }, []), kind: "none", required: [], fails: false,
  },
  {
    name: "rule 1b released: the same naming the count's ids is surplus",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lblc{}(SortS{}) : SortS{} ${CTOR}`, "symbol Lblf{}() : SortS{} [function{}()]", "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblf{}())) []"]),
    start: "Lblgo{}()", end: endOf({ open: [T03, ...ALL3] }, []), kind: "none", required: [], fails: true,
  },
  {
    name: "rule 1b: another open point beside t03 may give the right side a value",
    text: module([`symbol Lblgo{}() : SortS{} ${CTOR}`, `symbol Lblc{}(SortS{}) : SortS{} ${CTOR}`, "symbol Lblf{}() : SortS{} [function{}()]", "axiom{} \\rewrites{SortS{}}(Lblgo{}(), Lblc{}(Lblf{}())) []"]),
    start: "Lblgo{}()", end: endOf({ open: [T03, "kk:t999-other", ...ALL3] }, []), kind: "count", required: ALL3, fails: false,
  },
  {
    name: "COUNT_RELEASE: rule 1b's one reachable rule released, the start final, no id asked",
    text: ST_TEXT, start: "Lblst{}(Lbla{}())", end: releasing(endOf({ open: "kk:t999-other" }, ["Lblst{}(Lbla{}())"]), ST_BAD), kind: "none", required: [], fails: false,
  },
  {
    name: "COUNT_RELEASE: the same naming the released ids is surplus",
    text: ST_TEXT, start: "Lblst{}(Lbla{}())", end: releasing(endOf({ open: ["kk:t999-other", ...ALL3] }, ["Lblst{}(Lbla{}())"]), ST_BAD), kind: "none", required: [], fails: true,
  },
  {
    name: "COUNT_RELEASE: a rule the text does not have releases nothing",
    text: ST_TEXT, start: "Lblst{}(Lbla{}())", end: releasing(endOf({ open: ["kk:t999-other", ...ALL3] }, ["Lblst{}(Lbla{}())"]), "\\rewrites{SortS{}}(Lblst{}(Lblbad{}()), Lbla{}())"), kind: "count", required: ALL3, fails: true,
  },
  {
    name: "COUNT_RELEASE: another reachable rule's right side still asks its own ids",
    text: ST_TWO, start: "Lblst{}(Lbla{}())", end: releasing(endOf({ open: ["kk:t999-other", T400] }, ["Lblst{}(Lbla{}())"]), ST_BAD), kind: "count", required: [T400], fails: false,
  },
  {
    name: "COUNT_RELEASE: a release freeing no id is idle",
    text: ST_TWO, start: "Lblst{}(Lbla{}())", end: releasing(endOf({ open: ["kk:t999-other", ...ALL3] }, ["Lblst{}(Lbla{}())"]), "\\rewrites{SortS{}}(Lblst{}(Lbla{}()), Lblok{}())"), kind: "count", required: ALL3, fails: true,
  },
  {
    name: "COUNT_RELEASE: a default final holding what the released rule writes",
    text: ST_TEXT, start: "Lblst{}(Lbla{}())", end: releasing(endOf({ open: ["kk:t999-other", ...ALL3] }, ["Lblbad{}()"]), ST_BAD), kind: "count", required: ALL3, fails: true,
  },
  {
    name: "COUNT_RELEASE: a release at a strict finals end",
    text: ST_TEXT, start: "Lblst{}(Lbla{}())", end: releasing(endOf({ finals: ["Lblst{}(Lbla{}())"] }), ST_BAD), kind: "none", required: [], fails: true,
  },
  {
    name: "rule 2: no rule, one counted term twice below a function, values as bare finals",
    text: module([`symbol Lblr{}(SortS{}) : SortS{} ${CTOR}`, `symbol Lblk{}() : SortS{} ${CTOR}`, `symbol Lblj{}() : SortS{} ${CTOR}`, "symbol Lblf{}(SortS{}, SortS{}) : SortS{} [function{}()]"]),
    start: "Lblr{}(Lblf{}(Lblk{}(), Lblk{}()))", end: endOf({ finals: ["Lblr{}(Lblk{}())"] }), kind: "held", required: ALL3, fails: true, fails_naming: true,
  },
  {
    name: "rule 2: the same, the start held as the strict end beside the values (EXACT_STRICT_DEFAULT)",
    text: module([`symbol Lblr{}(SortS{}) : SortS{} ${CTOR}`, `symbol Lblk{}() : SortS{} ${CTOR}`, `symbol Lblj{}() : SortS{} ${CTOR}`, "symbol Lblf{}(SortS{}, SortS{}) : SortS{} [function{}()]"]),
    start: "Lblr{}(Lblf{}(Lblk{}(), Lblk{}()))", end: endOf({ finals: ["Lblr{}(Lblf{}(Lblk{}(), Lblk{}()))"] }, ["Lblr{}(Lblk{}())"]), kind: "held", required: ALL3, fails: false, fails_naming: true,
  },
  {
    name: "rule 2: two counted terms once each below a function hold pointwise",
    text: module([`symbol Lblr{}(SortS{}) : SortS{} ${CTOR}`, `symbol Lblk{}() : SortS{} ${CTOR}`, `symbol Lblj{}() : SortS{} ${CTOR}`, "symbol Lblf{}(SortS{}, SortS{}) : SortS{} [function{}()]"]),
    start: "Lblr{}(Lblf{}(Lblk{}(), Lblj{}()))", end: endOf({ finals: ["Lblr{}(Lblk{}())"] }), kind: "none", required: [], fails: false,
  },
  {
    name: "rule 2: a counted term at the top only, no function reading it",
    text: module([`symbol Lblr{}(SortS{}) : SortS{} ${CTOR}`, `symbol Lblk{}() : SortS{} ${CTOR}`, "symbol Lblf{}(SortS{}) : SortS{} [function{}()]"]),
    start: "Lblr{}(Lblk{}())", end: endOf({ finals: ["Lblr{}(Lblk{}())"] }), kind: "none", required: [], fails: false,
  },
];

function selfTest(binding: P): number {
  let bad = 0;
  for (const c of SELF_CASES) {
    for (const naming of [false, true]) {
      for (const written of [true, false]) {
        const v = verdictOf(binding, c.name, c.text, c.start, c.end, naming, written);
        const want = !written && c.unwritten !== undefined ? c.unwritten : c;
        const wantFails = naming && c.fails_naming !== undefined ? c.fails_naming : want.fails;
        const ok = v.kind === want.kind && v.required.join(",") === [...want.required].sort().join(",") && fails(v) === wantFails;
        if (!ok) {
          bad++;
          process.stdout.write(`self-test FAIL (naming ${naming}, written fixes ${written}): ${c.name}: kind ${v.kind}, required ${v.required.join(",")}, fails ${fails(v)}\n`);
        }
      }
    }
  }
  process.stdout.write(`countopen.ts --self-test: ${SELF_CASES.length} cases, ${bad} failed\n`);
  return bad === 0 ? 0 : 1;
}

const TOML_MANY = "import json, sys, tomllib\nout = {}\nfor p in sys.argv[1:]:\n    with open(p, 'rb') as f:\n        out[p] = tomllib.load(f)\njson.dump(out, sys.stdout)\n";
function readTomlMany(files: string[]): Record<string, P> {
  return JSON.parse(execFileSync("python3", ["-I", "-c", TOML_MANY, ...files], { encoding: "utf8", maxBuffer: 1 << 30 }));
}

function usage(message: string): never {
  process.stderr.write(`countopen.ts: ${message}\nusage: countopen.ts --binding BINDING [--check] [--json] [--naming-parts] [--count-unwritten] [ID...] | --binding BINDING --self-test\n`);
  process.exit(2);
}

function main(): void {
  const args = process.argv.slice(2);
  let bindingPath: string | undefined;
  let check = false, json = false, selfTestOnly = false;
  const only: string[] = [];
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--binding" && i + 1 < args.length) bindingPath = args[++i];
    else if (args[i] === "--check") check = true;
    else if (args[i] === "--json") json = true;
    else if (args[i] === "--naming-parts") NAMING_PARTS = true;
    else if (args[i] === "--count-unwritten") WRITTEN_FIXES = false;
    else if (args[i] === "--self-test") selfTestOnly = true;
    else if (args[i].startsWith("--")) usage(`unknown argument ${args[i]}`);
    else only.push(args[i]);
  }
  if (bindingPath === undefined) usage("--binding is required");
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath));
  if (selfTestOnly) process.exit(selfTest(binding));
  const all = fs.readdirSync(CONTROLS, { withFileTypes: true }).filter((e) => e.isDirectory()).map((e) => e.name).sort();
  const ids = only.length > 0 ? all.filter((id) => only.some((o) => id === o || id.startsWith(o + "-"))) : all;
  const ends = readTomlMany(ids.map((id) => path.join(CONTROLS, id, "end.toml")));
  const out: Verdict[] = [];
  let failed = 0;
  for (const id of ids) {
    const dir = path.join(CONTROLS, id);
    let v: Verdict;
    try {
      v = verdictOf(binding, id, fs.readFileSync(path.join(dir, `${id}.kore`), "utf8"), fs.readFileSync(path.join(dir, "start.kore"), "utf8"), ends[path.join(dir, "end.toml")]);
    } catch (e) {
      process.stderr.write(`countopen.ts: ${id}: ${e}\n`);
      process.exit(2);
    }
    out.push(v);
    if (v.kind === "none" && v.surplus.length === 0 && v.released.length === 0 && v.releaseFault === undefined) continue;
    const bad = fails(v);
    if (bad) failed++;
    if (!json && (!check || bad)) {
      process.stdout.write(`${bad ? "FAIL " : ""}${id} ${v.kind} strict=${v.strictForm} missing=${v.missing.join(",") || "-"} terms=${v.terms.join(",")}${v.reachedOnly.length ? ` reached=${v.reachedOnly.join(",")}` : ""}${v.surplus.length ? ` surplus=${v.surplus.join(",")}` : ""}${v.released.length ? ` released=${v.released.join(",")}` : ""}${v.releaseFault ? ` release-fault="${v.releaseFault}"` : ""}${v.kind === "held" ? ` exact=${v.exactBeside}` : ""}${v.exempt ? " exempt" : ""}\n`);
    }
  }
  if (json) process.stdout.write(JSON.stringify(out, null, 1) + "\n");
  const rel = out.filter((v) => v.released.length > 0 && v.releaseFault === undefined).map((v) => v.id);
  const skipped = out.filter((v) => v.skipped !== undefined).map((v) => v.id);
  process.stderr.write(`countopen.ts: ${ids.length} controls; ${out.filter((v) => v.kind === "count").length} count, ${out.filter((v) => v.kind === "held").length} held; ${rel.length} released by [[count_release]]${rel.length ? ` (${rel.join(", ")})` : ""}; ${skipped.length} skipped, a start no valid KORE beside a refused end${skipped.length ? ` (${skipped.join(", ")})` : ""}; ${failed} fail\n`);
  if (check && failed > 0) process.exit(1);
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
