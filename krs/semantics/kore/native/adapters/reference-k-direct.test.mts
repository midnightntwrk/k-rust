// bun test adapters/reference-k-direct.test.mts (in native/; KORE_K_BINDING: the binding's .node
// file; KORE_K_KRUST_DEFINITION: krust's kcompile of kore.k, as reference-k-direct.mts reads them).
//
// No reference K runs here unless REFERENCE_K_DIRECT_LIVE=1. Every other test replays a transcript
// of reference-k-direct.fixtures/ through runLeg, the adapter's logic over its backend:
//   c100, c21, c49              recorded live (REFERENCE_K_DIRECT_RECORD) on the indexed
//                               definition.kore of each case and its init application (*.init.kore,
//                               reference krun --depth 0 --output kore on a re-kompile of the case),
//                               when the server was kore-rpc-booster: they exercise the leg's logic
//                               over a backend's replies (a PGM the simplify evaluates), and the
//                               replies have the RPC protocol's shape whichever server gave them;
//   c100-search-depth-0         recorded live with the search's depth at 0: the cut start comes
//                               back as a solution, which has a successor;
//   t410                        recorded live (kore-rpc) on the native text
//                               t410-two-priority-attributes, which the server refuses to load;
//   *-heap                     the GHC heap bound reached by the server or by kore-exec (hand-written);
//   c100-search-clock-stop      a clock stop of the search (hand-written): no answer, since the
//                               adapter has no clock that answers;
//   c100-search-empty           c100's replies, the search answering \bottom (built by the binding),
//                               and execute at max-depth 1 from the start answering depth-bound
//                               (hand-written: c100's start steps to ok(1));
//   c111                        recorded live (kore-rpc, DEF after step 0's rewrites) on the native
//                               control c111-guard-hookless-items, which has no rewrite axiom: the
//                               search answers \bottom and the start is stuck, so it is the final;
//   c08-undef-rhs-blocks        recorded live (kore-rpc, binding b4d808381d, DEF after step 0's three
//                               rewrites) on the kompiled case: the search answers \bottom and
//                               execute from the start answers `vacuous` at depth 0 (c10 records the
//                               same replies), so the end has no final;
//   c1-t409-alone-marked, c703-rhs-bottom-blocks, c111
//                               recorded live (kore-rpc, binding 26bfc65106, DEF after step 0's three
//                               rewrites, 0c adding constructor, functional and injective): c1 now
//                               final, c703 vacuous (its end {}), c111 as before;
//   c1-t409-alone               recorded live before step 0c existed (kore-rpc, DEF after step 0's
//                               two rewrites; kept as the backend's report on the unmarked text) on the native
//                               control: kore-exec's report of an internal error (ErrorException,
//                               Step.hs:241), could-not-apply backend-internal-error;
//   c33-list-middle-frame       recorded live on the kompiled case (its committed definition): the
//                               internal-error entry ErrorRewritesInstantiation;
//   c182                        recorded live (kore-rpc, binding bf3a03a8 of main's
//                               crates/k-rust-napi, 2026-11-30) on the native control
//                               c182-t13-residual-in-successor: a solution under \ceil(f(c)),
//                               executed as its conjunction, stuck: a final;
//   predicate-alone             recorded live (same build) on the hand-written
//                               predicate-alone.kore: two solutions, each a constructor term under
//                               a predicate alone; the bare start steps (the server answers
//                               `branching`), its conjunction with the negated condition is stuck;
//   c246                        recorded live (kore-rpc, binding k-rust-bind/8dc4114cc6, main at
//                               FORMRW-3, 2026-12-02) on the native control
//                               c246-collslice-list-index-arg: step 0c leaves Lblz, a functional{}()
//                               constant at the INT.Int sort SortN, and marks nothing; the server
//                               loads DEF, the search answers the start under \ceil(get(.., z)),
//                               executed as its conjunction, stuck: a final. (Before FORMRW-3,
//                               c246-load-refused: 0c marked Lblz a constructor and the server
//                               refused DEF. A load refusal stays pinned: t410 and n21-load-refused
//                               recorded live, and the malformed n21-n31 tests, whose capturing
//                               backend refuses DEF as step 0 left it.)
//   n21-load-refused, c113-load recorded live (kore-rpc, binding of main's crates/k-rust-napi,
//                               2026-11-30), each on DEF after step 0a and 0b, where 0c stops:
//                               the server refuses n21's (ErrorVerify), loads c113's;
//   c403-undecided              recorded live (kore-rpc, binding 26bfc65106, 2026-11-29) on the native
//                               control c403-setvar-rhs-only: the search answers \bottom, the start
//                               steps to one state at depth 1, which is stuck: could-not-apply
//                               backend-internal-error (c511, c832 and c833 give the same replies);
//   c820-solution-invalid-params  recorded live (same build) on the native control
//                               c820-kddefcite-t712-chrchar-surrogate: the server answers Invalid
//                               params to the solution's execute, could-not-apply backend-internal-error;
//   c1511-solution-runtime-error  recorded live (kore-rpc, binding k-rust-bind/6074fb3cae,
//                               2026-11-30) on the native control c1511-buffer-one-content, the work
//                               directory's name written <workdir>: the server answers Runtime error
//                               (code -32002) to the execute of kore-exec's constrained solution, the
//                               same on each of three fresh servers (as for c115, c134 and c1512):
//                               could-not-apply backend-internal-error;
//   rewrite-off-spine.kore      a definition with a \rewrites under \not, whose sides step 0
//                               refuses to write (hand-written);
//   c100-one-step-search-from-final.kore   kore-exec --searchType ONE --depth 1 from c100's final,
//                               recorded: why the no-successor check is not a one-step search.
// The c100, c21 and c49 tests read each case's definition.kore by kompiled.toml's path rule
// ($KK_KOMPILED_ROOT/<pin>/<key>/definition.kore, not committed), checked against the row's
// definition_kore_sha256, and are skipped, saying so, where KK_KOMPILED_ROOT is unset or the file
// is absent. Every term is read,
// printed and compared by the binding.
//
// The live test, REFERENCE_K_DIRECT_LIVE=1 with K_KOMPILE set to the pinned kompile, runs the
// adapter end to end on c100 (one server and one kore-exec, a few seconds, well under 1 GB).
import { describe, expect, test } from "bun:test";
import { createRequire } from "node:module";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { doneAnswer, type KoreKDefinition } from "./finals-answer.mts";
import {
  ADAPTER_REFUSED, BACKEND_INTERNAL_ERROR, FINALS_UNDER_PREDICATE, moduleRefusal, BACKEND_REFUSED, REASON_PREFIXES, reasonClass, Failure, formMetrics, formRewrites, FREE_CONSTRUCTORS, internalError, MemoBackend, memoryHalt, runLeg,
  INVALID_PARAMS, KORE_RPC_RUNTIME_ERROR, LiveBackend, scrubLog, START_READING, type Answer, type Backend, type Binding, type Form, type FormRefusal, type Opened, type Premise, type RpcReply, type SearchReply, type Transcript,
} from "./reference-k-direct.mts";
import { Calls, type Lines } from "./calls.mts";
import { DEPTH, signalOf, tailOf } from "./reference-k-direct-run.mts";

const here = path.dirname(fileURLToPath(import.meta.url));
const native = path.resolve(here, "..");
const fixtures = path.join(here, "reference-k-direct.fixtures");
const bindingPath = process.env.KORE_K_BINDING;
const krust = process.env.KORE_K_KRUST_DEFINITION;
if (!bindingPath || !krust) throw new Error("set KORE_K_BINDING and KORE_K_KRUST_DEFINITION (see the header)");
const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding & {
  parseKastNative(source: string): { text: string; json: string };
};
let koreKCache: KoreKDefinition | undefined;
const koreK = () => (koreKCache ??= binding.openRunnableDefinitionNative(krust));
const fixture = (name: string) => fs.readFileSync(path.join(fixtures, name), "utf8");

// The case's indexed definition.kore (kompiled.toml), or null where this host has none.
const index = Bun.TOML.parse(fs.readFileSync(path.join(native, "../kompiled.toml"), "utf8")) as {
  pin: string;
  entry: { id: string; key: string; definition_kore_sha256: string }[];
};
function definitionOf(id: string): string | null {
  const row = index.entry.find((e) => e.id === id);
  if (!row) throw new Error(`kompiled.toml has no row ${id}`);
  const root = process.env.KK_KOMPILED_ROOT;
  if (!root) {
    console.warn(`reference-k-direct.test: SKIPPING ${id}: KK_KOMPILED_ROOT is unset`);
    return null;
  }
  const file = path.join(root, index.pin, row.key, "definition.kore");
  if (!fs.existsSync(file)) {
    console.warn(`reference-k-direct.test: SKIPPING ${id}: ${file} is not on this host`);
    return null;
  }
  const text = fs.readFileSync(file, "utf8");
  const sha = createHash("sha256").update(text).digest("hex");
  if (sha !== row.definition_kore_sha256) throw new Error(`${file} has sha256 ${sha}, not the row's ${row.definition_kore_sha256}`);
  return text;
}
const CASES = { c100: "c100-macro-registry-name", c21: "c21-map-concat", c49: "c49-string-bool-eq" } as const;
const definitions = Object.fromEntries(Object.entries(CASES).map(([k, id]) => [k, definitionOf(id)])) as Record<keyof typeof CASES, string | null>;

const T410 = path.resolve(native, "../texts/t410-two-priority-attributes");
const t410 = {
  def: fs.readFileSync(path.join(T410, "t410-two-priority-attributes.kore"), "utf8"),
  pgm: fs.readFileSync(path.join(T410, "start.kore"), "utf8"),
  module: "T410-TWO-PRIORITY-ATTRIBUTES",
};

const C111 = path.resolve(native, "controls/c111-guard-hookless-items");
const c111 = {
  def: fs.readFileSync(path.join(C111, "c111-guard-hookless-items.kore"), "utf8"),
  pgm: fs.readFileSync(path.join(C111, "start.kore"), "utf8"),
  module: "C111-GUARD-HOOKLESS-ITEMS",
};

const control = (id: string, module: string) => {
  const dir = path.resolve(native, "controls", id);
  return { def: fs.readFileSync(path.join(dir, `${id}.kore`), "utf8"), pgm: fs.readFileSync(path.join(dir, "start.kore"), "utf8"), module };
};
const c1 = control("c1-t409-alone", "C1-T409-ALONE");
const c182 = control("c182-t13-residual-in-successor", "C182-T13-RESIDUAL-IN-SUCCESSOR");
const c403 = control("c403-setvar-rhs-only", "C403-SETVAR-RHS-ONLY");
const c820 = control("c820-kddefcite-t712-chrchar-surrogate", "C820-KDDEFCITE-T712-CHRCHAR-SURROGATE");
const c1511 = control("c1511-buffer-one-content", "C1511-BUFFER-ONE-CONTENT");

// A backend that gives a transcript's replies in order, each to the call it was recorded for.
class Replay implements Backend {
  private at = 0;
  constructor(private transcript: Transcript) {}
  private next(call: string, args?: unknown): any {
    const entry = this.transcript[this.at++];
    if (!entry) throw new Error(`the transcript has no reply for call ${this.at} (${call})`);
    expect(entry.call).toBe(call);
    if (entry.args !== undefined || args !== undefined) expect(args).toEqual(entry.args);
    return entry.reply;
  }
  async open() {
    return this.next("open");
  }
  async simplify() {
    return this.next("simplify");
  }
  async execute(_state: string, maxDepth: number) {
    return this.next("execute", { maxDepth });
  }
  async search() {
    return this.next("search");
  }
  async close() {}
  done() {
    expect(this.at).toBe(this.transcript.length);
  }
}

// A backend that answers the load as told and records each call; any later call is a defect of
// the test (the leg asked more of it than the load).
class Capturing implements Backend {
  readonly calls: string[] = [];
  constructor(private opened: Opened) {}
  async open() {
    this.calls.push("open");
    return this.opened;
  }
  async simplify(): Promise<RpcReply> {
    this.calls.push("simplify");
    throw new Error("simplify asked");
  }
  async execute(): Promise<RpcReply> {
    this.calls.push("execute");
    throw new Error("execute asked");
  }
  async search(): Promise<SearchReply> {
    this.calls.push("search");
    throw new Error("search asked");
  }
  async close() {}
}

async function replay(name: string, def: string, pgm: string, module = "CASE", form?: Form): Promise<{ answer: Answer; premise?: Premise }> {
  return replayTranscript(JSON.parse(fixture(`${name}.transcript.json`)), def, pgm, module, form);
}
async function replayTranscript(transcript: Transcript, def: string, pgm: string, module = "CASE", form?: Form): Promise<{ answer: Answer; premise?: Premise }> {
  const backend = new Replay(transcript);
  let premise: Premise | undefined;
  const answer = await runLeg({
    binding, object: binding.parseKoreDefinitionNative(def), module, pgm, backend, koreK, premise: (p) => (premise = p), form,
  });
  backend.done();
  return { answer, premise };
}

// Two answer cells are one term: each K text read back by the binding, compared as KAST.
const sameCell = (left: string, right: string) =>
  binding.kastFirstDifferenceNative(binding.parseKastNative(left).json, binding.parseKastNative(right).json) === null;
// A kompiled case's end is at its top cell's sort, the start's, at the module CASE; it is the end
// of the start `pgm` (the run's PGM), whose free variables its normal form keeps.
const TOP = { module: "CASE", sort: JSON.stringify({ tag: "SortApp", name: "SortGeneratedTopCell", args: [] }) };
const startOf = (pgm: string) => binding.parseKoreNative(pgm).json;
const doneOf = (def: string, init: string, ...finals: string[]) =>
  doneAnswer(binding, koreK(), binding.parseKoreDefinitionNative(def), { ...TOP, start: startOf(fixture(init)) }, finals.map((name) => ({ text: fixture(name) }))).text;
const cell = (a: Answer) => {
  if (a.end !== "final") throw new Error(`the answer is ${JSON.stringify(a)}, not final`);
  return a.cells.answer;
};

describe("a final answer", () => {
  test.skipIf(!definitions.c100)("c100: one final, ok(1), from simplify's start", async () => {
    const { answer, premise } = await replay("c100", definitions.c100!, fixture("c100.init.kore"));
    expect(answer.readings).toEqual([START_READING]);
    expect(sameCell(cell(answer), doneOf(definitions.c100!, "c100.init.kore", "c100.final.kore"))).toBe(true);
    expect(premise?.start_by).toBe("simplify");
    expect(premise?.init.sha256).toMatch(/^[0-9a-f]{64}$/);
  });

  test.skipIf(!definitions.c49)("c49: the two finals, b(..) and c(\"ac\")", async () => {
    const { answer } = await replay("c49", definitions.c49!, fixture("c49.init.kore"));
    expect(sameCell(cell(answer), doneOf(definitions.c49!, "c49.init.kore", "c49.final-1.kore", "c49.final-2.kore"))).toBe(true);
    expect(sameCell(cell(answer), doneOf(definitions.c49!, "c49.init.kore", "c49.final-1.kore"))).toBe(false);
  });

  test.skipIf(!definitions.c21)("c21: finals holding Maps", async () => {
    const { answer } = await replay("c21", definitions.c21!, fixture("c21.init.kore"));
    expect(answer.end).toBe("final");
  });

  test("c111: no rewrite axiom, the search answers \\bottom, and the stuck start is the one final, its metrics step 0's counts", async () => {
    const form = formRewrites(binding, c111.def) as Form;
    const { answer } = await replay("c111", c111.def, c111.pgm, c111.module, form);
    expect(answer.readings).toEqual([START_READING]);
    if (answer.end !== "final") throw new Error(`the answer is ${JSON.stringify(answer)}, not final`);
    expect(answer.metrics).toEqual({ ...formMetrics(form), [FINALS_UNDER_PREDICATE]: 0 });
    const sort = JSON.stringify({ tag: "SortApp", name: "SortS", args: [] });
    const fromStart = doneAnswer(binding, koreK(), binding.parseKoreDefinitionNative(c111.def), { module: c111.module, sort, start: startOf(c111.pgm) }, [{ text: c111.pgm }]).text;
    expect(sameCell(answer.cells.answer, fromStart)).toBe(true);
  });

  test("c08: the search answers \\bottom and the start's step is vacuous, so the end has no final, done(.Set)", async () => {
    const dir = path.resolve(native, "../cases/c08-undef-rhs-blocks");
    const def = fs.readFileSync(path.join(dir, "definition.kompile-7.1.337-haskell.kore"), "utf8");
    const form = formRewrites(binding, def) as Form;
    const pgm = fs.readFileSync(path.join(dir, "start.kore"), "utf8");
    const { answer } = await replay("c08-undef-rhs-blocks", def, pgm, "CASE", form);
    expect(answer.readings).toEqual([START_READING]);
    expect(answer.assumes).toBeUndefined(); // a kompiled text: nothing marked
    // The end with no final, built by finals-answer.mts from no finals.
    expect(sameCell(cell(answer), doneAnswer(binding, koreK(), binding.parseKoreDefinitionNative(def), { ...TOP, start: startOf(pgm) }, []).text)).toBe(true);
  });

  // Recorded with the binding at 26bfc65106, whose markFreeConstructors adds constructor, functional
  // and injective: kore-exec now loads both texts (before it, both were "Expected function-like term").
  const strictEnd = (id: string, module: string) => {
    const c = control(id, module);
    // The strict end's finals, or, where the strict end is open (c703 since kdendshape), the
    // default end's, the end of the strict run's decided default that the backend's run takes.
    const end = Bun.TOML.parse(fs.readFileSync(path.resolve(native, "controls", id, "end.toml"), "utf8")) as { end: { finals?: string[] }[]; default_end?: { finals: string[] } };
    const finals = end.end[0].finals ?? end.default_end!.finals;
    const sort = JSON.stringify({ tag: "SortApp", name: "SortS", args: [] });
    return { c, cell: doneAnswer(binding, koreK(), binding.parseKoreDefinitionNative(c.def), { module, sort, start: startOf(c.pgm) }, finals.map((text) => ({ text }))).text };
  };

  test("c703, marked: r1's right side is \\bottom, so the start's step is vacuous and the end is the control's {}", async () => {
    const { c, cell: want } = strictEnd("c703-rhs-bottom-blocks", "C703-RHS-BOTTOM-BLOCKS");
    const { answer } = await replay("c703-rhs-bottom-blocks", c.def, c.pgm, c.module, formRewrites(binding, c.def) as Form);
    expect(answer.assumes).toEqual([FREE_CONSTRUCTORS]);
    expect(sameCell(cell(answer), want)).toBe(true);
  });

  test("c1-t409-alone, marked: the backend now answers final, the control's end", async () => {
    const { c, cell: want } = strictEnd("c1-t409-alone", "C1-T409-ALONE");
    const { answer } = await replay("c1-t409-alone-marked", c.def, c.pgm, c.module, formRewrites(binding, c.def) as Form);
    expect(answer.assumes).toEqual([FREE_CONSTRUCTORS]);
    expect(sameCell(cell(answer), want)).toBe(true);
  });

  // Step 3b/4 (header): a solution under a predicate is the final \and{S}(configuration, predicate),
  // and step 4 executes that conjunction. CaptureReplay keeps every state given to execute after the
  // search, so the test sees which pattern the server was asked about.
  class CaptureReplay extends Replay {
    readonly executed: string[] = [];
    async execute(state: string, maxDepth: number) {
      this.executed.push(state);
      return super.execute(state, maxDepth);
    }
  }
  const constrainedRun = async (name: string, c: { def: string; pgm: string; module: string }) => {
    const transcript = JSON.parse(fixture(`${name}.transcript.json`)) as Transcript;
    const backend = new CaptureReplay(transcript);
    const object = binding.parseKoreDefinitionNative(c.def);
    const answer = await runLeg({ binding, object, module: c.module, pgm: c.pgm, backend, koreK, form: formRewrites(binding, c.def) as Form });
    backend.done();
    const search = transcript.find((e) => e.call === "search")!.reply as SearchReply;
    const solutions = JSON.parse(binding.searchSolutionsNative(binding.parseKoreNative(search.output!).json, "X")) as { configuration: unknown; predicate: unknown }[];
    const sort = JSON.stringify({ tag: "SortApp", name: "SortS", args: [] });
    const done = (finals: string[]) => doneAnswer(binding, koreK(), object, { module: c.module, sort, start: startOf(c.pgm) }, finals.map((json) => ({ json }))).text;
    return { answer, executed: backend.executed, solutions, done };
  };

  test("c182, recorded live: the solution under \\ceil(f(c)) is a final; step 4 executes it with its predicate; its CONDNF is the control's default end", async () => {
    const { answer, executed, solutions, done } = await constrainedRun("c182", c182);
    expect(solutions.length).toBe(1);
    expect(solutions[0].predicate).not.toBeNull();
    expect(answer.readings).toEqual([START_READING]);
    expect(answer.assumes).toBeUndefined(); // every symbol of c182 is marked: nothing assumed
    expect(executed.length).toBe(1);
    expect(sameCell(cell(answer), done(executed))).toBe(true);
    // The mark counts the final under a predicate, though CONDNF absorbed the predicate.
    if (answer.end === "final") expect(answer.metrics?.[FINALS_UNDER_PREDICATE]).toBe(1);
    // kore.k's end at the strict run's decided defaults: \ceil(f(c)) is absorbed by e(f(c)) in CONDNF.
    const end = Bun.TOML.parse(fs.readFileSync(path.resolve(native, "controls/c182-t13-residual-in-successor/end.toml"), "utf8")) as { default_end: { finals: string[] } };
    expect(sameCell(cell(answer), done(end.default_end.finals.map((text) => binding.parseKoreNative(text).json)))).toBe(true);
  });

  test("predicate-alone, recorded live: two finals each conditioned by a predicate alone; the conjunctions are executed, not the bare configurations", async () => {
    const pa = { def: fixture("predicate-alone.kore"), pgm: "Lbla{}()", module: "PREDICATE-ALONE" };
    const { answer, executed, solutions, done } = await constrainedRun("predicate-alone", pa);
    expect(solutions.length).toBe(2);
    expect(solutions.every((s) => s.predicate !== null)).toBe(true);
    expect(executed.length).toBe(2);
    if (answer.end === "final") expect(answer.metrics?.[FINALS_UNDER_PREDICATE]).toBe(2);
    // What execute was given is what the answer holds: the two conjunctions, through CONDNF.
    expect(sameCell(cell(answer), done(executed))).toBe(true);
    // Not the bare configurations a and b: the bare a steps by r (the live server answers it
    // "branching" at depth 0, 2 next states), so executing it would have answered exhausted.
    const bare = solutions.map((s) => JSON.stringify(s.configuration));
    expect(sameCell(cell(answer), done(bare))).toBe(false);
    for (const [i, state] of executed.entries()) expect(sameCell(done([state]), done([bare[i]]))).toBe(false);
  });

  // Re-derived for k-rust FORMRW-3 (8dc4114cc6): step 0c leaves every symbol it would mark at a
  // hooked sort, mark `result-sort-hook`. A sort hook fixes the sort's elements (kk:t405 D), and
  // marking Lblz a free constructor would make it a generator of SortN, which the text does not
  // state. Before FORMRW-3 step 0c marked Lblz, and the server refused to load DEF ("Cannot
  // define constructor Lblz for hooked sort SortN{}"). That recorded replay (c246-load-refused) is
  // dropped: the form no longer makes that request. c246 loads because step 0c leaves Lblz
  // unmarked; its replay is c246.transcript.json, recorded live at FORMRW-3 (8dc4114cc6).
  test("c246, recorded live: step 0c leaves Lblz, a functional{}() constant at the INT.Int sort SortN, so nothing is assumed; the solution under \\ceil(get(.., z)) is the final, and its CONDNF is the control's strict end", async () => {
    const c246 = control("c246-collslice-list-index-arg", "C246-COLLSLICE-LIST-INDEX-ARG");
    // Step 0c as the leg reads it: Lblz is left at its hooked sort and the text marks every other
    // symbol, so no symbol is marked and no hypothesis is taken.
    const form = formRewrites(binding, c246.def) as Form;
    expect(form.marks.hypothesis).toBeNull();
    expect(form.marks.applied).toEqual([]);
    expect(form.marks.left.map((l) => [l.symbol, l.mark])).toEqual([["Lblz", "result-sort-hook"]]);
    const { answer, executed, solutions, done } = await constrainedRun("c246", c246);
    expect(solutions.length).toBe(1);
    expect(solutions[0].predicate).not.toBeNull();
    expect(answer.readings).toEqual([START_READING]);
    expect(answer.assumes).toBeUndefined();
    expect(executed.length).toBe(1);
    expect(sameCell(cell(answer), done(executed))).toBe(true);
    expect(answer.end).toBe("final");
    if (answer.end === "final") {
      expect(answer.metrics?.["form-free-constructors-marked"]).toBe(0);
      expect(answer.metrics?.["form-free-constructors-left"]).toBe(1);
    }
    // The control's strict end: the start pattern, whose own definedness the solution's \ceil
    // restates (end.toml's argument).
    const end = Bun.TOML.parse(fs.readFileSync(path.resolve(native, "controls/c246-collslice-list-index-arg/end.toml"), "utf8")) as { end: { finals: string[] }[] };
    expect(sameCell(cell(answer), done(end.end[0].finals.map((text) => binding.parseKoreNative(text).json)))).toBe(true);
  });

  test("only `vacuous` at depth 0 explains an empty search by no final; depth-bound, or vacuous past depth 0, still fails", async () => {
    const dir = path.resolve(native, "../cases/c08-undef-rhs-blocks");
    const def = fs.readFileSync(path.join(dir, "definition.kompile-7.1.337-haskell.kore"), "utf8");
    const pgm = fs.readFileSync(path.join(dir, "start.kore"), "utf8");
    const t = JSON.parse(fixture("c08-undef-rhs-blocks.transcript.json")) as Transcript;
    const at = t.findIndex((e) => e.call === "execute");
    const reply = t[at].reply as { result: { reason: string; depth: number } };
    const run = (tr: Transcript) => {
      const backend = new Replay(tr);
      return runLeg({ binding, object: binding.parseKoreDefinitionNative(def), module: "CASE", pgm, backend, koreK });
    };
    const cut = structuredClone(t);
    (cut[at].reply as typeof reply).result.reason = "depth-bound";
    expect(await run(cut).catch((e) => e)).toBeInstanceOf(Failure);
    const deeper = structuredClone(t);
    (deeper[at].reply as typeof reply).result.depth = 1;
    expect(await run(deeper).catch((e) => e)).toBeInstanceOf(Failure);
  });
});

describe("step 0: DEF's form", () => {
  test("c111: hasDomainValues goes on the hooked sort T alone, never on the hookless KItem or S; no rewrite to wrap", () => {
    const form = formRewrites(binding, c111.def);
    if ("reason" in form) throw new Error(`refused: ${JSON.stringify(form)}`);
    expect(form.domainValues).toEqual([{ module: c111.module, sentence: 2, sort: "SortT" }]);
    expect(form.sides).toEqual([]);
    expect(formMetrics(form)).toEqual({
      "form-has-domain-values-added": 1, "form-rewrite-sides-wrapped": 0, "form-rewrite-sides-already-wrapped": 0,
      "form-rewrite-requires-moved-first": 0, "form-rewrite-requires-first": 0,
      "form-free-constructors-marked": form.marks.applied.length, "form-free-constructors-left": 0,
    });
    // The text run reads as a definition, and step 0 written again changes nothing more.
    const again = formRewrites(binding, form.text);
    if ("reason" in again) throw new Error(`refused: ${JSON.stringify(again)}`);
    expect(again.domainValues).toEqual([]);
    expect(again.text).toBe(form.text);
  });

  test("a \\rewrites off an axiom's spine stops step 0 with the binding's reason; the server is to be given DEF after 0a", () => {
    const def = fixture("rewrite-off-spine.kore");
    const refused = formRewrites(binding, def);
    if (!("reason" in refused)) throw new Error("step 0 rewrote a \\rewrites off the spine");
    expect(refused.reason).toContain("REWRITE-OFF-SPINE");
    expect(refused.reason.startsWith(`${ADAPTER_REFUSED} `)).toBe(true);
    expect(refused.text).toBe(JSON.parse(binding.addHasDomainValuesNative(def)).text);
  });

  test("step 0c: a marked symbol makes every answer on the text assume free-constructors, never the binding's own name", async () => {
    const form = formRewrites(binding, c1.def) as Form;
    expect(form.marks.hypothesis).not.toBeNull();
    expect(form.marks.applied.length).toBeGreaterThan(0);
    const { answer } = await replay("c1-t409-alone", c1.def, c1.pgm, c1.module, form);
    expect(answer.assumes).toEqual([FREE_CONSTRUCTORS]);
    expect(FREE_CONSTRUCTORS).not.toBe(form.marks.hypothesis);
    // Marked again, the text changes no more and takes the hypothesis no more.
    const again = formRewrites(binding, form.text) as Form;
    expect(again.marks.hypothesis).toBeNull();
    expect(again.text).toBe(form.text);
  });

  test("step 0c: c113's to-be-marked LblQ heads an \\equals operand, so the text is could-not-apply adapter-refused naming sentence 15", () => {
    const c113 = control("c113-t407-not-meet-closed", "C113-T407-NOT-MEET-CLOSED");
    const refused = formRewrites(binding, c113.def);
    if (!("reason" in refused)) throw new Error("step 0c marked c113");
    // The text the server is given: DEF after 0a and 0b, without 0c's hypothesis.
    expect(refused.text).toBe(JSON.parse(binding.wrapRewriteSidesNative(JSON.parse(binding.addHasDomainValuesNative(c113.def)).text)).text);
    expect(refused.reason.startsWith(`${ADAPTER_REFUSED} `)).toBe(true);
    expect(refused.reason).toContain("sentence 15");
    expect(refused.reason).toContain("LblQ");
  });

  test("step 0c's `left`: the symbols kept from the hypothesis, by their marks", () => {
    const c444 = control("c444-inj-ctor-apart", "C444-INJ-CTOR-APART");
    const form = formRewrites(binding, c444.def) as Form;
    expect(form.marks.left.map((l) => l.mark)).toContain("sortInjection");
    expect(formMetrics(form)["form-free-constructors-left"]).toBe(form.marks.left.length);
  });

  test("where step 0 stops, the backend is still asked to load DEF: its refusal is backend-refused with its words; its load leaves adapter-refused", async () => {
    const def = fixture("rewrite-off-spine.kore");
    const formRefused = formRewrites(binding, def) as FormRefusal;
    const leg = (opened: Opened) => {
      const backend = new Capturing(opened);
      return runLeg({ binding, object: binding.parseKoreDefinitionNative(def), module: "REWRITE-OFF-SPINE", pgm: "Lbla{}()", backend, koreK, formRefused }).then((answer) => ({ answer, calls: backend.calls }));
    };
    const refusedLoad = await leg({ refused: "the backend's words" });
    expect(refusedLoad.calls).toEqual(["open"]);
    expect(refusedLoad.answer.end).toBe("could-not-apply");
    if (refusedLoad.answer.end !== "could-not-apply") return;
    expect(refusedLoad.answer.class).toBe("backend-refused");
    expect(refusedLoad.answer.reason.startsWith(`${BACKEND_REFUSED} the backend's words (the server was given DEF ${formRefused.after}`)).toBe(true);
    expect(refusedLoad.answer.readings).toEqual([]);
    const loaded = await leg({ listening: true });
    expect(loaded.calls).toEqual(["open"]);
    expect(loaded.answer).toEqual({
      end: "could-not-apply", readings: [], class: "adapter-refused",
      reason: `${formRefused.reason} (the server loads DEF ${formRefused.after}: it is the adapter's rewrite that stops the run, not the backend)`,
    });
  });
});

describe("no answer of the program", () => {
  test.skipIf(!definitions.c100)("a solution with a successor (the search cut at depth 0) is exhausted", async () => {
    const { answer } = await replay("c100-search-depth-0", definitions.c100!, fixture("c100.init.kore"));
    expect(answer.end).toBe("exhausted");
    if (answer.end === "exhausted") expect(answer.reason).toContain('"depth-bound"');
    expect(answer.readings).toEqual([START_READING]);
  });

  test("a load refusal is could-not-apply backend-refused with the backend's message kept raw", async () => {
    const { answer } = await replay("t410", t410.def, t410.pgm, t410.module);
    const recorded = JSON.parse(fixture("t410.transcript.json"))[0].reply.refused;
    expect(answer).toEqual({ end: "could-not-apply", reason: `${BACKEND_REFUSED} ${recorded}`, readings: [], class: "backend-refused" });
  });

  test("every could-not-apply carries its prefix's word as class, and a reason with no prefix is the adapter's defect", () => {
    for (const p of REASON_PREFIXES) expect(reasonClass(`${p} x`)).toBe(p.slice(0, -1));
    expect(() => reasonClass("no prefix here")).toThrow();
  });

  test("c1-t409-alone: kore-exec's report of an internal error is could-not-apply, its stderr kept raw (scrubbed)", async () => {
    const form = formRewrites(binding, c1.def) as Form;
    const { answer } = await replay("c1-t409-alone", c1.def, c1.pgm, c1.module, form);
    const report = (JSON.parse(fixture("c1-t409-alone.transcript.json")) as Transcript).find((e) => e.call === "search")!.reply as SearchReply;
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([START_READING]);
    if (answer.end !== "could-not-apply") return;
    expect(answer.reason.startsWith(`backend-internal-error: kore-exec: ${report.stderr}`)).toBe(true);
    expect(answer.reason).toContain("form-has-domain-values-added");
    expect(report.stderr).not.toMatch(/\[\d+\]/);
  });

  test("c403: an empty search, the start stepping to one state the server finds stuck: the backend's replies disagree, could-not-apply backend-internal-error; any other reply from that state is no answer", async () => {
    const form = formRewrites(binding, c403.def) as Form;
    const { answer } = await replay("c403-undecided", c403.def, c403.pgm, c403.module, form);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([START_READING]);
    if (answer.end !== "could-not-apply") return;
    expect(answer.class).toBe("backend-internal-error");
    expect(answer.reason.startsWith(`${BACKEND_INTERNAL_ERROR} the backend's replies disagree on the end: `)).toBe(true);
    // The successor not stuck (cut again at depth 1): the empty result stays unexplained.
    const t = JSON.parse(fixture("c403-undecided.transcript.json")) as Transcript;
    (t[4].reply as RpcReply).result = { ...(t[4].reply as RpcReply).result, reason: "depth-bound", depth: 1 };
    const cut = await replayTranscript(t, c403.def, c403.pgm, c403.module, form).catch((e) => e);
    expect((cut as Failure).code).toBe(1);
  });

  test("c820: the server refusing its own backend's solution (Invalid params) is could-not-apply backend-internal-error; another RPC error on it is no answer", async () => {
    const form = formRewrites(binding, c820.def) as Form;
    const { answer } = await replay("c820-solution-invalid-params", c820.def, c820.pgm, c820.module, form);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([START_READING]);
    if (answer.end !== "could-not-apply") return;
    expect(answer.class).toBe("backend-internal-error");
    expect(answer.reason.startsWith(`${BACKEND_INTERNAL_ERROR} `)).toBe(true);
    expect(answer.reason).toContain(`{"code":${INVALID_PARAMS},"message":"Invalid params"}`);
    const t = JSON.parse(fixture("c820-solution-invalid-params.transcript.json")) as Transcript;
    (t[3].reply as RpcReply).error = { code: -32603, message: "Internal error" };
    const other = await replayTranscript(t, c820.def, c820.pgm, c820.module, form).catch((e) => e);
    expect((other as Failure).code).toBe(1);
  });

  test("c1511: the server's Runtime error on its own backend's solution is could-not-apply backend-internal-error, its code and message kept", async () => {
    const form = formRewrites(binding, c1511.def) as Form;
    const { answer } = await replay("c1511-solution-runtime-error", c1511.def, c1511.pgm, c1511.module, form);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([START_READING]);
    if (answer.end !== "could-not-apply") return;
    expect(answer.class).toBe("backend-internal-error");
    expect(answer.reason.startsWith(`${BACKEND_INTERNAL_ERROR} the server fails on solution `)).toBe(true);
    expect(answer.reason).toContain(`{"code":${KORE_RPC_RUNTIME_ERROR},"message":"Runtime error"}`);
    // The error's data, which names the work directory, is in no reason.
    expect(answer.reason).not.toContain("<workdir>");
  });

  test("the heap bound reached by the server is exhausted", async () => {
    const { answer } = await replay("t410-server-heap", t410.def, t410.pgm, t410.module);
    expect(answer.end).toBe("exhausted");
  });

  test.skipIf(!definitions.c100)("the heap bound reached by the search is exhausted", async () => {
    const { answer } = await replay("c100-search-heap", definitions.c100!, fixture("c100.init.kore"));
    expect(answer.end).toBe("exhausted");
  });
});

// Each fails the run (exit 1): no answer, so nothing host-dependent or unestablished is cached.
const failure = async (name: string, def: string, pgm: string): Promise<Failure> => {
  try {
    await replay(name, def, pgm);
  } catch (e) {
    if (e instanceof Failure) return e;
    throw e;
  }
  throw new Error(`${name} gave an answer`);
};

describe("no answer at all", () => {
  test.skipIf(!definitions.c100)("a clock stop of the search is no answer, never exhausted", async () => {
    expect((await failure("c100-search-clock-stop", definitions.c100!, fixture("c100.init.kore"))).code).toBe(1);
  });

  test.skipIf(!definitions.c100)("an empty search result is no answer, never done(.Set)", async () => {
    const e = await failure("c100-search-empty", definitions.c100!, fixture("c100.init.kore"));
    expect(e.code).toBe(1);
    expect(e.message).toContain("empty");
  });

  test("kore-exec exiting without its report of an internal error is no answer (exit 1)", () => {
    // c1-t409-alone's recorded report, then each mark of it missing or another exit.
    const report = (JSON.parse(fixture("c1-t409-alone.transcript.json")) as Transcript).find((e) => e.call === "search")!.reply as SearchReply;
    expect(internalError(report)).toBe(true);
    expect(internalError({ ...report, stderr: "" })).toBe(false);
    expect(internalError({ ...report, exit: 137 })).toBe(false);
    expect(internalError({ ...report, bugReport: false })).toBe(false);
    // c33's recorded report: the internal-error entry ErrorRewritesInstantiation.
    const c33 = (JSON.parse(fixture("c33-list-middle-frame.transcript.json")) as Transcript).find((e) => e.call === "search")!.reply as SearchReply;
    expect(internalError(c33)).toBe(true);
    // Another exception class (an I/O error of the host) with the bug-report line.
    expect(internalError({ ...report, stderr: "kore-exec: <workdir>/final.kore: openFile: resource exhausted (No space left on device)\nCreated bug report: kore-exec.tar.gz\n" })).toBe(false);
  });

  test("the scrub replaces the scratch directory and the log's pid prefix only", () => {
    expect(scrubLog("kore-exec: [19030] Error (ErrorException):\n  at /x/y/definition.kore\n[7] kept\n", "/x/y", "kore-exec"))
      .toBe("kore-exec: Error (ErrorException):\n  at <workdir>/definition.kore\n[7] kept\n");
  });

  test("a kill at the scope's MemoryMax fails the run; the GHC heap report is the heap bound", () => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-direct-test-"));
    try {
      fs.writeFileSync(path.join(dir, "server.events"), "low 0\nhigh 0\nmax 3\noom 1\noom_kill 1\n");
      expect(() => memoryHalt(dir, "server")).toThrow(Failure);
      fs.writeFileSync(path.join(dir, "exec.stderr"), "kore-exec: Error (ErrorException): heap overflow\n");
      expect(memoryHalt(dir, "exec")?.halt).toBe("heap");
      fs.writeFileSync(path.join(dir, "other.stderr"), "");
      expect(memoryHalt(dir, "other")).toBeNull();
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  test("the heap bound's report is looked for in the end of each log only (a window of 64 bytes here), at any size of the log before it", () => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-direct-test-"));
    try {
      const filler = "x".repeat(1000);
      fs.writeFileSync(path.join(dir, "late.stdout"), `${filler}\n`);
      fs.writeFileSync(path.join(dir, "late.stderr"), `${filler}\nkore-exec: Heap exhausted;\n`);
      expect(memoryHalt(dir, "late", 64)?.halt).toBe("heap");
      fs.writeFileSync(path.join(dir, "early.stderr"), `kore-exec: heap overflow\n${filler}\n`);
      expect(memoryHalt(dir, "early", 64)).toBeNull();
      expect(memoryHalt(dir, "early")?.halt).toBe("heap"); // within HALT_WINDOW_BYTES
      expect(tailOf(dir, "late.stderr", 27)).toBe("kore-exec: Heap exhausted;\n");
      expect(tailOf(dir, "late.stderr", 26)).toBe("ore-exec: Heap exhausted;\n");
      expect(tailOf(dir, "absent", 27)).toBe("");
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
});

test.skipIf(!definitions.c100)("a one-step search from a final returns the final, so it shows no absence of successors", () => {
  // kore-exec --searchType ONE --depth 1 from ok(1), which no rule rewrites: its one solution is ok(1).
  const solutions = JSON.parse(binding.searchSolutionsNative(binding.parseKoreNative(fixture("c100-one-step-search-from-final.kore")).json, "X"));
  expect(solutions.length).toBe(1);
  const asKoreK = (text: string) => koreK().parseProgram(text, "KorePattern").json;
  const solution = binding.printKoreNative(JSON.stringify(solutions[0].configuration));
  expect(binding.kastFirstDifferenceNative(asKoreK(solution), asKoreK(fixture("c100.final.kore")))).toBeNull();
});

// The adapter as kink runs it, on requests no reference run answers.
const adapter = path.join(here, "reference-k-direct.mts");
const request = (protocol: string, def: string, pgm: string, module: string) =>
  JSON.stringify({ protocol, inputs: { DEF: { $text: def }, PGM: { $text: pgm }, MODULE: { $text: module } } });
const run = (stdin: string, env: Record<string, string | undefined> = {}) =>
  spawnSync("bun", [adapter], { cwd: native, input: stdin, encoding: "utf8", env: { ...process.env, ...env } });

describe("the request", () => {
  test("another protocol exits 2", () => {
    const r = run(request("kink-implementation/5", "nowhere.kore", t410.pgm, t410.module));
    expect(r.status).toBe(2);
    expect(r.stdout).toBe("");
  });

  test("a DEF that does not read as a KORE definition is could-not-apply, resting on no start", () => {
    const r = run(request("kink-implementation/6", "no-such-definition.kore", t410.pgm, t410.module));
    expect(r.status).toBe(0);
    const answer = JSON.parse(r.stdout);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([]);
    expect(answer.reason.startsWith(`${ADAPTER_REFUSED} `)).toBe(true);
  });

  // No answer is read from k-rust's validity() (header, "A text k-rust finds invalid"). A DEF it
  // finds invalid (n21, n22, n26, n31) reaches the backend's load like any text: where step 0
  // stops on it, the server is given DEF after the rewrites before the refused one; where it does
  // not, DEF as step 0 rewrote it. The backend's refusal is the answer, backend-refused with its
  // words (here a capturing backend's).
  const corpus = path.resolve(native, "..");
  const program = (dir: string, module: string) => {
    const at = path.join(corpus, dir), id = path.basename(dir);
    return { def: fs.readFileSync(path.join(at, `${id}.kore`), "utf8"), pgm: fs.readFileSync(path.join(at, "start.kore"), "utf8"), module };
  };
  const legOf = (p: { def: string; pgm: string; module: string }, opened: Opened) => {
    const rewritten = formRewrites(binding, p.def);
    const backend = new Capturing(opened);
    const answer = runLeg({
      binding, object: binding.parseKoreDefinitionNative(p.def), module: p.module, pgm: p.pgm, backend, koreK,
      ...("reason" in rewritten ? { formRefused: rewritten } : { form: rewritten }),
    });
    return answer.then((a) => ({ answer: a, calls: backend.calls, rewritten }));
  };
  const words = "kore-rpc: the backend's own words";
  for (const [dir, module] of [
    ["malformed/n21-connective-operand", "N21-CONNECTIVE-OPERAND"],
    ["malformed/n22-ill-unimported", "N22-ILL-UNIMPORTED"],
    ["malformed/n26-sortvar-repeated", "N26-SORTVAR-REPEATED"],
    ["malformed/n31-symbol-out-of-scope", "N31-SYMBOL-OUT-OF-SCOPE"],
  ] as const) {
    test(`${path.basename(dir)}: invalid by k-rust, yet given to the backend's load; its refusal is backend-refused with its words`, async () => {
      const p = program(dir, module);
      const object = binding.parseKoreDefinitionNative(p.def) as unknown as { validity(): string | null };
      expect(object.validity()).not.toBeNull();
      const { answer, calls } = await legOf(p, { refused: words });
      expect(calls).toEqual(["open"]);
      expect(answer.end).toBe("could-not-apply");
      if (answer.end !== "could-not-apply") return;
      expect(answer.class).toBe("backend-refused");
      expect(answer.reason.startsWith(`${BACKEND_REFUSED} ${words}`)).toBe(true);
      expect(answer.readings).toEqual([]);
    });
  }

  // The same two answers over the backend's own replies, recorded live (kore-rpc, binding of main's
  // crates/k-rust-napi, 2026-11-30): n21's DEF after 0a and 0b, which the server refuses to load
  // (an ill-sorted \equals, ErrorVerify); c113's, which it loads.
  for (const [name, dir, module, cls] of [
    ["n21-load-refused", "malformed/n21-connective-operand", "N21-CONNECTIVE-OPERAND", "backend-refused"],
    ["c113-load", "native/controls/c113-t407-not-meet-closed", "C113-T407-NOT-MEET-CLOSED", "adapter-refused"],
  ] as const) {
    test(`${name}, recorded live: step 0 stops, the server is given DEF after 0a and 0b, and the answer is ${cls}`, async () => {
      const p = program(dir, module);
      const formRefused = formRewrites(binding, p.def) as FormRefusal;
      expect(formRefused.reason).toBeDefined();
      const transcript = JSON.parse(fixture(`${name}.transcript.json`)) as Transcript;
      const backend = new Replay(transcript);
      const answer = await runLeg({ binding, object: binding.parseKoreDefinitionNative(p.def), module, pgm: p.pgm, backend, koreK, formRefused });
      backend.done();
      expect(answer.end).toBe("could-not-apply");
      if (answer.end !== "could-not-apply") return;
      expect(answer.class).toBe(cls);
      const opened = transcript[0].reply as Opened;
      if ("refused" in opened) expect(answer.reason.startsWith(`${BACKEND_REFUSED} ${opened.refused}`)).toBe(true);
      else expect(answer.reason.startsWith(formRefused.reason)).toBe(true);
    });
  }

  test("n21: where the server loads the DEF step 0 stopped on, the answer is the adapter's, adapter-refused, saying so", async () => {
    const { answer, calls, rewritten } = await legOf(program("malformed/n21-connective-operand", "N21-CONNECTIVE-OPERAND"), { listening: true });
    expect(calls).toEqual(["open"]);
    if (!("reason" in rewritten)) throw new Error("step 0 rewrote n21");
    expect(answer).toEqual({
      end: "could-not-apply", readings: [], class: "adapter-refused",
      reason: `${rewritten.reason} (the server loads DEF ${rewritten.after}: it is the adapter's rewrite that stops the run, not the backend)`,
    });
  });

  // Where the adapter can form no request, it says so, adapter-refused: a MODULE DEF does not
  // declare exactly once is answered before any backend is asked, and before any reference tool is
  // resolved (K_KOMPILE pointed nowhere); a PGM that does not read against MODULE, once the server
  // has loaded DEF.
  for (const [dir, module, says] of [
    ["native/controls/c82-mainmod-t462-module-absent", "T462-NO-SUCH-MODULE", "DEF declares no module T462-NO-SUCH-MODULE, "],
    ["malformed/n23-dup-module", "N23-DUP-MODULE", "DEF declares the module N23-DUP-MODULE 2 times, "],
  ] as const) {
    test(`${path.basename(dir)}: MODULE names no one theory of DEF, so no request is formed: adapter-refused, no backend asked`, async () => {
      const p = program(dir, module);
      const { answer, calls } = await legOf(p, { refused: words });
      expect(calls).toEqual([]);
      expect(Object.keys(answer).sort()).toEqual(["class", "end", "readings", "reason"]);
      expect(answer.end).toBe("could-not-apply");
      if (answer.end !== "could-not-apply") return;
      expect(answer.class).toBe("adapter-refused");
      expect(answer.readings).toEqual([]);
      expect(answer.reason.startsWith(`${ADAPTER_REFUSED} ${says}`)).toBe(true);
      const r = run(request("kink-implementation/6", p.def, p.pgm, p.module), { K_KOMPILE: "/nonexistent/kompile" });
      expect(r.status).toBe(0);
      expect(JSON.parse(r.stdout)).toEqual(answer);
    });
  }

  test("t463-start-not-valid-pattern: PGM does not read against MODULE, so, the server having loaded DEF, no simplify is asked: adapter-refused", async () => {
    const { answer, calls } = await legOf(program("texts/t463-start-not-valid-pattern", "T463-START-NOT-VALID-PATTERN"), { listening: true });
    expect(calls).toEqual(["open"]);
    expect(answer.end).toBe("could-not-apply");
    if (answer.end !== "could-not-apply") return;
    expect(answer.class).toBe("adapter-refused");
    expect(answer.reason.startsWith(`${ADAPTER_REFUSED} PGM does not read against module T463-START-NOT-VALID-PATTERN of DEF: `)).toBe(true);
  });

  test("a MODULE declared once forms a request: c111, c182, rewrite-off-spine", () => {
    for (const p of [c111, c182, { def: fixture("rewrite-off-spine.kore"), module: "REWRITE-OFF-SPINE" }]) {
      expect(moduleRefusal(binding.parseKoreDefinitionNative(p.def), p.module)).toBeNull();
    }
  });

  // The pinned K's bin directory, where this host has it (reference-k.pin `store`).
  const pinnedBin = path.join((Bun.TOML.parse(fs.readFileSync(path.join(native, "reference-k.pin"), "utf8")) as { store: string }).store, "bin");
  test.skipIf(!fs.existsSync(path.join(pinnedBin, "kore-rpc-booster")))("a K_KORE_RPC that is not the pin's kore-rpc exits 2, even the pin's booster", () => {
    const r = run(request("kink-implementation/6", t410.def, t410.pgm, t410.module), {
      K_KOMPILE: path.join(pinnedBin, "kompile"), K_KORE_RPC: path.join(pinnedBin, "kore-rpc-booster"),
    });
    expect(r.status).toBe(2);
    expect(r.stdout).toBe("");
    expect(r.stderr).toContain("K_KORE_RPC");
  });
});

test.skipIf(process.env.REFERENCE_K_DIRECT_LIVE !== "1" || !definitions.c100)("live: c100 end to end on the reference", async () => {
  const row = index.entry.find((e) => e.id === CASES.c100)!;
  const def = path.join(process.env.KK_KOMPILED_ROOT!, index.pin, row.key, "definition.kore");
  const r = run(request("kink-implementation/6", fs.readFileSync(def, "utf8"), fixture("c100.init.kore"), "CASE"));
  expect(r.status).toBe(0);
  const answer = JSON.parse(r.stdout) as Answer;
  expect(sameCell(cell(answer), doneOf(definitions.c100!, "c100.init.kore", "c100.final.kore"))).toBe(true);
}, 300000);

describe("memoized calls", () => {
  test("the server's and each search's sessions name the host's guard and stack limit, so a record made under one is never served under another", async () => {
    const sessions: string[] = [];
    const calls = { call: async (session: string) => (sessions.push(session), { listening: true }) } as unknown as Calls;
    const unused = () => { throw new Error("no call is made live"); };
    for (const limits of [{ guard: "systemd-scope", stack: "8192" }, { guard: "rlimit-as", stack: "8192" }, { guard: "systemd-scope", stack: "unlimited" }] as const) {
      const memo = new MemoBackend(calls, unused, "d".repeat(64), "M", limits);
      await memo.open();
      await memo.search("start", "pattern");
    }
    expect(JSON.parse(sessions[0])).toEqual({ backend: "kore-rpc", module: "M", definition_sha256: "d".repeat(64), guard: "systemd-scope", stack: "8192" });
    expect(JSON.parse(sessions[1])).toMatchObject({ backend: "kore-exec", guard: "systemd-scope", stack: "8192" });
    expect(new Set(sessions).size).toBe(6);
  });

  // The live backend under the real guard, its tools stub scripts: one exits with a status of its
  // own and a message, the others end themselves by a signal. Each call goes through Calls with kink
  // answering `run`, so what the adapter states to kink is checked, not only the backend's return.
  describe("a death by a signal is the host's: the call fails and states no reply", () => {
    const made = (dir: string, name: string, body: string) => {
      const file = path.join(dir, name);
      fs.writeFileSync(file, `#!/usr/bin/env bash\n${body}\n`);
      fs.chmodSync(file, 0o755);
      return file;
    };
    // The lines the adapter states to kink while `send` is made live, and what it threw.
    const stated = async (send: () => Promise<unknown>) => {
      const said: string[] = [];
      const write = process.stdout.write;
      process.stdout.write = ((chunk: string) => (said.push(String(chunk)), true)) as typeof process.stdout.write;
      let thrown: unknown = null;
      let reply: unknown = null;
      try {
        const lines = { next: async () => JSON.stringify({ run: true }) } as unknown as Lines;
        reply = await new Calls(lines).call("session", "request", send);
      } catch (e) {
        thrown = e;
      } finally {
        process.stdout.write = write;
      }
      return { kinds: said.map((l) => Object.keys(JSON.parse(l))), reply, thrown };
    };

    test("the server's exit with its own status before it listens is its refusal, recorded; its death by SIGKILL or SIGSEGV is no reply, the failure naming the signal", async () => {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-direct-signal-"));
      try {
        const refusing = made(dir, "refusing", 'echo "kore-rpc: Error (ErrorVerify): no such module" >&2; exit 1');
        fs.mkdirSync(path.join(dir, "refused"));
        const refused = new LiveBackend({ rpc: refusing, exec: refusing }, path.join(dir, "refused"), "definition.kore", "M");
        const asked = await stated(() => refused.open());
        expect(asked.thrown).toBeNull();
        expect(asked.reply).toEqual({ refused: "kore-rpc: Error (ErrorVerify): no such module\n" });
        expect(asked.kinds).toEqual([["call"], ["raw"]]);
        for (const signal of ["KILL", "SEGV"]) {
          const dying = made(dir, `dying-${signal}`, `ulimit -c 0; echo "loading" >&2; kill -${signal} $$`);
          fs.mkdirSync(path.join(dir, signal));
          const live = new LiveBackend({ rpc: dying, exec: dying }, path.join(dir, signal), "definition.kore", "M");
          const died = await stated(() => live.open());
          expect(died.thrown).toBeInstanceOf(Failure);
          expect((died.thrown as Failure).code).toBe(1);
          expect((died.thrown as Failure).message).toContain(`died by SIG${signal}`);
          expect(died.kinds).toEqual([["call"]]);
          await live.close();
        }
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }, 60000);

    test("kore-exec's exit with its own status is its reply, recorded; its death by SIGKILL is no reply", async () => {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-direct-signal-"));
      try {
        const exiting = made(dir, "exiting", 'echo "kore-exec: Error" >&2; exit 1');
        fs.mkdirSync(path.join(dir, "exited"));
        const exited = new LiveBackend({ rpc: exiting, exec: exiting }, path.join(dir, "exited"), "definition.kore", "M");
        const asked = await stated(() => exited.search("start", "pattern"));
        expect(asked.thrown).toBeNull();
        expect(asked.reply).toMatchObject({ exit: 1, output: null, stderr: "kore-exec: Error\n" });
        expect(asked.kinds).toEqual([["call"], ["raw"]]);
        const dying = made(dir, "dying", "ulimit -c 0; kill -KILL $$");
        fs.mkdirSync(path.join(dir, "killed"));
        const killed = new LiveBackend({ rpc: dying, exec: dying }, path.join(dir, "killed"), "definition.kore", "M");
        const died = await stated(() => killed.search("start", "pattern"));
        expect(died.thrown).toBeInstanceOf(Failure);
        expect((died.thrown as Failure).message).toContain("died by SIGKILL");
        expect(died.kinds).toEqual([["call"]]);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }, 60000);

    // READ_BOUND_BYTES, here a bound of 100 bytes (the constructor's readBound): kore-exec writes a
    // final.kore of 101 bytes, then one of 100. Only sizes are judged; the bytes are no KORE.
    test("a final.kore above the adapter's read bound fails the search with no record, naming its size; one at the bound reads as before", async () => {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-direct-read-bound-"));
      try {
        for (const [what, size] of [["over", 101], ["under", 100]] as const) {
          const exec = made(dir, `exec-${what}`, `printf '%0${size}d' 0 > final.kore; exit 0`);
          fs.mkdirSync(path.join(dir, what));
          const live = new LiveBackend({ rpc: exec, exec }, path.join(dir, what), "definition.kore", "M", DEPTH, 100);
          const asked = await stated(() => live.search("start", "pattern"));
          if (what === "over") {
            expect(asked.thrown).toBeInstanceOf(Failure);
            expect((asked.thrown as Failure).code).toBe(1);
            expect((asked.thrown as Failure).message).toContain("final.kore 101 bytes exceeds the adapter's read bound 100");
            expect(asked.kinds).toEqual([["call"]]);
          } else {
            expect(asked.thrown).toBeNull();
            expect(asked.reply).toMatchObject({ exit: 0, output: "0".repeat(100), stderr: "" });
            expect(asked.kinds).toEqual([["call"], ["raw"]]);
          }
        }
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }, 60000);

    test("a status is a signal's only where it is 128 plus a signal's number: GHC's 251 at the heap bound and the ordinary statuses are not", () => {
      expect(signalOf(137)).toBe("SIGKILL");
      expect(signalOf(139)).toBe("SIGSEGV");
      expect(signalOf(134)).toBe("SIGABRT");
      expect(signalOf(143)).toBe("SIGTERM");
      for (const status of [0, 1, 2, 124, 127, 128, 251, 255]) expect(signalOf(status)).toBeNull();
    });
  });
});
