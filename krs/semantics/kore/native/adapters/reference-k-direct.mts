// reference-k-direct: the leg "reference K, run directly" (GOAL-DAG L2): a case's kompiled KORE
// definition run by the reference Haskell backend (reference-k.pin) from the reference's own
// initialization of the case's start, with no kore.k in between, and its answer written in kore.k's
// vocabulary so that kink compares it with every other leg.
//
//   bun adapters/reference-k-direct.mts      (kink runs it in native/, one request on stdin)
//
// kink-implementation/6, `given = "inputs"`: the request's `inputs` are DEF, PGM and MODULE, each
// `{"$text": ..}`:
//   DEF     the case's kompiled definition.kore, as text (the program document binds it with
//           `$file`, as every native implementation reads it). The adapter writes it to a file of
//           its temporary directory for the reference tools. Nothing here checks which text it is:
//           the program document's manifest does (L2-DESIGN, "Hold check"). Its sha256 is recorded
//           as the identity of the text that ran (evidence, below). A DEF the binding cannot read
//           as a KORE definition is could-not-apply.
//   PGM     the init application, `LblinitGeneratedTopCell{}(..)` over the case's $PGM map, as
//           reference krun prints it at --depth 0.
//   MODULE  the module whose theory runs (CASE).
//
// The run (L2-DESIGN, "Rulings (a8, 2026-11-26)" and "Hold check"):
//   1. PGM is read by the binding (parseKoreNative) and against DEF's MODULE (patternViolation);
//      one that does not read is no request this leg can apply (could-not-apply).
//   2. The start: the reference RPC server, kore-rpc-booster over DEF and MODULE, `simplify` on
//      PGM. Where its result still applies PGM's head symbol (the init function: simplify left the
//      init application unevaluated), `execute` at max-depth 0 on PGM instead. The start must read
//      against MODULE (condition 1 of a8's Q2 ruling), or the case is could-not-apply. Which of the
//      two gave it is recorded with both terms (evidence, below): the start is a premise of the
//      run, "start = the reference's initialization of PGM", resting on the reference alone.
//   3. A FINAL search from the start by kore-exec over DEF and MODULE, at DEPTH steps, for
//      `\and{S}(X:S, \top{S}())`, S the start's sort (kore-exec reads a search pattern only as a
//      conjunction, GlobalMain.hs mainParseSearchPattern). Its result is read by the binding
//      (searchSolutionsNative): a solution under a predicate is a constrained final that `done`
//      cannot hold as a configuration, and fails the run (exit 1) rather than being dropped.
//   4. No-successor check. A FINAL search's depth bound is silent: kore-exec's pickFinal takes every
//      node of out-degree 0, and a node cut at the bound is one, so a cut leaf comes back as a
//      solution with no warning. So each solution is given to the server's `execute` at
//      max-depth 1, and it is a final only where the answer is `stuck` at depth 0: no rewrite
//      applies to it. booster re-confirms a `stuck` with the kore backend, the engine that ran the
//      search (`--fallback-on` below names Stuck explicitly). Any other answer (`depth-bound`,
//      `branching`, ...) means the search was cut there, and the case is `exhausted`.
//      A one-step search (kore-exec --searchType ONE) cannot make this check: kore-exec gives a
//      state no rule rewrites a child, its Remaining node, which is the state itself, so a
//      one-step search from a final returns the final, never \bottom (fixture
//      one-step-search-from-final, c100's ok(1)), and a rule `P => P` would give the same.
//   5. The finals, each read and printed through the binding, become the answer cell
//      `done(SetItem(p1) ..)` (finals-answer.mts, the vocabulary every finals leg shares): each is
//      first read against MODULE at the start's sort (patternViolation), and only then is the end
//      taken to its normal form (normalizeEnd, ../../SCHEMA.md 2.3 CONDNF) and its shape checked.
//      A final that fails either is a defect of the run, no final of the text (exit 1).
//
// The answer:
//   finals F1..Fn        {"end": "final", "cells": {"answer": done(..)}, "readings": []};
//   could-not-apply      {"end": "could-not-apply", "reason": ..}: the server refused to load
//                        DEF (it exited before it listened, with no memory bound reached), an RPC
//                        error on PGM, or a PGM or start that does not read against MODULE. The
//                        backend's own message is the reason, kept raw: never read for meaning,
//                        because only reading it could tell a refusal of an invalid text from
//                        one of a form the backend does not take, and that would be a reading
//                        of this adapter's own. could-not-apply splits nothing (landing 7);
//   exhausted            {"end": "exhausted", "reason": ..}: a solution with a successor (the
//                        search's DEPTH cut it), or the GHC heap bound (below): only bounds the
//                        definition and the adapter's fixed limits decide, so the answer is a
//                        function of the request and the build and may be cached.
// `readings`: every answer that rests on the start lists START_READING,
// `kk:t439-kompiled-start#initializer-value`: on a kompiled case the start is the value of the
// top cell's initializer with the counter at 0, which is that reading of t439 (an input-level
// hypothesis, kink-flow README "readings"). That is each answer given once the start is built:
// final, exhausted, and could-not-apply of a start that does not read. An answer given before
// there is a start (a DEF or PGM that does not read, a load refusal, the server's heap bound while
// loading, an init application the reference leaves unevaluated) rests on no start and lists `[]`.
// The backend is given no reading of an open parameter.
//
// A run that gives no answer exits 1 with its reason on stderr, which kink reports as a failed run:
// kore-exec exiting nonzero or outliving LIFETIME_S, an empty search result, a kill at the scope's
// MemoryMax, an RPC error on a solution, the server ending during a request,
// a constrained solution, a final that does not read against MODULE at the start's sort or whose
// end's normal form has no end's shape, a final kore.k's grammar does not read. A malformed request, or a request
// of another protocol, exits 2; so does a K that is not the pin's.
//
// Memory, as scripts/reference-memory-guard.sh bounds a reference job: each reference process (the
// server, each kore-exec) in its own `systemd-run --user --scope` with MemoryMax 16G and no swap,
// judged by the scope's own memory.events (an oom_kill count above 0, read inside the scope before
// it ends: OOMPolicy=continue), or, with no user manager, under an RLIMIT_AS of 24 GiB; under nice
// 19; GHCRTS `-N1 -M8G`, the GHC heap reporting `heap overflow` or `Heap exhausted` past it. The
// heap bound is `exhausted`. A kill at the scope's MemoryMax is a failed run (exit 1): what reaches
// it depends on the host's accounting, so it is no answer to cache. An exit status alone is never
// read as a bound.
//
// The adapter has no clock that answers: a stop by the clock is kink's `time_ms`, which gives no
// answer. So that no reference process outlives a kill of the adapter (each runs in a scope of its
// own), each runs under `timeout` at LIFETIME_S; a process ended there gives no answer either.
//
// The reference tools resolve as the RPC gate's do (scripts/reference-rpc-differential.sh): from
// `dirname "$K_KOMPILE"`, else `command -v kompile`, with K_KORE_RPC and K_KORE_EXEC overriding
// kore-rpc-booster and kore-exec. Each must be the pin's (reference-k.pin `store`), and K_KORE_RPC
// must be the booster (its --help offers --no-smt), or the request exits 2. None found, the pin's K
// absent, DEF absent, or KORE_K_BINDING / KORE_K_KRUST_DEFINITION unset: {"end": "unavailable"}.
//
// Evidence: with REFERENCE_K_DIRECT_EVIDENCE=FILE, one JSON line per run is appended to FILE: the
// premise (`definition_sha256`, of DEF's bytes; `init` and `start`, each `{text, sha256}`, the text
// the binding's canonical KORE print of the term and the sha256 of that text's UTF-8 bytes;
// `start_by`, "simplify" or "execute"), the guard, and the end. It is never part of the answer.
// With REFERENCE_K_DIRECT_RECORD=FILE the run's backend transcript (every request's reply, as the
// backend gave it) is written to FILE: the fixtures of reference-k-direct.test.mts are such files.
//
// No KORE or K is read, composed or compared here as text: the binding reads and prints every
// term. The one term built here is the search pattern, as KORE JSON (the binding has no pattern
// constructor), and the binding prints it.

import { createRequire } from "node:module";
import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as net from "node:net";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { doneAnswer, FinalUnread, type FinalsBinding, type KoreKDefinition } from "./finals-answer.mts";

const PROTOCOL = "kink-implementation/6";
const VARIABLES = ["DEF", "PGM", "MODULE"] as const;
export const DEPTH = 100000; // FLOW.toml's [budget] max_depth: the search's step bound
const LIFETIME_S = 300; // each reference process's lifetime, the proposed row's time_ms; never an answer
const SEARCH_VARIABLE = "X";
const GHCRTS = "-N1 -M8G";
const SCOPE_MEMORY_MAX = "16G";
const FALLBACK_VIRTUAL_KIB = 25165824;
const FALLBACK_ON = "Branching,Stuck,Aborted"; // booster's halts re-run by the kore backend
const PORT_WAIT_MS = 120000;

const native = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const repository = path.resolve(native, "../../../..");

// ---------------------------------------------------------------------------------------------
// The binding's surface this adapter uses.

export interface ObjectDefinition {
  patternViolation(module: string, patternJson: string, expectedSortJson?: string): string;
  normalizeEnd(sortJson: string, finalsJson: string[]): string[];
}

export interface Binding extends FinalsBinding {
  parseKoreNative(source: string): { text: string; json: string };
  parseKoreDefinitionNative(source: string): ObjectDefinition;
  openRunnableDefinitionNative(directory: string): KoreKDefinition;
  appliedSymbolsNative(patternJson: string): string[];
  searchSolutionsNative(resultJson: string, variable: string): string;
}

// ---------------------------------------------------------------------------------------------
// The backend: what the reference was asked and what it gave. The live backend is the server and
// kore-exec; a recorded one replays a transcript.

// The GHC heap bound, reached by a reference process.
export type Halt = { halt: "heap"; detail: string };
// A JSON-RPC reply, `result` or `error`, as the server sent it.
export type RpcReply = { result?: any; error?: any };
export type SearchReply = { exit: number; output: string | null; stderr: string };
export type Opened = { listening: true } | { refused: string } | Halt;

export interface Backend {
  open(): Promise<Opened>;
  simplify(stateJson: string): Promise<RpcReply | Halt>;
  execute(stateJson: string, maxDepth: number): Promise<RpcReply | Halt>;
  search(startKore: string, patternKore: string): Promise<SearchReply | Halt>;
  close(): Promise<void>;
}

// Only the heap bound is a halt; any other reply is read as the backend's own.
const isHalt = (x: unknown): x is Halt => typeof x === "object" && x !== null && (x as { halt?: unknown }).halt === "heap";

export class Failure extends Error {
  constructor(readonly code: number, message: string) {
    super(message);
  }
}
export function fail(code: number, message: string): never {
  throw new Failure(code, message);
}

export type Answer =
  | { end: "final"; cells: { answer: string }; readings: string[] }
  | { end: "could-not-apply" | "exhausted" | "unavailable"; reason: string; readings: string[] };

export interface Premise {
  init: { text: string; sha256: string };
  start: { text: string; sha256: string };
  start_by: "simplify" | "execute";
}

const sha256 = (bytes: string | Buffer) => createHash("sha256").update(bytes).digest("hex");
const term = (text: string) => ({ text, sha256: sha256(Buffer.from(text, "utf8")) });
const couldNotApply = (reason: string): Answer => ({ end: "could-not-apply", reason, readings: [] });
const exhausted = (reason: string): Answer => ({ end: "exhausted", reason, readings: [] });
const haltAnswer = (h: Halt, during: string): Answer => exhausted(`${during}: ${h.detail}`);
// A KORE JSON v1 document of a term the server holds as `{format, version, term}`.
const documentOf = (doc: unknown) => JSON.stringify(doc);

// ---------------------------------------------------------------------------------------------
// The leg's logic, over any backend.

export interface Run {
  binding: Binding;
  object: ObjectDefinition; // DEF read by the binding
  module: string;
  pgm: string;
  koreK: () => KoreKDefinition;
  backend: Backend;
  premise?: (p: Premise) => void;
}

// The head symbol of PGM, and whether PGM reads against MODULE.
type Init = { json: string; text: string; head: string };

function readInit(r: Run): Init | Answer {
  let init: { text: string; json: string };
  try {
    init = r.binding.parseKoreNative(r.pgm);
  } catch (e) {
    fail(2, `the request's PGM is no KORE pattern: ${e instanceof Error ? e.message : e}`);
  }
  const root = JSON.parse(init.json).term as { tag?: unknown; name?: unknown };
  if (root.tag !== "App" || typeof root.name !== "string") fail(2, "the request's PGM is no application (the init application)");
  const reading = readAgainst(r, init.json, "PGM");
  if (reading.answer) return reading.answer;
  return { json: init.json, text: init.text, head: root.name };
}

// A pattern read against MODULE: its sort, or the could-not-apply answer where it does not read.
function readAgainst(r: Run, json: string, what: string): { sort?: unknown; answer?: Answer } {
  let reading: { sort: unknown; violation: unknown };
  try {
    reading = JSON.parse(r.object.patternViolation(r.module, json));
  } catch (e) {
    return { answer: couldNotApply(`${what} cannot be read against module ${r.module} of DEF: ${e instanceof Error ? e.message : e}`) };
  }
  if (reading.violation !== null) {
    return { answer: couldNotApply(`${what} does not read against module ${r.module} of DEF: ${JSON.stringify(reading.violation)}`) };
  }
  return { sort: reading.sort };
}

// The start (step 2): simplify, else execute at max-depth 0.
async function start(r: Run, init: { json: string; head: string }): Promise<{ json: string; by: "simplify" | "execute" } | Answer> {
  const simplified = await r.backend.simplify(init.json);
  if (isHalt(simplified)) return haltAnswer(simplified, "the reference's simplify of PGM");
  if (simplified.error !== undefined) return couldNotApply(`the reference's simplify of PGM: ${JSON.stringify(simplified.error)}`);
  const state = documentOf(simplified.result?.state);
  if (!r.binding.appliedSymbolsNative(state).includes(init.head)) return { json: state, by: "simplify" };
  const executed = await r.backend.execute(init.json, 0);
  if (isHalt(executed)) return haltAnswer(executed, "the reference's execute of PGM at max-depth 0");
  if (executed.error !== undefined) return couldNotApply(`the reference's execute of PGM at max-depth 0: ${JSON.stringify(executed.error)}`);
  const result = executed.result ?? {};
  if (!["depth-bound", "stuck"].includes(result.reason) || result.depth !== 0 || result.state?.predicate != null || result.state?.substitution != null) {
    return couldNotApply(
      `the reference's execute of PGM at max-depth 0 gives no unconstrained state at depth 0: ` +
        JSON.stringify({ reason: result.reason, depth: result.depth, predicate: result.state?.predicate != null, substitution: result.state?.substitution != null }),
    );
  }
  const executedState = documentOf(result.state.term);
  if (r.binding.appliedSymbolsNative(executedState).includes(init.head)) {
    return couldNotApply(`the reference leaves the init application ${init.head} unevaluated under simplify and under execute at max-depth 0`);
  }
  return { json: executedState, by: "execute" };
}

export const START_READING = "kk:t439-kompiled-start#initializer-value";

const onStart = (a: Answer): Answer => (a.end === "unavailable" ? a : { ...a, readings: [START_READING] });

export async function runLeg(r: Run): Promise<Answer> {
  const init = readInit(r);
  if ("end" in init) return init;
  const opened = await r.backend.open();
  if (isHalt(opened)) return haltAnswer(opened, "the reference server, loading DEF");
  if ("refused" in opened) return couldNotApply(opened.refused);
  const begun = await start(r, init);
  if ("end" in begun) return begun;
  return onStart(await fromStart(r, init, begun));
}

// Steps 3 to 5, from a built start: every answer here rests on it (START_READING).
async function fromStart(r: Run, init: Init, begun: { json: string; by: "simplify" | "execute" }): Promise<Answer> {
  const startReading = readAgainst(r, begun.json, "the reference's start");
  if (startReading.answer) return startReading.answer;
  if (startReading.sort === null || startReading.sort === undefined) fail(1, "the reference's start has no sort the binding can know");
  const startText = r.binding.printKoreNative(begun.json);
  r.premise?.({ init: term(init.text), start: term(startText), start_by: begun.by });

  // Step 3: \and{S}(X:S, \top{S}()), built as KORE JSON and printed by the binding.
  const sort = startReading.sort;
  const pattern = r.binding.printKoreNative(JSON.stringify({
    format: "KORE", version: 1,
    term: { tag: "And", sort, patterns: [{ tag: "EVar", name: SEARCH_VARIABLE, sort }, { tag: "Top", sort }] },
  }));
  const searched = await r.backend.search(startText, pattern);
  if (isHalt(searched)) return haltAnswer(searched, `kore-exec's FINAL search at depth ${DEPTH}`);
  if (searched.exit !== 0 || searched.output === null) fail(1, `kore-exec's search exited ${searched.exit}:\n${String(searched.stderr ?? "").slice(-4000)}`);
  let solutions: { configuration: unknown; predicate: unknown }[];
  try {
    solutions = JSON.parse(r.binding.searchSolutionsNative(r.binding.parseKoreNative(searched.output).json, SEARCH_VARIABLE));
  } catch (e) {
    fail(1, `kore-exec's search result does not read as solutions for ${SEARCH_VARIABLE}: ${e instanceof Error ? e.message : e}`);
  }
  // No solution would say the start has no final state at all; nothing here establishes that
  // claim (a ground start has at least itself as a leaf of the search), so it is no answer.
  if (solutions.length === 0) fail(1, "kore-exec's FINAL search result is empty (\\bottom): no final state is no claim this leg can state");
  solutions.forEach((s, i) => {
    if (s.predicate !== null) fail(1, `kore-exec's solution ${i} is constrained (a predicate), which done(..) cannot hold as a configuration`);
  });

  // Step 4: each solution has no successor.
  const finals: { json: string }[] = [];
  for (const [i, s] of solutions.entries()) {
    const json = JSON.stringify(s.configuration);
    const next = await r.backend.execute(json, 1);
    if (isHalt(next)) return haltAnswer(next, `the reference's execute of solution ${i} at max-depth 1`);
    if (next.error !== undefined) fail(1, `the reference's execute of solution ${i} at max-depth 1: ${JSON.stringify(next.error)}`);
    const { reason, depth } = next.result ?? {};
    if (reason !== "stuck" || depth !== 0) {
      return exhausted(
        `solution ${i} of the FINAL search at depth ${DEPTH} is no final: execute at max-depth 1 from it answers ${JSON.stringify(reason)} at depth ${JSON.stringify(depth)}, so the search's depth bound cut it`,
      );
    }
    finals.push({ json });
  }

  // Step 5: the finals read against MODULE at the start's sort, then the end's normal form.
  try {
    const done = doneAnswer(r.binding, r.koreK(), r.object, { module: r.module, sort: JSON.stringify(sort) }, finals);
    return { end: "final", cells: { answer: done.text }, readings: [] };
  } catch (e) {
    if (e instanceof FinalUnread) fail(1, e.message);
    throw e;
  }
}

// ---------------------------------------------------------------------------------------------
// The live backend: kore-rpc-booster and kore-exec under the memory guard's limits.

interface Tools {
  rpc: string;
  exec: string;
}

export class Unavailable extends Error {}

export function tools(): Tools {
  const pin = Bun.TOML.parse(fs.readFileSync(path.join(native, "reference-k.pin"), "utf8")) as Record<string, string>;
  const kompile = process.env.K_KOMPILE || Bun.which("kompile");
  if (!kompile || !fs.existsSync(kompile)) throw new Unavailable("no reference kompile: K_KOMPILE is unset and kompile is not on PATH");
  const bin = path.dirname(kompile);
  const pinned = path.join(pin.store, "bin");
  if (!fs.existsSync(pinned)) throw new Unavailable(`the pinned K ${pin.store} is not on this host`);
  const versionFile = path.join(pin.store, "lib", "kframework", "version");
  if (fs.readFileSync(versionFile, "utf8").trim() !== pin.version) fail(2, `${versionFile} is not version ${pin.version}`);
  const rpc = process.env.K_KORE_RPC || path.join(bin, "kore-rpc-booster");
  const exec = process.env.K_KORE_EXEC || path.join(bin, "kore-exec");
  for (const tool of [rpc, exec]) {
    if (!fs.existsSync(tool)) throw new Unavailable(`missing reference executable ${tool}`);
    if (fs.realpathSync(path.dirname(tool)) !== fs.realpathSync(pinned)) fail(2, `${tool} is not the pinned K's (${pinned})`);
  }
  const help = spawnSync(rpc, ["--help"], { encoding: "utf8", env: { ...process.env, GHCRTS: "" } });
  if (!`${help.stdout}${help.stderr}`.includes("--no-smt")) fail(2, `K_KORE_RPC ${rpc} is not kore-rpc-booster (its --help offers no --no-smt)`);
  return { rpc, exec };
}

// The shell body that runs "$@" inside the guard and records, under NAME, its pid, exit, wall time
// and the scope's memory.events (read inside the scope before it ends).
const body = (name: string) =>
  'cg=$(sed -n "s/^0:://p" /proc/self/cgroup); start=$(date +%s%N); ' +
  `nice -n 19 "$@" > ${name}.stdout 2> ${name}.stderr & child=$!; echo $child > ${name}.pid; wait $child; echo $? > ${name}.exit; ` +
  `echo $(( ($(date +%s%N) - start) / 1000000 )) > ${name}.wall; ` +
  `if [ -r "/sys/fs/cgroup$cg/memory.events" ]; then cat "/sys/fs/cgroup$cg/memory.events" > ${name}.events; fi`;

const SCOPE = ["--user", "--scope", "--quiet", "--collect", "-p", `MemoryMax=${SCOPE_MEMORY_MAX}`, "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue"];

let guardKind: "systemd-scope" | "rlimit-as" | undefined;
function guard(): "systemd-scope" | "rlimit-as" {
  guardKind ??= spawnSync("systemd-run", [...SCOPE, "--", "true"], { stdio: "ignore" }).status === 0 ? "systemd-scope" : "rlimit-as";
  return guardKind;
}

// Starts argv under the guard in dir, recording under name; the wrapper's process.
function startGuarded(dir: string, name: string, argv: string[]) {
  const env = { ...process.env, GHCRTS };
  if (guard() === "systemd-scope") {
    return spawn("systemd-run", [...SCOPE, `--unit=reference-k-direct-${name}-${process.pid}-${Date.now()}`, "--", "bash", "-c", body(name), "_", ...argv], { cwd: dir, env, stdio: "ignore" });
  }
  return spawn("bash", ["-c", `ulimit -v ${FALLBACK_VIRTUAL_KIB} || exit 2; ${body(name)}`, "_", ...argv], { cwd: dir, env, stdio: "ignore" });
}

const readIn = (dir: string, f: string) => (fs.existsSync(path.join(dir, f)) ? fs.readFileSync(path.join(dir, f), "utf8") : null);

// The heap bound a recorded process reached, if any; a kill at the scope's MemoryMax fails the run.
export function memoryHalt(dir: string, name: string): Halt | null {
  const events = readIn(dir, `${name}.events`);
  if (events !== null) {
    for (const line of events.split("\n")) {
      const [key, value] = line.trim().split(/\s+/);
      if (key === "oom_kill" && Number(value) > 0) fail(1, `${name}: the scope's MemoryMax ${SCOPE_MEMORY_MAX} was reached (memory.events oom_kill ${value})`);
    }
  }
  const log = `${readIn(dir, `${name}.stdout`) ?? ""}${readIn(dir, `${name}.stderr`) ?? ""}`;
  if (log.includes("heap overflow") || log.includes("Heap exhausted")) return { halt: "heap", detail: `the GHC heap bound was reached (GHCRTS=${GHCRTS})` };
  return null;
}

const exited = (p: ReturnType<typeof spawn>) =>
  new Promise<void>((resolve) => (p.exitCode !== null || p.signalCode !== null ? resolve() : p.once("exit", () => resolve())));

export class LiveBackend implements Backend {
  private server?: ReturnType<typeof spawn>;
  private port?: number;
  private nextId = 1;
  constructor(
    private tools: Tools, private dir: string, private definition: string, private module: string,
    private depth = DEPTH, // the search's bound; another only to record a cut search for the fixtures
  ) {}


  async open(): Promise<Opened> {
    // Under `timeout` at LIFETIME_S, as kore-exec is: the server's scope is not the adapter's, so a
    // stop of the adapter by kink's time_ms would otherwise leave it running.
    this.server = startGuarded(this.dir, "server", [
      "timeout", "-k", "5", `${LIFETIME_S}s`, this.tools.rpc, this.definition, "--module", this.module, "--server-port", "0", "--fallback-on", FALLBACK_ON,
    ]);
    const started = Date.now();
    for (;;) {
      if (readIn(this.dir, "server.exit") !== null || this.server.exitCode !== null) {
        await exited(this.server);
        const halt = memoryHalt(this.dir, "server");
        if (halt) return halt;
        return { refused: `${readIn(this.dir, "server.stdout") ?? ""}${readIn(this.dir, "server.stderr") ?? ""}` || `the server exited ${readIn(this.dir, "server.exit")?.trim()} before it listened` };
      }
      if (Date.now() - started > PORT_WAIT_MS) fail(1, `the reference server did not listen within ${PORT_WAIT_MS} ms`);
      const probe = spawnSync("bash", ["-c", `source "${repository}/scripts/reference-server-port.sh"; reference_server_port ${this.server.pid}`], { encoding: "utf8" });
      if (probe.status === 0) {
        this.port = Number(probe.stdout.trim());
        return { listening: true };
      }
      if (probe.status === 2) fail(1, `the reference server listens on several ports: ${probe.stderr}`);
      await Bun.sleep(100);
    }
  }

  private async call(method: string, params: unknown): Promise<RpcReply | Halt> {
    const id = this.nextId++;
    const reply = await new Promise<string | "closed">((resolve) => {
      const socket = net.connect(this.port!, "127.0.0.1");
      const chunks: Buffer[] = [];
      socket.on("data", (d: Buffer) => {
        chunks.push(d);
        if (d.includes(10)) {
          socket.end();
          const all = Buffer.concat(chunks);
          resolve(all.subarray(0, all.indexOf(10)).toString("utf8"));
        }
      });
      socket.on("error", () => resolve("closed"));
      socket.on("close", () => resolve("closed"));
      socket.write(JSON.stringify({ jsonrpc: "2.0", id, method, params }) + "\n");
    });
    if (reply === "closed") {
      await Promise.race([exited(this.server!), Bun.sleep(2000)]);
      const halt = memoryHalt(this.dir, "server");
      if (halt) return halt;
      fail(1, `the reference server ended during ${method}:\n${(readIn(this.dir, "server.stderr") ?? "").slice(-4000)}`);
    }
    const parsed = JSON.parse(reply) as { id?: unknown; result?: unknown; error?: unknown };
    if (parsed.id !== id) fail(1, `the server answered request ${JSON.stringify(parsed.id)} to request ${id}`);
    return parsed.error !== undefined ? { error: parsed.error } : { result: parsed.result };
  }

  simplify(stateJson: string) {
    return this.call("simplify", { state: JSON.parse(stateJson) });
  }
  execute(stateJson: string, maxDepth: number) {
    return this.call("execute", { state: JSON.parse(stateJson), "max-depth": maxDepth });
  }

  async search(startKore: string, patternKore: string): Promise<SearchReply | Halt> {
    fs.writeFileSync(path.join(this.dir, "start.kore"), startKore);
    fs.writeFileSync(path.join(this.dir, "search.kore"), patternKore);
    const run = startGuarded(this.dir, "exec", [
      "timeout", "-k", "5", `${LIFETIME_S}s`, this.tools.exec, this.definition, "--module", this.module,
      "--pattern", "start.kore", "--search", "search.kore", "--searchType", "FINAL", "--depth", String(this.depth), "--output", "final.kore",
    ]);
    await exited(run);
    const exit = readIn(this.dir, "exec.exit");
    if (exit === null) fail(1, `kore-exec's guard ended before its exit was recorded (${guard()})`);
    const halt = memoryHalt(this.dir, "exec");
    if (halt) return halt;
    if (Number(exit.trim()) === 124) fail(1, `kore-exec's search outlived its lifetime of ${LIFETIME_S} s`);
    return { exit: Number(exit.trim()), output: readIn(this.dir, "final.kore"), stderr: readIn(this.dir, "exec.stderr") ?? "" };
  }

  async close(): Promise<void> {
    const pid = readIn(this.dir, "server.pid");
    if (pid !== null) {
      try {
        process.kill(Number(pid.trim()), "SIGTERM");
      } catch {}
    }
    if (this.server) await Promise.race([exited(this.server), Bun.sleep(5000)]);
  }
}

// Records every reply of a backend, in order, for the fixtures.
export type Transcript = { call: string; args?: unknown; reply: unknown }[];
export class RecordingBackend implements Backend {
  readonly transcript: Transcript = [];
  constructor(private inner: Backend) {}
  private async note<T>(call: string, args: unknown, reply: Promise<T>): Promise<T> {
    const value = await reply;
    this.transcript.push({ call, args, reply: value });
    return value;
  }
  open() {
    return this.note("open", undefined, this.inner.open());
  }
  simplify(stateJson: string) {
    return this.note("simplify", undefined, this.inner.simplify(stateJson));
  }
  execute(stateJson: string, maxDepth: number) {
    return this.note("execute", { maxDepth }, this.inner.execute(stateJson, maxDepth));
  }
  search(startKore: string, patternKore: string) {
    return this.note("search", undefined, this.inner.search(startKore, patternKore));
  }
  close() {
    return this.inner.close();
  }
}

// ---------------------------------------------------------------------------------------------
// The request.

function readRequest(stdin: string): Map<string, string> {
  let request: { protocol?: unknown; inputs?: Record<string, { $text?: unknown }> };
  try {
    request = JSON.parse(stdin);
  } catch (e) {
    fail(2, `the request is no JSON: ${e}`);
  }
  if (request.protocol !== PROTOCOL) fail(2, `the request's protocol is ${JSON.stringify(request.protocol)}`);
  const inputs = new Map<string, string>();
  for (const name of VARIABLES) {
    const text = request.inputs?.[name]?.$text;
    if (typeof text !== "string") fail(2, `the request has no text input ${name}`);
    inputs.set(name, text);
  }
  return inputs;
}

async function respond(stdin: string): Promise<Answer> {
  const inputs = readRequest(stdin);
  const defText = inputs.get("DEF")!;
  const defBytes = Buffer.from(defText, "utf8");
  let object: ObjectDefinition;
  let binding: Binding;
  let found: Tools;
  try {
    const bindingPath = process.env.KORE_K_BINDING;
    const krust = process.env.KORE_K_KRUST_DEFINITION;
    if (!bindingPath || !fs.existsSync(bindingPath)) throw new Unavailable("KORE_K_BINDING does not name the binding's .node file");
    if (!krust || !fs.existsSync(path.join(krust, "definition.kore"))) throw new Unavailable("KORE_K_KRUST_DEFINITION does not name a krust kcompile directory of kore.k");
    binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
    for (const f of ["appliedSymbolsNative", "searchSolutionsNative", "parseKoreDefinitionNative"] as const) {
      if (typeof binding[f] !== "function") throw new Unavailable(`the binding ${bindingPath} has no ${f}`);
    }
    try {
      object = binding.parseKoreDefinitionNative(defText);
    } catch (e) {
      return couldNotApply(`DEF does not read as a KORE definition: ${e instanceof Error ? e.message : e}`);
    }
    found = tools();
  } catch (e) {
    if (e instanceof Unavailable) return { end: "unavailable", reason: e.message, readings: [] };
    throw e;
  }
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-direct-"));
  const definition = path.join(dir, "definition.kore");
  fs.writeFileSync(definition, defBytes);
  const live = new LiveBackend(found, dir, definition, inputs.get("MODULE")!);
  const backend = process.env.REFERENCE_K_DIRECT_RECORD ? new RecordingBackend(live) : live;
  let premise: Premise | undefined;
  let answer: Answer | undefined;
  try {
    answer = await runLeg({
      binding, object, module: inputs.get("MODULE")!, pgm: inputs.get("PGM")!, backend,
      koreK: () => binding.openRunnableDefinitionNative(process.env.KORE_K_KRUST_DEFINITION!),
      premise: (p) => (premise = p),
    });
    return answer;
  } finally {
    await backend.close();
    if (backend instanceof RecordingBackend) fs.writeFileSync(process.env.REFERENCE_K_DIRECT_RECORD!, JSON.stringify(backend.transcript, null, 1) + "\n");
    const evidence = process.env.REFERENCE_K_DIRECT_EVIDENCE;
    if (evidence) {
      const line = { definition_sha256: sha256(defBytes), module: inputs.get("MODULE"), ...premise, guard: guardKind, end: answer?.end ?? "failed" };
      fs.appendFileSync(evidence, JSON.stringify(line) + "\n");
    }
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  try {
    process.stdout.write(JSON.stringify(await respond(fs.readFileSync(0, "utf8"))) + "\n");
  } catch (e) {
    if (!(e instanceof Failure)) throw e;
    process.stderr.write(`reference-k-direct: ${e.message}\n`);
    process.exitCode = e.code;
  }
}
