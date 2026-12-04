// krust-direct: the leg "krust, run directly" of the native flow (GOAL-DAG L3): a native case's
// KORE text read by krust's own KORE parser and backend, with no kore.k in between, and its answer
// written in kore.k's vocabulary so that kink compares it with every other leg.
//
//   bun adapters/krust-direct.mts MODE [DEPTH]   (kink runs it in native/, one request on stdin)
//   bun adapters/krust-direct.mts --serve MODE [DEPTH]   (many requests, one per stdin line:
//                                                          serve.mts, README.md "Serve mode")
//
// MODE is krust's reading mode, `default` or `strict`, the first argument, which the FLOW.toml row
// states in its `command` (kink's manifest has no key for it; where an answer is cached, kink keys
// it by the command too, so the two modes' answers are never confused). DEPTH, the optional
// second argument, is the search's step bound (below), a positive integer of at most 2^32 - 1
// (the binding's u32), 100000 when absent; it is an argument rather than an environment variable
// for the same reason: the command keys a cached answer, so answers under two bounds are never
// confused. In `default` mode a
// step at a decided open point (a registry parameter with a default or a policy) takes the
// decided reading and records it; at an undecided one it stops as strict mode stops everywhere.
// No argument, another word, a DEPTH that is no such integer, or a third argument is a malformed
// command: exit 2, with no answer.
//
// kink-implementation/6, `given = "inputs"`: the request's `inputs` are DEF (the KORE text), PGM
// (the start pattern), MODULE (the name of the module whose theory is read) and READINGS (the
// hypotheses the end is asked under, kore.k section 14), each `{"$text": ..}`. The adapter hands
// the first three texts to the binding's krustDirectAnswerNative
// (crates/k-rust-napi/src/direct_answer.rs, over k_rust::direct_answer): krust parses the text,
// checks its validity, loads the module, and runs a `final` search in MODE from the start, bounded
// at DEPTH steps of a path and BREADTH states of its frontier, with the backend's default solver
// budget (Z3 resource units, never the clock): every budget is counted in steps or states, so a
// run that spends one answers `exhausted` the same way on every host.
// Every refusal of krust's is answered by k-rust's refusal-reason table (k_rust::direct_answer,
// `Reason`), never here:
//   finals F1..Fn        {"end": "final", "cells": {"answer": done(SetItem(F1) .. SetItem(Fn))}},
//                        the finals read into kore.k's grammar by finals-answer.mts;
//   refused(Id)          {"end": "rejected", "refused": {"end": "answerRefused", "reason": Id}},
//                        Id the catalogue entry that rules the text invalid;
//   unsupported(T)       {"end": "rejected", "refused": {"end": "answerUnsupported", "reason": T}},
//                        T a ticket: a refusal of krust's that no entry rules, a stop at an
//                        open point MODE takes no reading of (krust answers no open(S) yet), or
//                        a mark the run carries;
//   exhausted            {"end": "exhausted", "reason": ..}, krust's depth or breadth budget spent;
//   nomodel(S)           {"end": "final", "cells": {"answer": nomodel(S)}}, the theory has no
//                        model, S the Set of the entries that rule it (NOMODELSET, k-rust-a8's
//                        ruling of 2026-12-01; krust's record lists them as `reasons`, sorted); the
//                        cell built by the binding's nomodel term builder over those reasons and
//                        printed by it (printKastNative). No Set is assembled here. Like every
//                        answer it states the record's `readings` (below, "Readings"): a decided
//                        no model may rest on a default reading the run took (c5101's, under
//                        kk:t400-ctor-functional#one-value, where strict mode stops open), and an
//                        answer without it would read as decided under no hypothesis.
//   could-not-apply(P)   {"end": "could-not-apply", "reason": "backend-refused: at P: ..",
//                        "class": "backend-refused", "readings": [..]}, krust's record that it
//                        cannot give the end under named readings (k_rust::direct_answer,
//                        `CouldNotApply`): krust's own refusal, so a backend's class. The record
//                        names the points it could not apply under exactly one key: one point
//                        under `parameter` (a nonblank string), several under `parameters` (at
//                        least two, distinct, in the registry's row order; a stop open at several
//                        points together is at no one of them, so the reason names all of them,
//                        `at P, Q together`). A record with both keys, with neither, or with a
//                        `parameters` of fewer than two names is no writing of a set of points and
//                        is refused (exit 1). The binding answers so only to named readings, which
//                        this adapter never passes (below, "Hypotheses"), so no request of the
//                        flow reaches this answer today; it is read, not failed, so that a binding
//                        that gives it is answered by meaning.
// A request the adapter does not accept (below, "Hypotheses") is answered by the adapter, not by krust:
//   could-not-apply      {"end": "could-not-apply", "reason": "adapter-refused: ..",
//                        "class": "adapter-refused", "readings": [..]}, `readings` (and
//                        `picks`) the default run's where one ran, else [].
// A refused or unsupported answer carries krust's diagnostic as `message`, which kink never
// compares. Each reason is the K String token the binding builds, as K text.
//
// Readings (kink-implementation/6; k-rust-a8's ruling: every answer carries `readings`, beside
// `end`, `cells` and `refused`, never inside the answer cell): the full ids
// (`kk:t<n>-<name>#<reading>`) of the readings of open parameters the run used, sorted, each once,
// as krust's record gives them (k_rust::direct_answer::reading_ids). A strict run uses none (the
// binding refuses a strict record that lists one), so its list is empty; a default run lists the
// decided readings it took. `unavailable`, where nothing ran, states `[]`. A record from the
// binding without the list is refused (exit 1).
//
// Hypotheses (READINGS): the request's READINGS, read by the binding (parseKoreNative) as
// `readings{}(S1, .., Sn)`, each Si a KORE string literal whose value is one reading id; any other
// form, or an id named twice, is a malformed request (exit 2), read before any run. `readings{}()`
// asks the end under no hypothesis, which the run above answers. A request naming hypotheses H asks
// the end under those readings (k-rust-a8's ruling: krust-direct accepts such a request iff every
// id of H is among the readings the default run's record lists; a strict request, never):
//   - In `default` mode the adapter runs krust's default run, the same run as for `readings{}()`,
//     and gives its answer, with the record's `readings`, iff every id of H is among them. A
//     reading the record lists is one a step of the run took (k_rust::direct_answer::reading_ids;
//     since binding 9bca8260cf the record lists kk:t03-applied-rule-blocks#applied-blocks wherever
//     a rule applies with an undefined right-side instance, c75-dd-t03-applied-blocks among them),
//     so where the run took every reading H names its end is an end under H. Where it took some
//     reading of H's point other than H's, or never met the point, its end is not shown to be one
//     under H, and the request is answered could-not-apply, `class` adapter-refused, its reason
//     naming the ids of H the record does not list. The answer gives no end, yet it states the
//     record's `readings`, as every answer of the run does (k-rust-a8's ruling, 2026-11-29: they
//     are facts of the run, and refusing H does not unmake what the run took); for the same
//     reason it states the record's `picks` where the run picked any. The binding's `readings` argument (named readings) is not passed: its record lists the named
//     readings whole whether or not a step took them, so it would not show that the run met H's
//     points, and the run it makes is not the default run the ruling names.
//   - In `strict` mode the run takes no reading, so no end of it is under H: the request is answered
//     could-not-apply, adapter-refused, before krust runs, with `readings: []`; its reason names H
//     and is a function of the request alone.
//
// Picks (kink-flow README, "The protocol": an answer's optional `picks`): at a registry row whose
// choice gives `rest` the definition names no value, so a default run that steps there takes a
// value of krust's own; krust's record lists each such pick as `{row, pick}` (the registry row and
// the name of the reading taken; k_rust::direct_answer::picks), distinct, beside `readings`. The
// answer states them as `picks`, each entry `{row, pick}` and nothing else, in the record's order,
// and leaves the member out where the record lists none, which the protocol reads as `[]`: an
// answer whose run picked nothing keeps the form it had before the member existed. A record
// without `picks`, or with an entry that is not such a pair of nonblank strings or repeats one, is
// refused (exit 1): a binding that does not report picks would make an answer that hides them.
//
// A request of another protocol, /5 among them, is refused as reference-k-kore-k.mts refuses one:
// exit 2, naming the protocol, with no answer. A /5 answer has no `readings`, so none is given.
//
// A run that gives no answer (a stop of the host, a defect of krust, a final kore.k's grammar does
// not read) exits 1 with its reason on stderr, which kink reports as a failed run; a malformed
// request exits 2. A final of krust's that does not read against MODULE (the binding's
// patternViolation) is such a defect: exit 1, naming the final's index and its violation.
//
// Not set up on this host, answered {"end": "unavailable"}: KRUST_DIRECT_BINDING (the binding's
// k-rust.linux-x64-gnu.node) or KORE_K_KRUST_DEFINITION (`krust kcompile kore.k --main-module
// KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`) unset or unreadable, or a binding without
// krustDirectAnswerNative. The binding's build is not checked here: the FLOW.toml row's identity
// names KRUST_DIRECT_BINDING in `env`, so kink digests the file it names before the leg runs and
// keys the leg's answers by those bytes (krust-direct.pin only describes the build). The variable
// is this leg's own, not the KORE_K_BINDING the other legs read (reference-k-direct among them):
// each leg's identity digests the file its variable names, so a binding rebuilt for one leg asks
// that leg's answers again and leaves the other legs' answers as they are.
//
// No KORE or K is read, composed or compared here as text: the binding reads, builds and prints
// every term, and the adapter routes its answers.

import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { doneAnswer, type FinalsBinding, type KoreKDefinition, type ObjectDefinition } from "./finals-answer.mts";
import { serve, SERVE_FLAG, type Row } from "./serve.mts";

// krust's own budget: the default step bound (the command's DEPTH overrides it), the same number
// as FLOW.toml's [budget] max_depth for kore.k's run, and the states of the search's frontier.
const DEFAULT_DEPTH = 100000;
const MAX_DEPTH = 0xffffffff;
const BREADTH = 1000;
const PROTOCOL = "kink-implementation/6";
const VARIABLES = ["DEF", "PGM", "MODULE", "READINGS"] as const;
const READINGS_SYMBOL = "readings"; // the head of READINGS's pattern (kore.k section 14)
// The prefix of a could-not-apply reason this adapter writes, and its word, the answer's `class`
// (kink's could-not-apply class): the adapter's own refusal of the request, before krust runs.
const ADAPTER_REFUSED = "adapter-refused:";
const ADAPTER_REFUSED_CLASS = "adapter-refused";
// The prefix and class of krust's own could-not-apply (header, could-not-apply(P)): the backend's
// refusal of the request, a recorded answer of krust's (kink's could-not-apply class, as
// reference-k-direct.mts and llvm-direct.mts write it for their backends).
const BACKEND_REFUSED = "backend-refused:";
const BACKEND_REFUSED_CLASS = "backend-refused";
// kore.k's answer of a theory with no model is `nomodel(Set)` (NOMODELSET), its cell built by the
// binding from krust's reasons: krustNomodelTermNative(entries), e1's export of
// k_rust::direct_answer::nomodel_term (krust-nomodel-set 6e63114764), over the reasons' entry ids;
// it returns nomodel(S)'s KAST JSON v4, order and repeats changing nothing, and throws on none.
const MODES = ["default", "strict"] as const;
type Mode = (typeof MODES)[number];

interface Binding extends FinalsBinding {
  krustDirectAnswerNative?(
    definitionKore: string,
    moduleName: string,
    startKore: string,
    maxDepth: number,
    maxBreadth: number,
    readingMode?: string,
  ): string;
  // NOMODELSET: the binding's nomodel term builder (e1, krust-nomodel-set), over the entry ids.
  krustNomodelTermNative?(entries: string[]): string;
  openRunnableDefinitionNative(directory: string): KoreKDefinition;
  parseKoreDefinitionNative(source: string): ObjectDefinition & {
    patternViolation(module: string, patternJson: string, expectedSortJson?: string): string;
  };
}

// k_rust::direct_answer::RecordDocument.
type Reason = { value: string; kast: string; text: string };
type Pick = { row: string; pick: string };
type Answer = { readings: string[]; picks?: Pick[] } & (
  | { answer: "finals"; finals: string[] }
  | { answer: "refused" | "unsupported"; reason: Reason; cause: string }
  | { answer: "nomodel"; reasons: Reason[]; cause: string }
  | { answer: "exhausted"; cause: string }
  | { answer: "could-not-apply"; cause: string; parameter?: unknown; parameters?: unknown }
);

// The points a could-not-apply record names (header, could-not-apply(P)): exactly one key, one
// point under `parameter`, several (at least two, distinct) under `parameters`, in the record's
// order; any other writing is a defect of the record (exit 1).
function couldNotApplyPoints(record: { parameter?: unknown; parameters?: unknown }): string[] {
  const nonblank = (name: unknown): name is string => typeof name === "string" && name.trim() !== "";
  const { parameter: one, parameters: several } = record;
  if (one !== undefined && several !== undefined) {
    fail(1, "krust's could-not-apply record names both `parameter` and `parameters`: a stop is at one point or at several, named under exactly one of the two");
  }
  if (one !== undefined) {
    if (!nonblank(one)) fail(1, "krust's could-not-apply record's `parameter` is no nonblank string");
    return [one];
  }
  if (several === undefined) fail(1, "krust's could-not-apply record has neither `parameter` nor `parameters`: it names no point it could not apply");
  if (!Array.isArray(several) || !several.every(nonblank)) fail(1, "krust's could-not-apply record's `parameters` is no list of nonblank strings");
  if (several.length < 2) {
    fail(1, `krust's could-not-apply record's \`parameters\` names ${several.length} point(s): one point is written under \`parameter\`, and \`parameters\` lists at least two`);
  }
  if (new Set(several).size !== several.length) fail(1, "krust's could-not-apply record's `parameters` names a point twice");
  return several;
}

class Unavailable extends Error {}
class Failure extends Error {
  constructor(readonly code: number, message: string) {
    super(message);
  }
}

function fail(code: number, message: string): never {
  throw new Failure(code, message);
}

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

// The ids of READINGS (header, "Hypotheses"): its pattern read by the binding, each argument a
// KORE string literal, sorted; any other form, or an id named twice, is a malformed request.
function hypotheses(binding: Binding, text: string): string[] {
  let term: { tag?: unknown; name?: unknown; sorts?: unknown; args?: unknown };
  try {
    term = JSON.parse(binding.parseKoreNative(text).json).term;
  } catch (e) {
    fail(2, `the request's READINGS is no KORE pattern: ${e}`);
  }
  const args = term.args;
  if (term.tag !== "App" || term.name !== READINGS_SYMBOL || !Array.isArray(term.sorts) || term.sorts.length !== 0 || !Array.isArray(args)) {
    fail(2, `the request's READINGS is not ${READINGS_SYMBOL}{}(..)`);
  }
  const ids = args.map((arg: { tag?: unknown; value?: unknown }, i: number) => {
    if (arg?.tag !== "String" || typeof arg.value !== "string") fail(2, `the request's READINGS argument ${i} is no string literal`);
    return arg.value;
  });
  if (new Set(ids).size !== ids.length) fail(2, "the request's READINGS names a hypothesis twice");
  return ids.sort();
}

function setup(): { binding: Binding; krust: string } {
  const bindingPath = process.env.KRUST_DIRECT_BINDING;
  const krust = process.env.KORE_K_KRUST_DEFINITION;
  if (!bindingPath || !fs.existsSync(bindingPath)) throw new Unavailable("KRUST_DIRECT_BINDING does not name the binding's .node file");
  if (!krust || !fs.existsSync(path.join(krust, "definition.kore"))) {
    throw new Unavailable("KORE_K_KRUST_DEFINITION does not name a krust kcompile directory of kore.k");
  }
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
  if (typeof binding.krustDirectAnswerNative !== "function") {
    throw new Unavailable(`the binding ${bindingPath} has no krustDirectAnswerNative`);
  }
  return { binding, krust };
}

// krust's kcompile of kore.k opened by the binding: the one thing a process shares between the rows
// it answers (serve.mts). The opened definition is a function of its directory (its parser and
// its other parts are built on first use and never change), and every row asks it only to read a
// final at KorePattern (finals-answer.mts, parseProgram); an open that throws is not kept, so the
// next row opens again, as a one-shot run does.
let opened: { binding: Binding; krust: string; koreK: KoreKDefinition } | undefined;
function openKoreK(binding: Binding, krust: string): KoreKDefinition {
  if (opened?.binding !== binding || opened.krust !== krust) opened = { binding, krust, koreK: binding.openRunnableDefinitionNative(krust) };
  return opened.koreK;
}

function readArguments(args: string[]): { mode: Mode; depth: number } {
  if (args.length < 1 || args.length > 2 || !(MODES as readonly string[]).includes(args[0])) {
    fail(2, `the command names no reading mode: give ${MODES.join(" or ")}, then optionally DEPTH, not ${JSON.stringify(args)}`);
  }
  let depth = DEFAULT_DEPTH;
  if (args.length === 2) {
    depth = /^[1-9][0-9]*$/.test(args[1]) ? Number(args[1]) : NaN;
    if (!(depth <= MAX_DEPTH)) fail(2, `the command's DEPTH ${JSON.stringify(args[1])} is no positive integer of at most ${MAX_DEPTH}`);
  }
  return { mode: args[0] as Mode, depth };
}

function respond(mode: Mode, depth: number, stdin: string): unknown {
  const inputs = readRequest(stdin);
  let s: { binding: Binding; krust: string };
  try {
    s = setup();
  } catch (e) {
    if (e instanceof Unavailable) return { end: "unavailable", reason: e.message, readings: [] };
    throw e;
  }
  const requested = hypotheses(s.binding, inputs.get("READINGS")!);
  // `facts`: what a run took (header, "Hypotheses"); before any run, none.
  const refuse = (why: string, facts: { readings: string[]; picks?: Pick[] } = { readings: [] }) =>
    ({ end: "could-not-apply", reason: `${ADAPTER_REFUSED} ${why}`, class: ADAPTER_REFUSED_CLASS, ...facts });
  if (requested.length > 0 && mode === "strict") {
    return refuse(`the request asks the end under the hypotheses ${requested.join(", ")}, and krust's strict run takes no reading`);
  }
  let answer: Answer;
  try {
    const json = s.binding.krustDirectAnswerNative!(inputs.get("DEF")!, inputs.get("MODULE")!, inputs.get("PGM")!, depth, BREADTH, mode);
    answer = JSON.parse(json) as Answer;
  } catch (e) {
    fail(1, `krust gives no answer: ${e instanceof Error ? e.message : e}`);
  }
  if (!Array.isArray(answer.readings) || !answer.readings.every((id) => typeof id === "string")) {
    fail(1, "krust's record states no readings list");
  }
  const readings = answer.readings;
  if (!Array.isArray(answer.picks)) fail(1, "krust's record states no picks list");
  const seen = new Set<string>();
  const picks = answer.picks.map((entry, index) => {
    const { row, pick } = (entry ?? {}) as Partial<Pick>;
    if (typeof row !== "string" || row.trim() === "" || typeof pick !== "string" || pick.trim() === "") {
      fail(1, `krust's record's picks[${index}] is no {row, pick} of nonblank strings`);
    }
    const key = JSON.stringify([row, pick]);
    if (seen.has(key)) fail(1, `krust's record lists the pick ${pick} at ${row} twice`);
    seen.add(key);
    return { row, pick };
  });
  // The members every answer of the run ends with: `readings`, and `picks` where the run picked any.
  const rests = picks.length > 0 ? { readings, picks } : { readings };
  // Header, could-not-apply(P): krust gave no end, so no hypothesis of the request is asked of an
  // end; the answer is krust's own refusal, read before the hypotheses are.
  if (answer.answer === "could-not-apply") {
    if (typeof answer.cause !== "string") fail(1, "krust's could-not-apply record names no cause");
    const points = couldNotApplyPoints(answer);
    const at = points.length === 1 ? points[0] : `${points.join(", ")} together`;
    return { end: "could-not-apply", reason: `${BACKEND_REFUSED} at ${at}: ${answer.cause}`, class: BACKEND_REFUSED_CLASS, ...rests };
  }
  // Header, "Hypotheses": the default run's answer is the request's only where it took every
  // reading the request names; where it is not, the refusal still states what the run took.
  const untaken = requested.filter((id) => !readings.includes(id));
  if (untaken.length > 0) {
    return refuse(`the request asks the end under the hypotheses ${requested.join(", ")}, and krust's default run does not take ${untaken.join(", ")} (it takes [${readings.join(", ")}])`, rests);
  }
  if ((answer.answer === "refused" || answer.answer === "unsupported") && typeof answer.reason?.text !== "string") {
    fail(1, `krust's ${answer.answer} record names no reason`);
  }
  if (answer.answer === "nomodel"
    && (!Array.isArray(answer.reasons) || answer.reasons.length === 0
      || !answer.reasons.every((r) => typeof r?.text === "string" && typeof r?.kast === "string"))) {
    fail(1, `krust's nomodel record names no reasons`);
  }
  switch (answer.answer) {
    case "finals": {
      const koreK = openKoreK(s.binding, s.krust);
      let done;
      try {
        const object = s.binding.parseKoreDefinitionNative(inputs.get("DEF")!);
        // Each final krust gives must read against MODULE (kore-syntax.md's pattern conditions):
        // one that does not is a defect of krust's, no final of the text.
        answer.finals.forEach((json, index) => {
          const reading = JSON.parse(object.patternViolation(inputs.get("MODULE")!, json)) as { violation: unknown };
          if (reading.violation !== null) {
            throw new Error(`krust's final ${index} does not read against module ${inputs.get("MODULE")} of DEF: ${JSON.stringify(reading.violation)}`);
          }
        });
        // The end's sort is the start's (finals-answer.mts, `end`), which also reads each final
        // at that sort before the end's normal form; the start's free variables are the ones the
        // normal form keeps (finals-answer.mts, `end`).
        const startJson = s.binding.parseKoreNative(inputs.get("PGM")!).json;
        const start = JSON.parse(object.patternViolation(inputs.get("MODULE")!, startJson)) as { sort: unknown; violation: unknown };
        if (start.violation !== null || start.sort === null) {
          throw new Error(`the start does not read against module ${inputs.get("MODULE")} of DEF: ${JSON.stringify(start.violation)}`);
        }
        const end = { module: inputs.get("MODULE")!, sort: JSON.stringify(start.sort), start: startJson };
        done = doneAnswer(s.binding, koreK, object, end, answer.finals.map((json) => ({ json })));
      } catch (e) {
        fail(1, e instanceof Error ? e.message : String(e));
      }
      return { end: "final", cells: { answer: done.text }, ...rests };
    }
    case "refused":
      return { end: "rejected", message: answer.cause, refused: { end: "answerRefused", reason: answer.reason.text }, ...rests };
    case "unsupported":
      return { end: "rejected", message: answer.cause, refused: { end: "answerUnsupported", reason: answer.reason.text }, ...rests };
    case "exhausted":
      return { end: "exhausted", reason: answer.cause, ...rests };
    case "nomodel": {
      // kore.k's answer nomodel(S), built by the binding from krust's reasons and printed by it.
      if (typeof s.binding.krustNomodelTermNative !== "function") fail(1, "the binding has no nomodel term builder (NOMODELSET, e1's krustNomodelTermNative)");
      const kast = s.binding.krustNomodelTermNative(answer.reasons.map((r) => r.value));
      return { end: "final", cells: { answer: s.binding.printKastNative(kast as never) }, ...rests };
    }
    default:
      // could-not-apply is answered above, before the hypotheses; any other kind is unknown here.
      fail(1, `krust's record has an answer of no known kind: ${JSON.stringify((answer as { answer?: unknown }).answer)}`);
  }
}

// One row: the command's arguments after the adapter and the request kink writes on stdin, and what
// the run prints and exits with. A throw that is no Failure is a defect, and is not caught.
export function answerRow(args: string[], stdin: string): Row {
  try {
    const { mode, depth } = readArguments(args);
    return { status: 0, stdout: JSON.stringify(respond(mode, depth, stdin)) + "\n", stderr: "" };
  } catch (e) {
    if (!(e instanceof Failure)) throw e;
    return { status: e.code, stdout: "", stderr: `krust-direct: ${e.message}\n` };
  }
}

// One-shot: one row, its request the whole of stdin. `--serve` first (serve.mts): many rows, each
// one stdin line answered as the one-shot run of the arguments after it answers it.
if (import.meta.main) {
  const args = process.argv.slice(2);
  if (args[0] === SERVE_FLAG) {
    const warm = () => {
      const s = setup();
      openKoreK(s.binding, s.krust);
    };
    await serve("krust-direct", warm, (request) => answerRow(args.slice(1), request));
  } else {
    const row = answerRow(args, fs.readFileSync(0, "utf8"));
    process.stdout.write(row.stdout);
    process.stderr.write(row.stderr);
    if (row.status !== 0) process.exitCode = row.status;
  }
}
