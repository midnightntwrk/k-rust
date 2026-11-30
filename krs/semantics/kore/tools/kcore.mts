// Native kink-implementation/6 inputs are opaque text documents. KCore reads
// the definition, start, module and hypotheses, and supplies the run's reading IDs.
//
// The answer (native/FLOW.toml's kcore row: views `answer` and `kore-text`):
//   - `oracle: true`: {"end": "final", "cells": {"answer": done(..)}, "readings": [..]}. The finals
//     are the record's N, each a KORE pattern text: the reached configurations at which no rule
//     applies (KcoreGen.oracleOne). They are written as kore.k's answer cell by
//     native/adapters/finals-answer.mts, read against MODULE at the start's sort (the start read by
//     the binding against MODULE of DEF, as krust-direct.mts reads it: a rewrite axiom keeps its
//     sort, so every reached state is of it). An empty N is the end with no final, done(.Set): KCore
//     accepted a start that denotes no configuration (`input_value` false), and a run from no
//     configuration reaches none. The record's U, the configurations at which a rule applies with no
//     successor, are no finals under kk:t03-applied-rule-blocks#applied-blocks (blocked: no
//     successor, and no final configuration), which kore.k computes as its decided default in every
//     run (t03's [default], KDEFAULTS). The answer takes U so only where the record's readings list
//     that reading; a nonempty U under readings that do not is could-not-apply, since its end is not
//     shown there.
//   - a ruled refusal or an unsupported reader limit: `rejected`, as before; an oracle that gives no
//     verdict: `could-not-apply`; KCore absent or past the host timeout: `unavailable`.
// Only the `oracle: true` branch needs the k-rust binding (KORE_K_BINDING, the
// k-rust.linux-x64-gnu.node file) and krust's kcompile of kore.k (KORE_K_KRUST_DEFINITION, `krust
// kcompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`), loaded
// there alone, so that a refusal reads as it did on a host without them; where they are not set up,
// an accepting run answers `unavailable` (an end view needs the answer cell of every `final`). A
// final the binding cannot read against MODULE at the start's sort, or an accepted start it cannot
// read, is no final of the text: the run gives no answer and exits 1, as every other leg does
// (krust-direct.mts, reference-k-direct.mts), a defect of KCore's or of the reader to look at.
// No KORE or K is read, composed or compared here as text: the binding reads, builds and prints
// every term.
import { accessSync, constants, existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { doneAnswer, FinalUnread, type FinalsBinding, type KoreKDefinition, type ObjectDefinition } from "../native/adapters/finals-answer.mts";

export interface Options {
  kcore: string;
  timeoutMs: number;
  // The binding's .node file and krust's kcompile directory of kore.k; default the environment's.
  binding?: string;
  definition?: string;
}

const defaults: Options = {
  kcore: resolve(process.env.KCORE || join(import.meta.dir, "../../../../kcore/kcore-spec/.lake/build/bin/kcore")),
  timeoutMs: 50_000,
};
const nativeInputs = ["DEF", "PGM", "MODULE", "READINGS"];
// The reading under which a configuration where a rule applies with no successor is no final.
const APPLIED_BLOCKS = "kk:t03-applied-rule-blocks#applied-blocks";

interface Binding extends FinalsBinding {
  openRunnableDefinitionNative(directory: string): KoreKDefinition;
  parseKoreDefinitionNative(source: string): ObjectDefinition;
}
const BINDING_FUNCTIONS = ["parseKoreNative", "printKoreNative", "endShapeViolationNative", "kastApplyNative",
  "printKastNative", "openRunnableDefinitionNative", "parseKoreDefinitionNative"] as const;

function isObject(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function readings(value: unknown): string[] {
  if (!Array.isArray(value) || value.length === 0 || new Set(value).size !== value.length ||
      !value.every(r => typeof r === "string" && /^kk:[ct][0-9]+-[a-z0-9]+(?:-[a-z0-9]+)*(?:\/[a-z0-9]+(?:-[a-z0-9]+)*)?#[^#\s]+$/.test(r))) {
    throw new Error("KCore must supply distinct, nonempty kk:<entry>[/<point>]#<reading> IDs");
  }
  return value;
}

class Unavailable extends Error {}
// A final of KCore's that is no final of the text: no answer (exit 1).
export class NoAnswer extends Error {}

async function runOracle(kcore: string, args: string[], deadline: number) {
  const remaining = deadline - performance.now();
  if (remaining <= 0) throw new Unavailable("kcore oracle exceeded the host timeout");
  let child;
  try {
    child = Bun.spawn([kcore, "oracle", ...args], { stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  } catch (e) {
    throw new Unavailable(`cannot start ${kcore}: ${e}`);
  }
  let expired = false;
  const timer = setTimeout(() => { expired = true; child.kill("SIGKILL"); }, remaining);
  try {
    const [status, stdout, stderr] = await Promise.all([
      child.exited, new Response(child.stdout).text(), new Response(child.stderr).text(),
    ]);
    if (expired) throw new Unavailable("kcore oracle exceeded the host timeout");
    try {
      return { status, record: JSON.parse(stdout) as unknown };
    } catch {
      throw new Error(`kcore oracle gave no JSON verdict (exit ${status}): ${stderr.slice(-300)}`);
    }
  } finally {
    clearTimeout(timer);
  }
}

function strings(value: unknown, what: string): string[] {
  if (!Array.isArray(value) || !value.every(v => typeof v === "string")) {
    throw new Error(`kcore oracle accepted the text and gave no ${what} list of KORE pattern texts`);
  }
  return value;
}

function loadBinding(options: Options): { binding: Binding; definition: string } {
  const bindingPath = options.binding ?? process.env.KORE_K_BINDING;
  const definition = options.definition ?? process.env.KORE_K_KRUST_DEFINITION;
  if (!bindingPath || !existsSync(bindingPath)) throw new Unavailable("KORE_K_BINDING does not name the binding's .node file");
  if (!definition || !existsSync(join(definition, "definition.kore"))) {
    throw new Unavailable("KORE_K_KRUST_DEFINITION does not name a krust kcompile directory of kore.k");
  }
  let binding: Binding;
  try {
    binding = createRequire(import.meta.url)(resolve(bindingPath)) as Binding;
  } catch (e) {
    throw new Unavailable(`cannot load the binding ${bindingPath}: ${e}`);
  }
  const missing = BINDING_FUNCTIONS.find(f => typeof binding[f] !== "function");
  if (missing) throw new Unavailable(`the binding ${bindingPath} has no ${missing}`);
  return { binding, definition };
}

// The answer cell of an accepting run (header): done(N), read through the binding.
function finalsCell(record: Record<string, unknown>, ids: string[], texts: Map<string, string>, options: Options): string {
  const finals = strings(record.N, "N");
  const blocked = strings(record.U, "U");
  if (blocked.length > 0 && !ids.includes(APPLIED_BLOCKS)) {
    throw new Error(`KCore's run reached ${blocked.length} configuration(s) where a rule applies with no successor, and its readings do not take ${APPLIED_BLOCKS}, under which they are no finals`);
  }
  const { binding, definition } = loadBinding(options);
  const module = texts.get("MODULE")!;
  const message = (e: unknown) => (e instanceof Error ? e.message : String(e));
  try {
    const object = binding.parseKoreDefinitionNative(texts.get("DEF")!);
    const startJson = binding.parseKoreNative(texts.get("PGM")!).json;
    const start = JSON.parse(object.patternViolation(module, startJson)) as { sort: unknown; violation: unknown };
    if (start.violation !== null || start.sort === null) {
      throw new NoAnswer(`KCore accepted a start that does not read against module ${module} of DEF: ${JSON.stringify(start.violation)}`);
    }
    const end = { module, sort: JSON.stringify(start.sort), start: startJson };
    return doneAnswer(binding, binding.openRunnableDefinitionNative(definition), object, end, finals.map(text => ({ text }))).text;
  } catch (e) {
    if (e instanceof NoAnswer) throw e;
    if (e instanceof FinalUnread) throw new NoAnswer(`KCore's finals are no end of the text: ${e.message}`);
    throw new NoAnswer(`the binding cannot read KCore's accepted run: ${message(e)}`);
  }
}

function verdict(record: unknown, definition: string, status: number, texts: Map<string, string>, options: Options) {
  if (!isObject(record) || record.definition !== definition || typeof record.oracle !== "boolean") {
    throw new Error("kcore oracle gave no verdict for the requested definition");
  }
  const ids = readings(record.readings);
  if (status !== 0 && !(status === 4 && record.verdict === "unsupported" && !record.oracle)) {
    throw new Error(`kcore oracle exited ${status}`);
  }
  if (record.oracle) return { end: "final", cells: { answer: finalsCell(record, ids, texts, options) }, readings: ids };
  if (typeof record.reason !== "string" || !record.reason) throw new Error("kcore oracle gave no reason");
  if (typeof record.refusal === "string" && record.refusal.trim()) {
    const message = "KCore: " + record.reason;
    if (record.refusal_kind === "invalid" || record.refusal_kind === "no-meaning") {
      return { end: "rejected", refused: { end: "answerRefused" }, message, readings: ids };
    }
    if (record.refusal_kind === "unsupported") {
      if (typeof record.ticket !== "string" || !record.ticket.trim()) {
        throw new Error("kcore oracle gave no ticket for an unsupported refusal");
      }
      return { end: "rejected", refused: { end: "answerUnsupported", reason: record.ticket }, message, readings: ids };
    }
  }
  return { end: "could-not-apply", reason: "KCore gave no answer: " + record.reason, readings: ids };
}

export async function respond(request: unknown, options: Options = defaults) {
  if (!isObject(request) || request.protocol !== "kink-implementation/6") {
    throw new Error("expected kink-implementation/6");
  }
  // /6 requires readings even before mode discovery. This leg requests KCore's
  // reader, whose fixed interpretation of hookless token literals is distinct-elements
  // (KcoreGen.readOracleRegistry). Once available, the binary supplies its own mode.
  let mode = ["kk:t440-hookless-token-dv#distinct-elements"];
  let dir: string | undefined;
  try {
    const inputs = request.inputs;
    if (!isObject(inputs)) throw new Error("expected native inputs");
    const texts = nativeInputs.map(name => {
      const document = inputs[name];
      if (!isObject(document) || typeof document.$text !== "string") throw new Error(`missing native text input ${name}`);
      return { name, text: document.$text };
    });
    const unknown = Object.keys(inputs).find(name => !nativeInputs.includes(name));
    if (unknown) throw new Error(`unsupported native input ${unknown}`);
    try { accessSync(options.kcore, constants.X_OK); } catch {
      throw new Unavailable(`no kcore at ${options.kcore}: set KCORE or build kcore`);
    }
    // Learn this executable's assumptions before starting its search: a host timeout
    // can discard the verdict even when the run has already met an open point.
    const deadline = performance.now() + options.timeoutMs;
    try {
      const { status, record } = await runOracle(options.kcore, ["--readings"], deadline);
      if (status !== 0 || !isObject(record)) throw new Error("missing oracle mode");
      mode = readings(record.readings);
    } catch (e) {
      throw new Unavailable(`cannot read oracle mode at ${options.kcore}: ${e}`);
    }
    const files: string[] = [];
    try {
      dir = mkdtempSync(join(tmpdir(), "kcore-native-"));
      for (const { name, text } of texts) {
        const file = join(dir, name);
        writeFileSync(file, text);
        files.push(file);
      }
    } catch (e) {
      throw new Unavailable(`cannot stage the native input files: ${e}`);
    }
    const [definition] = files;
    const { status, record } = await runOracle(options.kcore, ["--native", ...files], deadline);
    return verdict(record, definition, status, new Map(texts.map(({ name, text }) => [name, text])), options);
  } catch (e) {
    if (e instanceof NoAnswer) throw e;
    return { end: e instanceof Unavailable ? "unavailable" : "could-not-apply", reason: String(e), readings: mode };
  } finally {
    if (dir) rmSync(dir, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  try {
    console.log(JSON.stringify(await respond(await Bun.stdin.json())));
  } catch (e) {
    console.error(String(e));
    process.exitCode = e instanceof NoAnswer ? 1 : 2;
  }
}
