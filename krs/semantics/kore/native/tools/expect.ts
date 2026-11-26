// KC-3, the expectation writer of the native kore.k (WAVE0-PLAN P4).
//
//   bun  native/tools/expect.ts --binding BINDING --definition DIR [--check]
//   node native/tools/expect.ts --binding BINDING --definition DIR [--check]
//   bun  native/tools/expect.ts --self-test
//
// BINDING is the napi binding's entry, crates/k-rust-napi/dist/index.js of a checkout that holds
// the built binding. DIR is `krust kcompile native/kore.k --main-module KORE-NATIVE
// --syntax-module KORE-NATIVE-SYNTAX -o DIR`: kore.k's own grammar, through which the binding
// reads a final pattern at sort KorePattern and a module name at sort KoreId.
//
// For each program of slice 1 it writes the kink case document `kore-k.toml` beside the program,
// which native/FLOW.toml reads: its inputs (DEF the text, PGM the start, MODULE the module whose
// theory is read, READINGS the hypotheses) and the end it expects, `[expect] ends`, as the content
// of kore.k's answer cell: `{ cells = { answer = "<content>" } }`, the answer cell holding that
// content and every other cell left out.
//   - texts/<id>/: every catalogue entry with `[ruling.kore].end` (../SCHEMA.md 2.3). Its text is
//     the one `.kore` file of `[text].files`, its start `start.kore`, its module the text's one
//     module.
//   - malformed/<id>/: every malformed program with `end.toml`, which holds by hand its module and
//     its end, in `[end]`, in the form of `[ruling.kore].end`. Its text is `<id>.kore`.
//   - native/controls/<id>/: every control program with `end.toml`, by the rule named
//     CONTROLS_ARGUE_THEIR_END below: as a malformed program's, with a third key `argument`, and
//     optionally a fourth, `readings`, its hypotheses (below).
// CONTROLS_ARGUE_THEIR_END: a control is no catalogue entry and no malformed program, so no
// `[ruling.kore].end` and no README row states its end; its `end.toml` states the end by hand and
// `argument` derives it from the entries' rulings, citing each by full id. The document carries the
// argument as its comment, so that the end and its argument are read together.
// One rule leaves a program unwritten, by name (`CONDITIONED_END_WAITS`): a `finals` end one of
// whose patterns is no term (an application of symbols to terms, a variable or a domain value),
// read through the binding's KORE parser (`parseKore`) and judged on its typed KORE JSON. Under
// ../SCHEMA.md 2.3 ("The patterns") such a pattern carries a condition (`\and{S}(T, \ceil(..))`,
// `\and{S}(T, \not(..))`), and the normal form by which a conditioned end is matched is not ruled
// yet, so every executor answers `unsupported` where one is due: the native kore.k's answer there
// is no end the entry states, and the document waits for that ruling. Such a program is named on
// stdout as waiting, and `--check` names a `kore-k.toml` beside it as unwritten.
// Outside that rule, an entry whose end kore.k does not reach yet, because it answers `unsupported`
// there, is written as any other: its document states the entry's end, and native/FLOW.toml states
// what kore.k reaches today in the program's expectation waiver (`[[waiver]] check = "expectation"`,
// its `reaches`), with the work that closes it as its `ticket`.
//
// An `open` end is one id or a list of ids, a set (../SCHEMA.md 2.3); either is written as
// kore.k's `open(S)`, S the ground K Set of the ids as Strings, each once, in code-unit order. A
// `nomodel` end is written `nomodel("<id>")`.
// The answer term (done, open, nomodel, refused, unsupported) is built from its parts by the binding
// (kastApply, kastToken) and printed by it (printKast), and the printed text is checked to read
// back as that term (parseKast, kastFirstDifference); a final pattern is read by kore.k's grammar
// through the binding. No K or KORE is composed or read here as text.
//
// The hypotheses (kore.k section 14). Every document binds READINGS, a KORE pattern
// readings{}("kk:<entry>#<reading>", ..), one string literal per hypothesis in code-unit order,
// built as typed KORE JSON and printed by the binding (printKore), then checked to read at
// KorePattern by kore.k's grammar and to hold exactly those strings as the binding reads them back
// (parseKore). An entry and a malformed program bind readings{}(), the empty set: the strict run. A
// control may declare hypotheses in end.toml, the key `readings`, a list of hypothesis ids; without
// it the control binds readings{}(). Each id is looked up whole in the read-table
// native/READINGS.toml (READINGS_TABLE), whose rows are first checked against their catalogue
// entries: the id is "kk:" + entry + "#" + reading, composed from the row's fields, and the reading
// is one of the entry's [[reading]] names. Then, by name:
//   - UNKNOWN_HYPOTHESIS: an id of no row, or an id listed twice, is refused: nothing is written,
//     exit 2. A hypothesis is never passed and ignored.
//   - READINGS_INADMISSIBLE: two ids whose rows name one open point (`point`, compared whole) are
//     inadmissible together; the program is not run, and no document is written. A control whose
//     end is `unsupported = "KK-READINGS-INADMISSIBLE"` states exactly that: it is named on stdout
//     as refused, and `--check` names a `kore-k.toml` beside it as unwritten. Any other end with
//     such readings, or that end with admissible readings, is refused (exit 2).
// `--self-test` reads the read-table alone (no binding) and checks those rules on fixed cases: an
// unknown id, a t411 id, an id listed twice, two readings of one point, each reading alone, none.
// Exit 0 when every case comes out as stated, 1 otherwise.
//
// With --check it writes nothing: it builds every document again and compares it byte for byte
// with the file, and also names a `kore-k.toml` it would not write. Exit 0 when all agree, 1 when
// one differs, 2 on a usage error or a program it cannot read.
//
// TOML is read by Python's tomllib (`python3 -I`), plumbing over the documents' structured data;
// both runtimes read it the same way.

import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

type Kast = unknown;
interface Binding {
  KoreDefinition: { parse(source: string): { moduleNames(): string[] } };
  RunnableDefinition: {
    open(directory: string): {
      mainModule: string;
      syntaxModule: string;
      parseProgram(text: string, options: { sort: string }): { kast: Kast };
    };
  };
  kastApply(label: string, args: Kast[]): Kast;
  kastToken(text: string, sort: string): Kast;
  kastFirstDifference(left: Kast, right: Kast): unknown;
  printKast(kast: Kast): string;
  parseKast(source: string): { kast: Kast };
  parseKore(source: string): { kore: { term: KorePattern } };
  printKore(kore: { format: "KORE"; version: 1; term: KorePattern }): string;
}

// Typed KORE JSON v1 as the binding gives it; only the tags and the arguments of an application
// are read here, and the value of a string literal as the binding decoded it.
type KorePattern = { tag: string; name?: string; sorts?: unknown[]; args?: KorePattern[]; value?: string };

// The rule that leaves a program unwritten (the head of this file).
const CONDITIONED_END_WAITS =
  "a conditioned finals end waits for the normal-form ruling (../SCHEMA.md 2.3, \"The patterns\")";

// The rule that reads the control programs (the head of this file), and their directory.
const CONTROLS_ARGUE_THEIR_END =
  "a control is no catalogue entry: end.toml states its end by hand and argues it from the entries' rulings";
const CONTROLS_DIR = "native/controls";
// The directories whose `kore-k.toml` this file writes, for `--check`'s unwritten files.
const PROGRAM_DIRS = ["texts", "malformed", CONTROLS_DIR];

// The rules of the hypotheses (the head of this file), the read-table, and the ticket of an
// inadmissible set.
const UNKNOWN_HYPOTHESIS = "a hypothesis of no row of native/READINGS.toml is refused, never passed and ignored";
const READINGS_INADMISSIBLE = "two hypotheses of one open point are inadmissible together: the program is not run";
const READINGS_TABLE = "native/READINGS.toml";
const TICKET_INADMISSIBLE = "KK-READINGS-INADMISSIBLE";
// The head of the READINGS pattern (kore.k section 14).
const READINGS_SYMBOL = "readings";

// A term: an application of symbols to terms, a variable, or a domain value. Any other node is a
// connective, and a finals pattern holding one carries a condition.
function isTerm(p: KorePattern): boolean {
  if (p.tag === "App") return (p.args ?? []).every(isTerm);
  return p.tag === "EVar" || p.tag === "DV";
}

// `open` is one id or a set of ids (../SCHEMA.md 2.3), held here as the ids once each, sorted by
// code unit; `nomodel` names the settled entry ruling an inconsistency the run reaches.
interface End {
  finals?: string[];
  open?: string[];
  nomodel?: string;
  refused?: string;
  unsupported?: string;
}

const FULL_ID = /^kk:t[0-9]+(-[a-z0-9]+)+$/;

interface Program {
  id: string;          // the program's directory, relative to the corpus root
  source: string;      // where its end is stated, relative to the corpus root
  text: string;        // the `.kore` file, relative to the program's directory
  module: string;
  end: End;
  readings: string[];  // the hypotheses, admitted, in code-unit order; [] for the strict run
  argument?: string;   // a control's, CONTROLS_ARGUE_THEIR_END
}

class Refusal extends Error {}

const corpusRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..", "..");

function usage(message: string): never {
  process.stderr.write(`expect.ts: ${message}\n`);
  process.stderr.write("usage: expect.ts --binding BINDING --definition DIR [--check] | expect.ts --self-test\n");
  process.exit(2);
}

function readToml(file: string): Record<string, unknown> {
  const script = "import json, sys, tomllib\nwith open(sys.argv[1], 'rb') as f:\n    json.dump(tomllib.load(f), sys.stdout)\n";
  return JSON.parse(execFileSync("python3", ["-I", "-c", script, file], { encoding: "utf8" }));
}

function table(value: unknown, where: string): Record<string, unknown> {
  if (typeof value !== "object" || value === null || Array.isArray(value)) throw new Refusal(`${where}: not a table`);
  return value as Record<string, unknown>;
}

function endOf(value: unknown, where: string): End {
  const t = table(value, where);
  const keys = Object.keys(t);
  if (keys.length !== 1) throw new Refusal(`${where}: exactly one of finals, open, nomodel, refused, unsupported, found ${JSON.stringify(keys)}`);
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
  if (key === "nomodel" || key === "refused") {
    if (typeof v !== "string" || !FULL_ID.test(v)) throw new Refusal(`${where}.${key}: not a full catalogue id`);
    return key === "nomodel" ? { nomodel: v } : { refused: v };
  }
  if (key === "unsupported") {
    if (typeof v !== "string" || !/^[A-Z][A-Z0-9]*(-[A-Z0-9]+)+$/.test(v)) throw new Refusal(`${where}.unsupported: not a ticket name`);
    return { unsupported: v };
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

// One row of the read-table: the hypothesis id and the open point it is of, each a whole name.
interface Hypothesis {
  id: string;
  point: string;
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
    const { id, entry, reading, point } = row as Record<string, string>;
    if (id !== `kk:${entry}#${reading}`) throw new Refusal(`${where}: id is not "kk:" + entry + "#" + reading`);
    if (out.has(id)) throw new Refusal(`${where}: ${id} listed twice`);
    const entryFile = path.join(corpusRoot, "texts", entry, "entry.toml");
    if (!fs.existsSync(entryFile)) throw new Refusal(`${where}: no catalogue entry texts/${entry}`);
    const e = readToml(entryFile);
    if (e.id !== entry) throw new Refusal(`${where}: texts/${entry}/entry.toml has another id`);
    const names = Array.isArray(e.reading) ? (e.reading as Record<string, unknown>[]).map((r) => r?.name) : [];
    if (!names.includes(reading)) throw new Refusal(`${where}: ${reading} is no [[reading]] name of texts/${entry}`);
    out.set(id, { id, point });
  });
  return out;
}

// The hypotheses a program declares, checked against the read-table: the ids admitted, in code-unit
// order, or `inadmissible` where two name one point. An unknown id, or one listed twice, is refused
// (UNKNOWN_HYPOTHESIS).
type Readings = { readings: string[] } | { inadmissible: string };

function classify(tableOf: Map<string, Hypothesis>, value: unknown, where: string): Readings {
  if (!Array.isArray(value) || !value.every((v) => typeof v === "string")) throw new Refusal(`${where}: not a list of hypothesis ids`);
  const ids = value as string[];
  const points = new Map<string, string>();
  const seen = new Set<string>();
  let clash: string | undefined;
  for (const id of ids) {
    if (seen.has(id)) throw new Refusal(`${where}: ${id} listed twice (${UNKNOWN_HYPOTHESIS})`);
    seen.add(id);
    const row = tableOf.get(id);
    if (row === undefined) throw new Refusal(`${where}: unknown hypothesis ${id} (${UNKNOWN_HYPOTHESIS})`);
    const other = points.get(row.point);
    if (other !== undefined && clash === undefined) clash = `${other} and ${id} are of one open point, ${row.point}`;
    points.set(row.point, id);
  }
  if (clash !== undefined) return { inadmissible: clash };
  return { readings: [...ids].sort() };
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

// Whether an end waits under CONDITIONED_END_WAITS: a finals pattern that is no term.
function conditioned(binding: Binding, end: End, where: string): boolean {
  return (end.finals ?? []).some((p, i) => {
    let term: KorePattern;
    try {
      term = binding.parseKore(p).kore.term;
    } catch (e) {
      throw new Refusal(`${where}.finals[${i}]: the binding does not read it as KORE: ${e}`);
    }
    return !isTerm(term);
  });
}

// The programs: entries with an end, then malformed programs with end.toml, then the controls, each
// sorted by name. `waiting` receives the program directories CONDITIONED_END_WAITS leaves unwritten,
// each with the rule; `refused` the controls READINGS_INADMISSIBLE leaves unwritten, each with why.
function programs(binding: Binding, readingsOf: Map<string, Hypothesis>, waiting: Map<string, string>, refused: Map<string, string>): Program[] {
  const out: Program[] = [];
  for (const name of sortedDirs("texts")) {
    const id = `texts/${name}`;
    const entryFile = path.join(corpusRoot, id, "entry.toml");
    if (!fs.existsSync(entryFile)) continue;
    const entry = readToml(entryFile);
    const kore = (table(entry.ruling ?? {}, `${id}/entry.toml ruling`).kore);
    if (kore === undefined) continue;
    const end = table(kore, `${id}/entry.toml ruling.kore`).end;
    if (end === undefined) continue;
    const files = table(entry.text ?? {}, `${id}/entry.toml text`).files;
    if (!Array.isArray(files) || files.length !== 1 || typeof files[0] !== "string" || !files[0].endsWith(".kore")) {
      throw new Refusal(`${id}/entry.toml: an end needs one .kore file in [text].files`);
    }
    const modules = binding.KoreDefinition.parse(read(path.join(id, files[0]))).moduleNames();
    if (modules.length !== 1) throw new Refusal(`${id}/${files[0]}: ${modules.length} modules; the module is the text's one module`);
    const where = `${id}/entry.toml ruling.kore.end`;
    const parsed = endOf(end, where);
    if (conditioned(binding, parsed, where)) {
      waiting.set(id, CONDITIONED_END_WAITS);
      continue;
    }
    out.push({ id, source: `${id}/entry.toml`, text: files[0], module: modules[0], end: parsed, readings: [] });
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
    const modules = binding.KoreDefinition.parse(read(path.join(id, text))).moduleNames();
    if (!modules.includes(doc.module)) throw new Refusal(`${id}/${text}: no module ${doc.module}`);
    const where = `${id}/end.toml end`;
    const parsed = endOf(doc.end, where);
    if (conditioned(binding, parsed, where)) {
      waiting.set(id, CONDITIONED_END_WAITS);
      continue;
    }
    out.push({ id, source: `${id}/end.toml`, text, module: doc.module, end: parsed, readings: [] });
  }
  for (const name of sortedDirs(CONTROLS_DIR)) {
    const id = `${CONTROLS_DIR}/${name}`;
    const endFile = path.join(corpusRoot, id, "end.toml");
    if (!fs.existsSync(endFile)) continue;
    const doc = readToml(endFile);
    const keys = Object.keys(doc).sort();
    if (JSON.stringify(keys) !== JSON.stringify(["argument", "end", "module"]) && JSON.stringify(keys) !== JSON.stringify(["argument", "end", "module", "readings"])) {
      throw new Refusal(`${id}/end.toml: keys must be module, end and argument (${CONTROLS_ARGUE_THEIR_END}), and optionally readings, found ${JSON.stringify(keys)}`);
    }
    if (typeof doc.module !== "string") throw new Refusal(`${id}/end.toml: module is not a string`);
    if (typeof doc.argument !== "string" || doc.argument.trim() === "") throw new Refusal(`${id}/end.toml: argument is not a non-empty string`);
    const text = `${name}.kore`;
    const modules = binding.KoreDefinition.parse(read(path.join(id, text))).moduleNames();
    if (!modules.includes(doc.module)) throw new Refusal(`${id}/${text}: no module ${doc.module}`);
    const where = `${id}/end.toml end`;
    const parsed = endOf(doc.end, where);
    const hyps = classify(readingsOf, doc.readings ?? [], `${id}/end.toml readings`);
    const statesInadmissible = parsed.unsupported === TICKET_INADMISSIBLE;
    if ("inadmissible" in hyps) {
      if (!statesInadmissible) throw new Refusal(`${id}/end.toml: ${hyps.inadmissible} (${READINGS_INADMISSIBLE}), so its end is unsupported = "${TICKET_INADMISSIBLE}"`);
      refused.set(id, `${TICKET_INADMISSIBLE}: ${hyps.inadmissible}`);
      continue;
    }
    if (statesInadmissible) throw new Refusal(`${id}/end.toml: its end is ${TICKET_INADMISSIBLE}, but its readings are admissible`);
    if (conditioned(binding, parsed, where)) {
      waiting.set(id, CONDITIONED_END_WAITS);
      continue;
    }
    out.push({ id, source: `${id}/end.toml`, text, module: doc.module, end: parsed, readings: hyps.readings, argument: doc.argument.trim() });
  }
  return out;
}

function read(relative: string): string {
  const file = path.join(corpusRoot, relative);
  if (!fs.existsSync(file)) throw new Refusal(`${relative}: no such file`);
  return fs.readFileSync(file, "utf8");
}

// The content of kore.k's answer cell for an end, as a term.
function answerTerm(binding: Binding, kore: ReturnType<Binding["RunnableDefinition"]["open"]>, end: End, where: string): Kast {
  const str = (id: string): Kast => binding.kastToken(`"${id}"`, "String");
  // A ground K Set of the items, in their order: no frame, each item once.
  const setOf = (items: Kast[]): Kast => {
    let set: Kast = binding.kastApply(".Set", []);
    for (let i = items.length - 1; i >= 0; i--) set = i === items.length - 1 ? items[i] : binding.kastApply("_Set_", [items[i], set]);
    return set;
  };
  let answer: Kast;
  if (end.finals !== undefined) {
    const items = end.finals.map((p, i) => {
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
    answer = binding.kastApply("nomodel", [str(end.nomodel)]);
  } else if (end.refused !== undefined) {
    answer = binding.kastApply("refused", [str(end.refused)]);
  } else {
    answer = binding.kastApply("unsupported", [str(end.unsupported as string)]);
  }
  return answer;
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
  const term = answerTerm(binding, kore, p.end, p.source);
  const content = binding.printKast(term);
  if (binding.kastFirstDifference(binding.parseKast(content).kast, term) !== null) {
    throw new Refusal(`${p.id}: the printed answer does not read back as the term built`);
  }
  const readings = readingsText(binding, kore, p.readings, `${p.source} readings`);
  const toml = (s: string): string => JSON.stringify(s);   // a TOML basic string
  const argument = p.argument === undefined
    ? []
    : [`#`, `# Why this end (end.toml's argument, by native/tools/expect.ts's rule CONTROLS_ARGUE_THEIR_END):`, ...p.argument.split("\n").map((l) => `#   ${l}`)];
  return [
    `# A kink case of the native kore.k (native/FLOW.toml): ${p.id}.`,
    `# Its text, its start, the module whose theory is read, the hypotheses, and the answer cell kore.k must end with.`,
    `# Written by native/tools/expect.ts from ${path.basename(p.source)}; do not edit it by hand.`,
    ...argument,
    ``,
    `[inputs]`,
    `DEF = { "$file" = ${toml(p.text)} }`,
    `PGM = { "$file" = "start.kore" }`,
    `MODULE = ${toml(p.module)}`,
    `READINGS = ${toml(readings)}`,
    ``,
    `[expect]`,
    `ends = [{ cells = { answer = ${toml(content)} } }]`,
    ``,
  ].join("\n");
}

// ---------------------------------------------------------------- --self-test

// The rules UNKNOWN_HYPOTHESIS and READINGS_INADMISSIBLE on fixed cases, against the read-table.
// Each case: the ids, and what classify must give: the admitted ids, "inadmissible", or "refused".
function selfTest(): number {
  const tableOf = readingsTable();
  const blocks = "kk:t03-applied-rule-blocks#applied-blocks";
  const noBlock = "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block";
  const cases: [string, string[], string[] | "inadmissible" | "refused"][] = [
    ["none: the strict run", [], []],
    ["applied-blocks alone", [blocks], [blocks]],
    ["undefined-rhs-does-not-block alone", [noBlock], [noBlock]],
    ["both readings of t03's point", [blocks, noBlock], "inadmissible"],
    ["both readings, the other order", [noBlock, blocks], "inadmissible"],
    ["a reading of kk:t411, in no row", ["kk:t411-rewrite-free-set-variable#model-condition"], "refused"],
    ["a reading t03 does not have", ["kk:t03-applied-rule-blocks#blocks"], "refused"],
    ["an unknown id beside a known one", [blocks, "kk:t214-eq-nonexec-owise#in-order"], "refused"],
    ["one id listed twice", [blocks, blocks], "refused"],
  ];
  let failed = 0;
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
  process.stdout.write(`${cases.length} cases, ${failed} failed\n`);
  return failed === 0 ? 0 : 1;
}

function main(): number {
  const args = process.argv.slice(2);
  let bindingPath: string | undefined;
  let definition: string | undefined;
  let check = false;
  let self = false;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--binding") bindingPath = args[++i];
    else if (args[i] === "--definition") definition = args[++i];
    else if (args[i] === "--check") check = true;
    else if (args[i] === "--self-test") self = true;
    else usage(`unknown argument ${args[i]}`);
  }
  if (self) {
    if (bindingPath !== undefined || definition !== undefined || check) usage("--self-test takes no other argument");
    try {
      return selfTest();
    } catch (e) {
      if (e instanceof Refusal) {
        process.stderr.write(`expect.ts: ${e.message}\n`);
        return 2;
      }
      throw e;
    }
  }
  if (bindingPath === undefined || definition === undefined) usage("--binding and --definition are required");
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
  const kore = binding.RunnableDefinition.open(path.resolve(definition));
  if (kore.mainModule !== "KORE-NATIVE" || kore.syntaxModule !== "KORE-NATIVE-SYNTAX") {
    usage(`${definition} is ${kore.mainModule} over ${kore.syntaxModule}, not KORE-NATIVE over KORE-NATIVE-SYNTAX`);
  }
  let progs: Program[];
  const docs = new Map<string, string>();
  const waiting = new Map<string, string>();
  const refused = new Map<string, string>();
  try {
    progs = programs(binding, readingsTable(), waiting, refused);
    for (const p of progs) docs.set(`${p.id}/kore-k.toml`, documentOf(binding, kore, p));
  } catch (e) {
    if (e instanceof Refusal) {
      process.stderr.write(`expect.ts: ${e.message}\n`);
      return 2;
    }
    throw e;
  }
  for (const [id, why] of waiting) process.stdout.write(`waiting: ${id} (${why})\n`);
  for (const [id, why] of refused) process.stdout.write(`refused: ${id} (${why})\n`);
  const counts = `${waiting.size} waiting, ${refused.size} refused`;
  if (!check) {
    for (const [file, text] of docs) fs.writeFileSync(path.join(corpusRoot, file), text);
    process.stdout.write(`wrote ${docs.size} documents, ${counts}\n`);
    return 0;
  }
  let differ = 0;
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
      const file = `${dir}/${name}/kore-k.toml`;
      if (fs.existsSync(path.join(corpusRoot, file)) && !docs.has(file)) {
        const why = waiting.get(`${dir}/${name}`) ?? refused.get(`${dir}/${name}`) ?? "no end states it";
        process.stdout.write(`unwritten: ${file} (${why})\n`);
        differ++;
      }
    }
  }
  process.stdout.write(`${docs.size} documents, ${differ} differ, ${counts}\n`);
  return differ === 0 ? 0 : 1;
}

process.exit(main());
