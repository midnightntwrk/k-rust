// KC-3, the expectation writer of the native kore.k (WAVE0-PLAN P4).
//
//   bun  native/tools/expect.ts --binding BINDING --definition DIR [--check]
//   node native/tools/expect.ts --binding BINDING --definition DIR [--check]
//
// BINDING is the napi binding's entry, crates/k-rust-napi/dist/index.js of a checkout that holds
// the built binding. DIR is `krust kcompile native/kore.k --main-module KORE-NATIVE
// --syntax-module KORE-NATIVE-SYNTAX -o DIR`: kore.k's own grammar, through which the binding
// reads a final pattern at sort KorePattern and a module name at sort KoreId.
//
// For each program of slice 1 it writes the kink case document `kore-k.toml` beside the program,
// which native/FLOW.toml reads: its inputs (DEF the text, PGM the start, MODULE the module whose
// theory is read) and the end it expects, `[expect] ends`, as the content of kore.k's answer cell:
// `{ cells = { answer = "<content>" } }`, the answer cell holding that content and every other
// cell left out.
//   - texts/<id>/: every catalogue entry with `[ruling.kore].end` (../SCHEMA.md 2.3). Its text is
//     the one `.kore` file of `[text].files`, its start `start.kore`, its module the text's one
//     module.
//   - malformed/<id>/: every malformed program with `end.toml`, which holds by hand its module and
//     its end, in `[end]`, in the form of `[ruling.kore].end`. Its text is `<id>.kore`.
//   - native/controls/<id>/: every control program with `end.toml`, by the rule named
//     CONTROLS_ARGUE_THEIR_END below: as a malformed program's, with a third key `argument`.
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
// A second rule leaves programs unwritten by name (`UNSUPPORTED_WAITS`): each entry of
// UNSUPPORTED_WAITING, with the ticket of the construct kore.k does not cover in it. kore.k answers
// `unsupported(<ticket>)` there, which is no end the entry states, and a kink expectation is met or
// unmet with no class of its own for an unsupported answer, so an unsupported program would count
// as unmet, or, with its end replaced by the refusal, as met. Neither is the ruling. The program
// waits instead, named on stdout with its ticket and counted apart from the programs that run,
// until kore.k covers the construct and the entry is taken off the list. A listed entry that states
// no end, or is no directory, is refused, so the list cannot outlive its entries.
//
// The answer term (done, open, refused, unsupported) is built from its parts by the binding
// (kastApply, kastToken) and printed by it (printKast), and the printed text is checked to read
// back as that term (parseKast, kastFirstDifference); a final pattern is read by kore.k's grammar
// through the binding. No K or KORE is composed or read here as text.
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
}

// Typed KORE JSON v1 as the binding gives it; only the tags and the arguments of an application
// are read here.
type KorePattern = { tag: string; args?: KorePattern[] };

// The rule that leaves a program unwritten (the head of this file).
const CONDITIONED_END_WAITS =
  "a conditioned finals end waits for the normal-form ruling (../SCHEMA.md 2.3, \"The patterns\")";

// The rule that leaves the listed programs unwritten (the head of this file), and the list: each
// program directory with the ticket of the construct the native kore.k does not cover there.
const UNSUPPORTED_WAITS =
  "kore.k answers unsupported there, which is no end the entry states; the program waits for the ticket";
// t425 and t426: an equation axiom of a function symbol, evaluated by the run d => f(a); kore.k
// refuses a function symbol in a rule (README.md, "Unsupported, KK-WAVE0-S2") and answers
// unsupported("KK-WAVE0-S2") on both (kink-flow coverage, T12-RERULE, 2026-11-25).
const UNSUPPORTED_WAITING: ReadonlyMap<string, string> = new Map([
  ["texts/t425-eq-owise-beside-another-priority", "KK-WAVE0-S2"],
  ["texts/t426-eq-owise-beside-numbered-sibling", "KK-WAVE0-S2"],
]);

// The rule that reads the control programs (the head of this file), and their directory.
const CONTROLS_ARGUE_THEIR_END =
  "a control is no catalogue entry: end.toml states its end by hand and argues it from the entries' rulings";
const CONTROLS_DIR = "native/controls";
// The directories whose `kore-k.toml` this file writes, for `--check`'s unwritten files.
const PROGRAM_DIRS = ["texts", "malformed", CONTROLS_DIR];

// A term: an application of symbols to terms, a variable, or a domain value. Any other node is a
// connective, and a finals pattern holding one carries a condition.
function isTerm(p: KorePattern): boolean {
  if (p.tag === "App") return (p.args ?? []).every(isTerm);
  return p.tag === "EVar" || p.tag === "DV";
}

interface End {
  finals?: string[];
  open?: string;
  refused?: string;
  unsupported?: string;
}

interface Program {
  id: string;          // the program's directory, relative to the corpus root
  source: string;      // where its end is stated, relative to the corpus root
  text: string;        // the `.kore` file, relative to the program's directory
  module: string;
  end: End;
  argument?: string;   // a control's, CONTROLS_ARGUE_THEIR_END
}

class Refusal extends Error {}

const corpusRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..", "..");

function usage(message: string): never {
  process.stderr.write(`expect.ts: ${message}\n`);
  process.stderr.write("usage: expect.ts --binding BINDING --definition DIR [--check]\n");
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
  if (keys.length !== 1) throw new Refusal(`${where}: exactly one of finals, open, refused, unsupported, found ${JSON.stringify(keys)}`);
  const key = keys[0];
  const v = t[key];
  if (key === "finals") {
    if (!Array.isArray(v) || !v.every((p) => typeof p === "string")) throw new Refusal(`${where}.finals: not a list of strings`);
    return { finals: v as string[] };
  }
  if (key === "open" || key === "refused") {
    if (typeof v !== "string" || !/^kk:t[0-9]+(-[a-z0-9]+)+$/.test(v)) throw new Refusal(`${where}.${key}: not a full catalogue id`);
    return key === "open" ? { open: v } : { refused: v };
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

// The programs: entries with an end, then malformed programs with end.toml, each sorted by name.
// `waiting` receives the program directories CONDITIONED_END_WAITS and UNSUPPORTED_WAITS leave
// unwritten, each with the rule and, for UNSUPPORTED_WAITS, the ticket.
function programs(binding: Binding, waiting: Map<string, string>): Program[] {
  const out: Program[] = [];
  const listed = new Set<string>();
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
    const ticket = UNSUPPORTED_WAITING.get(id);
    if (ticket !== undefined) {
      listed.add(id);
      waiting.set(id, `${UNSUPPORTED_WAITS}: ${ticket}`);
      continue;
    }
    if (conditioned(binding, parsed, where)) {
      waiting.set(id, CONDITIONED_END_WAITS);
      continue;
    }
    out.push({ id, source: `${id}/entry.toml`, text: files[0], module: modules[0], end: parsed });
  }
  for (const id of UNSUPPORTED_WAITING.keys()) {
    if (!listed.has(id)) throw new Refusal(`${id}: listed by UNSUPPORTED_WAITS but no entry there states an end`);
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
    out.push({ id, source: `${id}/end.toml`, text, module: doc.module, end: parsed });
  }
  for (const name of sortedDirs(CONTROLS_DIR)) {
    const id = `${CONTROLS_DIR}/${name}`;
    const endFile = path.join(corpusRoot, id, "end.toml");
    if (!fs.existsSync(endFile)) continue;
    const doc = readToml(endFile);
    const keys = Object.keys(doc).sort();
    if (JSON.stringify(keys) !== JSON.stringify(["argument", "end", "module"])) {
      throw new Refusal(`${id}/end.toml: keys must be module, end and argument (${CONTROLS_ARGUE_THEIR_END}), found ${JSON.stringify(keys)}`);
    }
    if (typeof doc.module !== "string") throw new Refusal(`${id}/end.toml: module is not a string`);
    if (typeof doc.argument !== "string" || doc.argument.trim() === "") throw new Refusal(`${id}/end.toml: argument is not a non-empty string`);
    const text = `${name}.kore`;
    const modules = binding.KoreDefinition.parse(read(path.join(id, text))).moduleNames();
    if (!modules.includes(doc.module)) throw new Refusal(`${id}/${text}: no module ${doc.module}`);
    const where = `${id}/end.toml end`;
    const parsed = endOf(doc.end, where);
    if (conditioned(binding, parsed, where)) {
      waiting.set(id, CONDITIONED_END_WAITS);
      continue;
    }
    out.push({ id, source: `${id}/end.toml`, text, module: doc.module, end: parsed, argument: doc.argument.trim() });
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
  let answer: Kast;
  if (end.finals !== undefined) {
    const items = end.finals.map((p, i) => {
      try {
        return binding.kastApply("SetItem", [kore.parseProgram(p, { sort: "KorePattern" }).kast]);
      } catch (e) {
        throw new Refusal(`${where}.finals[${i}]: kore.k's grammar does not read it at KorePattern: ${e}`);
      }
    });
    let set: Kast = binding.kastApply(".Set", []);
    for (let i = items.length - 1; i >= 0; i--) set = i === items.length - 1 ? items[i] : binding.kastApply("_Set_", [items[i], set]);
    answer = binding.kastApply("done", [set]);
  } else if (end.open !== undefined) {
    answer = binding.kastApply("open", [str(end.open)]);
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
  const toml = (s: string): string => JSON.stringify(s);   // a TOML basic string
  const argument = p.argument === undefined
    ? []
    : [`#`, `# Why this end (end.toml's argument, by native/tools/expect.ts's rule CONTROLS_ARGUE_THEIR_END):`, ...p.argument.split("\n").map((l) => `#   ${l}`)];
  return [
    `# A kink case of the native kore.k (native/FLOW.toml): ${p.id}.`,
    `# Its text, its start, the module whose theory is read, and the answer cell kore.k must end with.`,
    `# Written by native/tools/expect.ts from ${path.basename(p.source)}; do not edit it by hand.`,
    ...argument,
    ``,
    `[inputs]`,
    `DEF = { "$file" = ${toml(p.text)} }`,
    `PGM = { "$file" = "start.kore" }`,
    `MODULE = ${toml(p.module)}`,
    ``,
    `[expect]`,
    `ends = [{ cells = { answer = ${toml(content)} } }]`,
    ``,
  ].join("\n");
}

function main(): number {
  const args = process.argv.slice(2);
  let bindingPath: string | undefined;
  let definition: string | undefined;
  let check = false;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--binding") bindingPath = args[++i];
    else if (args[i] === "--definition") definition = args[++i];
    else if (args[i] === "--check") check = true;
    else usage(`unknown argument ${args[i]}`);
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
  try {
    progs = programs(binding, waiting);
    for (const p of progs) docs.set(`${p.id}/kore-k.toml`, documentOf(binding, kore, p));
  } catch (e) {
    if (e instanceof Refusal) {
      process.stderr.write(`expect.ts: ${e.message}\n`);
      return 2;
    }
    throw e;
  }
  for (const [id, why] of waiting) process.stdout.write(`waiting: ${id} (${why})\n`);
  const unsupported = [...waiting.values()].filter((why) => why.startsWith(UNSUPPORTED_WAITS)).length;
  const counts = `${waiting.size} waiting (${waiting.size - unsupported} conditioned, ${unsupported} unsupported)`;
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
        const why = waiting.get(`${dir}/${name}`) ?? "no end states it";
        process.stdout.write(`unwritten: ${file} (${why})\n`);
        differ++;
      }
    }
  }
  process.stdout.write(`${docs.size} documents, ${differ} differ, ${counts}\n`);
  return differ === 0 ? 0 : 1;
}

process.exit(main());
