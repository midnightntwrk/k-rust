// The errata differential (BOUNDALIAS, KQUALITY item 2): kore.k's erratum verdict against k-rust-kore's,
// per text, over the controls.
//
//   node native/tools/errata-differential.ts --binding BINDING --definition DIR [--only PREFIX]...
//        [--shard I/N] [--check]
//
// BINDING is the napi binding's entry (crates/k-rust-napi/dist/index.js of a built checkout); DIR is
// `krust kcompile native/kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`,
// as for native/tools/expect.ts. --only keeps the controls whose directory name starts with PREFIX
// (repeatable); --shard I/N keeps every Nth distinct text from the Ith (0-based), so that N processes
// split one sweep.
//
// Errata recognition is written twice: in kore.k (erratumOf and its helpers, read where aliasRead
// computes keptAxioms and errataCheck) and in Rust (k-rust-kore's errata matcher, which the boundary
// checker and krust's emission read; the binding's erratumSentences). This tool holds the two to the
// same answer on every control text, one run of kore.k per distinct (text, module) pair.
//
// kore.k's side is observed, never recomputed: the compiled definition runs in krust's backend through
// the binding (createBackend, executeObserved) from the control's own inputs ($DEF, $PGM, $MODULE,
// $READINGS of its kore-k.toml), stopping at the first start-read-expanded or start-read-stopped step,
// which follows aliasRead. The run observes the rules labelled errata-kept, errata-left-out and
// errata-ticket (kore.k, beside keptAxioms and errataCheck), each evaluated once per axiom of the
// theory read, as its aliases expand it: kept (erratumOf gives ""), left out (an entry's id) or a
// ticket. The initial state is initGeneratedTopCell applied to the map of the four configuration
// variables, each value boxed as the compiled definition's init cells unbox it (#KConfigValue of a K
// sequence of the value's injection into KItem); each value is the binding's parse of the input at
// its sort (RunnableDefinition.programKore), and every term is typed KORE JSON whose symbols are the
// definition's own declarations. No KORE or K text is read or written here.
//
// k-rust-kore's side is erratumSentences(text, module): the sentences its matcher names, by entry.
//
// The comparison is by count: kore.k's left-out evaluations against the sentences Rust names, and no
// ticket. It does not tell which sentences, or by which entry kore.k left them out (erratumOf is
// evaluated in rule conditions, which the backend does not observe); a count that agrees over the
// corpus is evidence, not proof, that the two name the same sentences. A text whose run does not
// reach startRead (kore.k refuses or sticks before the theory is read) gives kore.k no verdict, and one
// erratumSentences refuses (a $MODULE the text does not declare) gives Rust none: each is listed
// apart, not compared. Evaluation observations are diagnostic (EvaluationObservation): a
// backend that evaluated one application twice would count it twice, and the tool would report a
// disagreement, never hide one.
//
// Output: one JSON line per text ({id, korek: {kept, leftOut, ticket}, rust: {entry: n}, agree} or
// {id, reached: false, leaves} or {id, error}), then a summary line on stderr. Exit 0 without --check;
// with --check, 1 on a disagreement or an error; 2 on a usage error or a definition the tool cannot
// load (a missing label among them).

import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { readToml } from "../n3/n3.ts";

function usage(message: string): never {
  process.stderr.write(`errata-differential.ts: ${message}\n`);
  process.stderr.write("usage: errata-differential.ts --binding BINDING --definition DIR [--only PREFIX]... [--shard I/N] [--check]\n");
  process.exit(2);
}
function fail(message: string): never {
  process.stderr.write(`errata-differential.ts: ${message}\n`);
  process.exit(2);
}

let bindingPath: string | undefined;
let definition: string | undefined;
let check = false;
let shard = { index: 0, count: 1 };
const only: string[] = [];
const argv = process.argv.slice(2);
for (let i = 0; i < argv.length; i++) {
  const a = argv[i];
  if (a === "--check") check = true;
  else if (a === "--binding" || a === "--definition" || a === "--only" || a === "--shard") {
    const v = argv[++i];
    if (v === undefined) usage(`${a} needs a value`);
    if (a === "--binding") bindingPath = v;
    else if (a === "--definition") definition = v;
    else if (a === "--only") only.push(v);
    else {
      const m = /^(\d+)\/(\d+)$/.exec(v);
      if (!m || Number(m[1]) >= Number(m[2])) usage(`--shard ${v}: not I/N with I < N`);
      shard = { index: Number(m[1]), count: Number(m[2]) };
    }
  } else usage(`unknown argument ${a}`);
}
if (bindingPath === undefined) usage("--binding is required");
if (definition === undefined) usage("--definition is required");

const NATIVE = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const CONTROLS = path.join(NATIVE, "controls");
const MODULE = "KORE-NATIVE";
const require = createRequire(import.meta.url);
let b: any, koreDef: any, backend: any, runnable: any;
try {
  b = require(path.resolve(bindingPath));
  const defText = fs.readFileSync(path.join(definition, "definition.kore"), "utf8");
  koreDef = b.KoreDefinition.parse(defText);
  backend = b.createBackend({ definitionKore: defText, moduleName: MODULE });
  runnable = b.RunnableDefinition.open(path.resolve(definition));
} catch (e) {
  fail(`cannot load the binding or ${definition}: ${e}`);
}

// The rules by their kore.k label (a compiled label is `<MODULE>.<label>`): exactly one each.
const catalog: any[] = backend.ruleCatalog(MODULE);
function labelled(label: string): string {
  const found = catalog.filter((r) => typeof r.label === "string" && (r.label === label || r.label.endsWith(`.${label}`)));
  if (found.length !== 1) fail(`the definition has ${found.length} rules labelled ${label}, not one`);
  return found[0].id;
}
const kept = labelled("errata-kept");
const leftOut = labelled("errata-left-out");
const ticket = labelled("errata-ticket");
const startRead = [labelled("start-read-expanded"), labelled("start-read-stopped")];

// The symbols the initial state applies, from the definition's declarations.
function symbolNamed(query: object): string {
  const found = koreDef.sentences({ kind: "Symbol", ...query });
  if (found.length !== 1) fail(`the definition declares ${found.length} symbols matching ${JSON.stringify(query)}, not one`);
  return found[0].sentence.name;
}
const concat = symbolNamed({ hook: "MAP.concat" });
const element = symbolNamed({ hook: "MAP.element" });
const init = symbolNamed({ name: "initGeneratedTopCell" });
const box = symbolNamed({ name: "Lbl'Hash'KConfigValue" });
const kseq = symbolNamed({ name: "kseq" });
const dotk = symbolNamed({ name: "dotk" });
const sortApp = (name: string) => ({ tag: "SortApp", name, args: [] });
const KItem = sortApp("SortKItem");
const ConfigVar = sortApp("SortKConfigVar");
const app = (name: string, args: unknown[], sorts: unknown[] = []) => ({ tag: "App", name, sorts, args });
const inj = (from: unknown, p: unknown) => app("inj", [p], [from, KItem]);
const binding = (variable: string, sort: string, value: unknown) =>
  app(element, [inj(ConfigVar, { tag: "DV", sort: ConfigVar, value: variable }), app(box, [app(kseq, [inj(sortApp(sort), value), app(dotk, [])])])]);
const parsed = (text: string, sort: string) => runnable.programKore(text, { sort }).kore.term;

// The controls: one run per distinct (text, module) pair, named by its first control.
type Program = { id: string; dir: string; def: string; pgm: string; module: string; readings: string };
const seen = new Set<string>();
const programs: Program[] = [];
for (const id of fs.readdirSync(CONTROLS).sort()) {
  if (only.length > 0 && !only.some((p) => id.startsWith(p))) continue;
  const file = path.join(CONTROLS, id, "kore-k.toml");
  if (!fs.existsSync(file)) continue;
  const inputs = (readToml<{ inputs: Record<string, unknown> }>(file)).inputs;
  const fileOf = (v: unknown) => (typeof v === "object" && v !== null && typeof (v as any)["$file"] === "string" ? (v as any)["$file"] as string : undefined);
  const def = fileOf(inputs.DEF), pgm = fileOf(inputs.PGM);
  if (def === undefined || pgm === undefined || typeof inputs.MODULE !== "string") continue;
  const key = `${fs.readFileSync(path.join(CONTROLS, id, def), "utf8")}\u0000${inputs.MODULE}`;
  if (seen.has(key)) continue;
  seen.add(key);
  const readings = typeof inputs.READINGS === "string" ? inputs.READINGS : "readings{}()";
  programs.push({ id, dir: path.join(CONTROLS, id), def, pgm, module: inputs.MODULE, readings });
}
const mine = programs.filter((_, i) => i % shard.count === shard.index);

let agreed = 0, disagreed = 0, unreached = 0, errors = 0;
for (const p of mine) {
  const row: any = { id: p.id };
  try {
    const text = fs.readFileSync(path.join(p.dir, p.def), "utf8");
    const entries = [
      binding("$DEF", "SortKoreDefinition", parsed(text, "KoreDefinition")),
      binding("$PGM", "SortKorePattern", parsed(fs.readFileSync(path.join(p.dir, p.pgm), "utf8"), "KorePattern")),
      binding("$MODULE", "SortKoreId", parsed(p.module, "KoreId")),
      binding("$READINGS", "SortKorePattern", parsed(p.readings, "KorePattern")),
    ];
    const map = entries.reduce((a, e) => app(concat, [a, e]));
    const start = backend.simplify({ state: { format: "KORE", version: 1, term: app(init, [map]) }, moduleName: MODULE }).state;
    const run = backend.executeObserved({ state: start, moduleName: MODULE, cutPointRules: startRead }, { rules: [kept, leftOut, ticket] });
    const leaf = run.leaves.length === 1 && run.leaves[0].reason === "cut-point" ? run.leaves[0] : null;
    if (leaf === null) {
      Object.assign(row, { reached: false, leaves: run.leaves.map((l: any) => l.reason) });
      unreached++;
    } else {
      const count = (id: string) => (leaf.observations ?? []).filter((ev: any) => ev.kind === "evaluation" && ev.rule === id).length;
      const korek = { kept: count(kept), leftOut: count(leftOut), ticket: count(ticket) };
      const rust: Record<string, number> = {};
      let sentences: any[];
      try {
        sentences = b.erratumSentences(text, p.module);
      } catch (e) {
        // No theory for k-rust-kore to read ($MODULE names no module of the text, say): not compared.
        Object.assign(row, { korek, rustRefused: String(e instanceof Error ? e.message : e).slice(0, 200) });
        unreached++;
        process.stdout.write(`${JSON.stringify(row)}\n`);
        continue;
      }
      for (const s of sentences) rust[s.entry] = (rust[s.entry] ?? 0) + 1;
      const named = Object.values(rust).reduce((a, n) => a + n, 0);
      const agree = korek.leftOut === named && korek.ticket === 0;
      Object.assign(row, { korek, rust, agree });
      if (agree) agreed++;
      else disagreed++;
    }
  } catch (e) {
    row.error = String(e instanceof Error ? e.message : e).slice(0, 300);
    errors++;
  }
  process.stdout.write(`${JSON.stringify(row)}\n`);
}
process.stderr.write(`errata-differential: ${mine.length} texts, ${agreed} agree, ${disagreed} disagree, ${unreached} not compared, ${errors} errors\n`);
process.exit(check && (disagreed > 0 || errors > 0) ? 1 : 0);
