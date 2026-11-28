// KK-CASES, the start writer of the legacy cases' native documents (README.md, "Retired"; a8's Q1).
//
//   bun native/tools/start.ts --binding BINDING --definition DIR [--check]
//
// BINDING is the napi binding's entry (crates/k-rust-napi/dist/index.js of a checkout holding the
// built binding); DIR is kore.k's compiled grammar, as for tools/expect.ts.
//
// For every case under ../cases/ that tools/expect.ts reads (an entry.toml with [ruling.kore].end
// and a committed kompiled text, CASE_TEXTS), it writes `start.kore`: kk:t439-kompiled-start's
// ground start of the case's kompiled text at its program, as k-rust's start builder gives it
// through the binding (`KoreDefinition.kompiledStart`), at the module the case's ../kompiled.toml
// row names with --main-module and at the program `pgm.kore`, both passed to the binding whole.
// The start is `<generatedTop>(<k>(kseq(inj{S,KItem}(P), dotk)), C)`, C the value the text's own
// initGeneratedCounterCell equation states; the builder states it, nothing here composes it.
//
// Rules, by name:
// - START_READINGS: the builder names the registry readings its start takes; the start is written
//   only where they are exactly start-counter = initializer-value, the reading the registry decides
//   and that is discharged where the start is written (README.md, t439's start-counter). Any other
//   list is a refusal of the case, never a start written under a reading the document does not name.
// - START_READS_AT_PATTERN: the start is read at KorePattern by kore.k's grammar (DIR), as kink reads
//   the document's PGM; a start it does not read is a refusal.
// - START_PER_TEXT: a case with an llvm text beside its haskell text has one start.kore for both, so
//   the start the builder gives at each text must be one term, compared through the binding
//   (`kastFirstDifference` of the two read at KorePattern); where they differ the case is refused.
// - START_REFUSED: where the builder throws a KompiledStartError, the case is named on stdout with
//   the refusal's cause and message and its start is not written; tools/expect.ts then names it
//   waiting (START_FROM_THE_BINDING). The builder's refusal is the binding's to lift, never worked
//   around here.
// `--check` writes nothing and fails (exit 1) where a committed start.kore is missing for a case the
// builder gives a start, does not read at KorePattern, or is another term than the builder's, and
// where a start.kore stands beside a case the builder refuses. The written file is the builder's
// text followed by one line end, as every committed start.kore ends.
//
// TOML is read by Python's tomllib (`python3 -I`), plumbing over structured data, as expect.ts reads
// it. No KORE or K is read, composed or compared here as text: the binding builds, prints, reads and
// compares.

import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const corpusRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..", "..");
const CASES_DIR = "cases";
const CASE_TEXT: Record<string, string> = {
  haskell: "definition.kompile-7.1.337-haskell.kore",
  llvm: "definition.kompile-7.1.337-llvm.kore",
};
const START = "start.kore";
const START_READINGS = [{ parameter: "start-counter", reading: "initializer-value" }];

type Kast = unknown;
interface StartAnswer { start: string; readings: { parameter: string; reading: string }[] }
interface Binding {
  KoreDefinition: { parse(source: string): { kompiledStart(module: string, pgmKore: string): StartAnswer } };
  KompiledStartError: new (...args: never[]) => Error & { refusal: { cause: string; message: string } };
  RunnableDefinition: {
    open(directory: string): { mainModule: string; syntaxModule: string; parseProgram(text: string, options: { sort: string }): { kast: Kast } };
  };
  kastFirstDifference(left: Kast, right: Kast): unknown;
}

function usage(why: string): never {
  process.stderr.write(`${why}\nusage: start.ts --binding BINDING --definition DIR [--check]\n`);
  process.exit(2);
}

const TOML_MANY = "import json, sys, tomllib\nout = {}\nfor p in sys.argv[1:]:\n    with open(p, 'rb') as f:\n        out[p] = tomllib.load(f)\njson.dump(out, sys.stdout)\n";
function readTomls(files: string[]): Record<string, Record<string, any>> {
  return JSON.parse(execFileSync("python3", ["-I", "-c", TOML_MANY, ...files], { encoding: "utf8", maxBuffer: 1 << 30 }));
}

// A case's main module: the --main-module of its haskell ../kompiled.toml row, keyed (id, backend) (plumbing over the row's
// command line, a TOML string), as tools/expect.ts's caseMainModule reads it.
function mainModule(rows: Record<string, any>[], id: string): string | undefined {
  const row = rows.find((r) => r.id === id && r.backend === "haskell");
  if (row === undefined || typeof row.command !== "string") return undefined;
  const args = row.command.split(" ");
  const i = args.indexOf("--main-module");
  return i >= 0 && i + 1 < args.length ? args[i + 1] : undefined;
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
  if (kore.mainModule !== "KORE-NATIVE" || kore.syntaxModule !== "KORE-NATIVE-SYNTAX") usage(`${definition} is not KORE-NATIVE over KORE-NATIVE-SYNTAX`);

  const casesRoot = path.join(corpusRoot, CASES_DIR);
  const names = fs.readdirSync(casesRoot).filter((n) => fs.existsSync(path.join(casesRoot, n, "entry.toml"))).sort();
  const kompiledFile = path.join(corpusRoot, "kompiled.toml");
  const tomls = readTomls([kompiledFile, ...names.map((n) => path.join(casesRoot, n, "entry.toml"))]);
  const rows = (tomls[kompiledFile].entry ?? []) as Record<string, any>[];

  let written = 0, agree = 0, refused = 0, failed = 0;
  for (const name of names) {
    const id = `${CASES_DIR}/${name}`;
    const dir = path.join(casesRoot, name);
    const entry = tomls[path.join(dir, "entry.toml")];
    if (entry?.ruling?.kore?.end === undefined) continue;
    const texts = Object.keys(CASE_TEXT).filter((b) => fs.existsSync(path.join(dir, CASE_TEXT[b])));
    if (texts.length === 0) continue;
    const module = mainModule(rows, name);
    if (module === undefined) { console.log(`refused: ${id} (no ../kompiled.toml row naming --main-module)`); refused++; continue; }
    const pgm = fs.readFileSync(path.join(dir, "pgm.kore"), "utf8");
    const startFile = path.join(dir, START);
    const built: { text: string; kast: Kast }[] = [];
    let why: string | undefined;
    for (const backend of texts) {
      let answer: StartAnswer;
      try {
        answer = binding.KoreDefinition.parse(fs.readFileSync(path.join(dir, CASE_TEXT[backend]), "utf8")).kompiledStart(module, pgm);
      } catch (e) {
        if (!(e instanceof binding.KompiledStartError)) throw e;
        why = `START_REFUSED at the ${backend} text: ${e.refusal.cause}: ${e.refusal.message}`;
        break;
      }
      if (JSON.stringify(answer.readings) !== JSON.stringify(START_READINGS)) {
        why = `START_READINGS at the ${backend} text: the start takes ${JSON.stringify(answer.readings)}`;
        break;
      }
      let kast: Kast;
      try {
        kast = kore.parseProgram(answer.start, { sort: "KorePattern" }).kast;
      } catch (e) {
        why = `START_READS_AT_PATTERN at the ${backend} text: ${e}`;
        break;
      }
      if (built.length > 0 && binding.kastFirstDifference(built[0].kast, kast) !== null) {
        why = `START_PER_TEXT: the ${backend} text's start is another term than the ${texts[0]} text's`;
        break;
      }
      built.push({ text: answer.start, kast });
    }
    if (why !== undefined) {
      console.log(`refused: ${id} (${why})`);
      refused++;
      if (check && fs.existsSync(startFile)) { console.log(`differs: ${id}/${START} stands beside a refused start`); failed++; }
      continue;
    }
    if (!check) {
      fs.writeFileSync(startFile, `${built[0].text}\n`);
      written++;
      continue;
    }
    if (!fs.existsSync(startFile)) { console.log(`unwritten: ${id}/${START}`); failed++; continue; }
    let committed: Kast;
    try {
      committed = kore.parseProgram(fs.readFileSync(startFile, "utf8"), { sort: "KorePattern" }).kast;
    } catch (e) {
      console.log(`differs: ${id}/${START} does not read at KorePattern: ${e}`); failed++; continue;
    }
    if (binding.kastFirstDifference(committed, built[0].kast) !== null) { console.log(`differs: ${id}/${START}`); failed++; continue; }
    agree++;
  }
  console.log(check ? `${agree} starts agree, ${failed} differ or unwritten, ${refused} refused` : `${written} starts written, ${refused} refused`);
  return failed === 0 ? 0 : 1;
}

process.exit(main());
