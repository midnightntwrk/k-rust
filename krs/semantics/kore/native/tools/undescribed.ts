// The check that kore.k's undescribed hooks are the catalogue's (UNDCHECK, 2026-11-29).
//
//   bun  native/tools/undescribed.ts --binding BINDING --definition DIR [--check]
//   node native/tools/undescribed.ts --binding BINDING --definition DIR [--check]
//
// BINDING is the napi binding's entry (crates/k-rust-napi/dist/index.js of a checkout that holds the
// built binding); DIR is `krust kcompile native/kore.k --main-module KORE-NATIVE --syntax-module
// KORE-NATIVE-SYNTAX -o DIR`, as for native/tools/expect.ts.
//
// The catalogue's sets are computed from this tree (n1/n1.ts's treeHookSets: the universe compiles,
// ROWS.toml and the entries' [rules]), never read from the committed N1.json, which main regenerates
// by a forward step and may be stale at any commit (a8, 2026-11-30): a check against a stale derived
// file is wrong in both directions.
//
// Which hooks K's text describes nowhere is a fact of the catalogue (kk:t405-hook-attribute reason
// (14); the [rules].undescribed marks of the entries, which n1 gathers as N1.json's top-level
// `hooksUndescribed`, and treeHookSets as its `undescribed`). kore.k reads the same set as its own data: section 11, HOOK-UNDESCRIBED,
// `undClass`, and `undescribedHook(H)`, true exactly where `undClass(H)` is not `undNone`. This tool
// holds the two equal.
//
// It judges kore.k by what its definition computes, never by its text: the compiled definition is
// loaded into krust's backend through the binding (`createBackend`), and for each hook string H of
// the probe set the applications `undClass(H)` and `undescribedHook(H)` are evaluated there
// (`Backend.simplify`, in default mode: a step that rests on a reading of an open parameter, such as
// `undClass(H) ==K undNone` at a true comparison, which holds only where `undNone` denotes one element,
// kk:t400-ctor-functional's `one-value`, takes the reading's default as krust's default-mode run of
// kore.k takes it, and the readings taken are printed; a plain simplification, in no reading scope,
// leaves such a step unevaluated). The terms are typed KORE JSON whose head symbols and argument
// sort are taken from the definition's own declarations (`KoreDefinition.sentences`, by the K `symbol` name), with H
// as the `\dv`'s value, so nothing is spelled as text here; results are read back as KAST
// (`RunnableDefinition.koreToKast`) and compared by the binding (`kastFirstDifference`).
//   kore.k's set, as measured, is { H in the probe set | undClass(H) is not undNone }. Each H must
// give `undescribedHook(H)` the Bool true or false, agreeing with that (`undescribedHook` is what
// kore.k's gate and hookArgs read); any other result (a stuck application: a renamed symbol, a stale
// definition) is exit 2, never counted as "not undescribed".
//   The probe set is the library's hook names (N1.json's `rows` of group "hook", treeHookSets'
// `library`), together with the undescribed hooks. Limit: a string outside that set is never probed, so
// an undClass rule on a string that names no library hook (a misspelling, or t405 (14)'s other case)
// is not seen. Seeing it needs the definition's equations of `undClass` selected by their head symbol
// and each one's argument read as data, which the binding does not offer (KoreSentenceFilter has no
// head-symbol condition; ruleCatalog names no symbol), and which is not written here by walking KORE.
//
//   The world-dependent hooks likewise (KKWORLD, 2026-11-29): which library hooks are world-dependent
// is N1's class of each hook row (`rows[].detail.class`, "W" or "P": ROWS.toml's [world], treeHookSets'
// `world`), and kore.k reads the same set as `worldClass` (section 11, KKWORLD), with `worldHook(H)`
// true exactly where `worldClass(H)` is not `wNone`. The tool evaluates both at every probed H, as
// above, and compares { H | worldHook(H) } with N1's W rows; it also requires the two kore.k sets to be
// disjoint (hookArgs routes a hook by one of them only). Every library hook has a class by
// construction (W where [world] lists it, P otherwise); a [world] hook that is no library hook is
// refused by treeHookSets, exit 2. The same limit holds: a string outside the probe set is never probed.
//
//   The library's hook names likewise (LIBHOOK, 2026-11-30): kore.k reads them as `libraryHook(H)`
// (section 11), which tells a hook string of K's library from one that names no hook of it
// (kk:t405-hook-attribute reason (14)). The library is treeHookSets' `library`. The tool evaluates
// `libraryHook(H)` at every library name, where it must be true, and at off-library strings, where it
// must be false: each library name with "_" appended, and each name's part before its last ".", where
// that part is no library name itself. Each result must be the Bool true or false (else exit 2). The
// same limit holds: a `true` rule on a string outside these probes is not seen.
//
// Output: the probe count, the readings the evaluations took, the measured sets and N1's, and each
// difference by direction. Exit 0 when the sets are equal or without --check; with --check, 1 on a
// difference; 2 on a usage error, a file it cannot read or refuses (as n1.ts refuses it), a result
// that is not one of the values above, or an evaluation that stops at an open point it takes no
// reading of (the binding's `simplify` throws there).
// No K or KORE text is handled here: the binding reads every text.

import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { treeHookSets } from "../../n1/n1.ts";

function usage(message: string): never {
  process.stderr.write(`undescribed.ts: ${message}\n`);
  process.stderr.write("usage: undescribed.ts --binding BINDING --definition DIR [--check]\n");
  process.exit(2);
}

function fail(message: string): never {
  process.stderr.write(`undescribed.ts: ${message}\n`);
  process.exit(2);
}

let bindingPath: string | undefined;
let definition: string | undefined;
let check = false;
const argv = process.argv.slice(2);
for (let i = 0; i < argv.length; i++) {
  const a = argv[i];
  if (a === "--check") check = true;
  else if (a === "--binding" || a === "--definition") {
    const v = argv[++i];
    if (v === undefined) usage(`${a} needs a value`);
    if (a === "--binding") bindingPath = v;
    else definition = v;
  } else usage(`unknown argument ${a}`);
}
if (bindingPath === undefined) usage("--binding is required");
if (definition === undefined) usage("--definition is required");

// The binding and the definition.
const require = createRequire(import.meta.url);
let b: any;
let native: any;
try {
  b = require(path.resolve(bindingPath));
  // The native module the entry wraps (dist/index.js requires ../native.js), for treeHookSets.
  native = require(path.resolve(path.dirname(bindingPath), "..", "native.js"));
} catch (e) {
  fail(`cannot load the binding ${bindingPath}: ${e}`);
}

// The catalogue's sets, from this tree (treeHookSets refuses what n1.ts refuses).
let sets: { library: string[]; world: string[]; undescribed: string[] };
try {
  sets = treeHookSets(native);
} catch (e) {
  fail(`the catalogue's hook sets: ${e instanceof Error ? e.message : e}`);
}
const library = sets.library;
const worldCatalogue = new Set(sets.world);
const catalogue = new Set(sets.undescribed);
if (library.length === 0) fail("the universe compiles declare no hook");
const probe = [...new Set([...library, ...catalogue])].sort();
const defText = (() => {
  try {
    return fs.readFileSync(path.join(definition, "definition.kore"), "utf8");
  } catch (e) {
    fail(`cannot read ${definition}/definition.kore: ${e}`);
  }
})();
const MODULE = "KORE-NATIVE";
let koreDef: any, backend: any, runnable: any;
try {
  koreDef = b.KoreDefinition.parse(defText);
  backend = b.createBackend({ definitionKore: defText, moduleName: MODULE });
  runnable = b.RunnableDefinition.open(path.resolve(definition));
} catch (e) {
  fail(`cannot load ${definition}: ${e}`);
}

// A symbol's declaration, by its K `symbol` name; exactly one, without sort parameters.
function decl(kName: string, arity: number): any {
  const found = koreDef.sentences({ kind: "Symbol", name: kName });
  if (found.length !== 1) fail(`the definition declares ${found.length} symbols named ${kName}, not one`);
  const s = found[0].sentence;
  if (s.sortParameters.length !== 0 || s.argumentSorts.length !== arity) fail(`${kName}: not a symbol of ${arity} arguments without sort parameters`);
  return s;
}
const undClassDecl = decl("undClass", 1);
const undescribedDecl = decl("undescribedHook", 1);
const undNoneDecl = decl("undNone", 0);
const worldClassDecl = decl("worldClass", 1);
const worldHookDecl = decl("worldHook", 1);
const wNoneDecl = decl("wNone", 0);
const libraryHookDecl = decl("libraryHook", 1);

const kore = (term: unknown) => ({ format: "KORE", version: 1, term });
const app = (s: any, args: unknown[]) => kore({ tag: "App", name: s.name, sorts: [], args });
const dvOf = (s: any, h: string) => ({ tag: "DV", sort: s.argumentSorts[0], value: h });
const convert = (k: unknown, where: string): { kast: unknown; text: string | null } => {
  try {
    return runnable.koreToKast(k);
  } catch (e) {
    fail(`${where}: the result reads back as no KAST: ${e}`);
  }
};
const undNoneKast = convert(app(undNoneDecl, []), "undNone").kast;
const wNoneKast = convert(app(wNoneDecl, []), "wNone").kast;
const trueKast = b.kastToken("true", "Bool");
const falseKast = b.kastToken("false", "Bool");
const same = (x: unknown, y: unknown) => b.kastFirstDifference(x, y) === null;

// Every reading of an open parameter the evaluations took, as `parameter=reading`.
const readingsTaken = new Set<string>();

function evaluate(k: unknown, where: string): { kast: unknown; text: string | null } {
  let result: unknown;
  try {
    // In default mode (header): a step resting on a reading takes the reading's default and lists
    // it, where a plain simplification withholds it.
    const answer = backend.simplify({ state: k, moduleName: MODULE, readingMode: "default" });
    for (const r of answer.readings ?? []) readingsTaken.add(`${r.parameter}=${r.reading}`);
    result = answer.state;
  } catch (e) {
    fail(`${where}: not evaluated: ${e}`);
  }
  return convert(result, where);
}

const measured = new Set<string>();
const world = new Set<string>();
for (const h of probe) {
  const q = JSON.stringify(h);
  const cls = evaluate(app(undClassDecl, [dvOf(undClassDecl, h)]), `undClass(${q})`);
  const und = evaluate(app(undescribedDecl, [dvOf(undescribedDecl, h)]), `undescribedHook(${q})`);
  const isTrue = same(und.kast, trueKast);
  if (!isTrue && !same(und.kast, falseKast)) fail(`undescribedHook(${q}) evaluates to ${und.text}, not a Bool`);
  if (isTrue === same(cls.kast, undNoneKast)) fail(`${q}: undClass gives ${cls.text} and undescribedHook ${und.text}, which disagree`);
  if (isTrue) measured.add(h);
  const wcls = evaluate(app(worldClassDecl, [dvOf(worldClassDecl, h)]), `worldClass(${q})`);
  const wh = evaluate(app(worldHookDecl, [dvOf(worldHookDecl, h)]), `worldHook(${q})`);
  const isWorld = same(wh.kast, trueKast);
  if (!isWorld && !same(wh.kast, falseKast)) fail(`worldHook(${q}) evaluates to ${wh.text}, not a Bool`);
  if (isWorld === same(wcls.kast, wNoneKast)) fail(`${q}: worldClass gives ${wcls.text} and worldHook ${wh.text}, which disagree`);
  if (isWorld) world.add(h);
}

// libraryHook: true at every library name, false at the off-library probes (header). The probes are
// built from the library's names as strings and handed to the binding as \dv values; nothing is parsed.
const libraryNames = new Set(library);
const offLibrary = [...new Set([
  ...library.map((h) => `${h}_`),
  ...library.filter((h) => h.lastIndexOf(".") > 0).map((h) => h.slice(0, h.lastIndexOf("."))),
])].filter((h) => !libraryNames.has(h)).sort();
const libraryHookAt = (h: string): boolean => {
  const q = JSON.stringify(h);
  const r = evaluate(app(libraryHookDecl, [dvOf(libraryHookDecl, h)]), `libraryHook(${q})`);
  const isTrue = same(r.kast, trueKast);
  if (!isTrue && !same(r.kast, falseKast)) fail(`libraryHook(${q}) evaluates to ${r.text}, not a Bool`);
  return isTrue;
};
const libraryMissing = library.filter((h) => !libraryHookAt(h)).sort();
const libraryExtra = offLibrary.filter((h) => libraryHookAt(h));

const extra = [...measured].filter((h) => !catalogue.has(h)).sort();
const missing = [...catalogue].filter((h) => !measured.has(h)).sort();
const worldExtra = [...world].filter((h) => !worldCatalogue.has(h)).sort();
const worldMissing = [...worldCatalogue].filter((h) => !world.has(h)).sort();
const both = [...world].filter((h) => measured.has(h)).sort();
process.stdout.write(`probed ${probe.length} hook strings (${library.length} library hooks of the universe compiles)\n`);
process.stdout.write(`readings taken: ${[...readingsTaken].sort().join(", ") || "none"}\n`);
process.stdout.write(`kore.k undescribed: ${[...measured].sort().join(", ")}\n`);
process.stdout.write(`N1 hooksUndescribed: ${[...catalogue].sort().join(", ")}\n`);
process.stdout.write(`kore.k world-dependent (${world.size}): ${[...world].sort().join(", ")}\n`);
process.stdout.write(`N1 class W (${worldCatalogue.size}): ${[...worldCatalogue].sort().join(", ")}\n`);
for (const h of extra) process.stdout.write(`DIFF kore.k reads ${h} as undescribed; N1's hooksUndescribed does not list it\n`);
for (const h of missing) process.stdout.write(`DIFF N1's hooksUndescribed lists ${h}; kore.k does not read it as undescribed\n`);
for (const h of worldExtra) process.stdout.write(`DIFF kore.k reads ${h} as world-dependent; N1 does not class it W\n`);
for (const h of worldMissing) process.stdout.write(`DIFF N1 classes ${h} W; kore.k does not read it as world-dependent\n`);
for (const h of both) process.stdout.write(`DIFF kore.k reads ${h} as both undescribed and world-dependent\n`);
process.stdout.write(`kore.k libraryHook: true at ${library.length - libraryMissing.length} of ${library.length} library names, false at ${offLibrary.length - libraryExtra.length} of ${offLibrary.length} off-library probes\n`);
for (const h of libraryMissing) process.stdout.write(`DIFF the library names ${h}; kore.k's libraryHook is false there\n`);
for (const h of libraryExtra) process.stdout.write(`DIFF ${h} is no library name; kore.k's libraryHook is true there\n`);
const diffs = extra.length + missing.length + worldExtra.length + worldMissing.length + both.length + libraryMissing.length + libraryExtra.length;
if (diffs === 0) process.stdout.write("equal\n");
process.exit(check && diffs > 0 ? 1 : 0);
