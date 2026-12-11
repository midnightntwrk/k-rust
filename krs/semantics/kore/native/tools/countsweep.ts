// COUNTSWEEP (T400SWEEP, a8's T400-END reversal, 2026-12-12): the controls whose strict end the
// reversal makes more decided, and the edit of their end.toml.
//
//   node native/tools/countsweep.ts --binding BINDING [--write] [--json] [ID...]
//
// Run from krs/semantics/kore. BINDING is the napi binding's entry (dist/index.js), as for
// countopen.ts. The criterion is countopen.ts's (its header, "A written one-value sentence fixes the
// count"): every control is read twice by countopen's verdictOf, under the criterion before the
// reversal (writtenFixes false: the count open whether or not the one-value sentence is written) and
// under the ruling (writtenFixes true). An id of kk:t397-functional-attribute-alone,
// kk:t400-ctor-functional and kk:t493-injective-attribute-alone that a control's strict open set names
// is dropped where the old criterion asked it and the ruling does not: the set named it for a count the
// text's one-value sentence fixes. Everything else is listed for review, never edited:
//   - an id the old criterion did not ask (the control's argument names it for a reason of its own),
//     or one the ruling still asks;
//   - a strict block that carries `defaults` (an end computed under a decided default, DECISIONS
//     12-12; those are converted by hand to an open strict end with a [default_end]);
//   - a [default_end] whose end is not `finals` (a nomodel end is never re-recorded or dropped);
//   - a [default_end] whose `defaults` name injective-attribute-meaning where t493 would go (the
//     default end rests on t493's injectivity, not on the count);
//   - an unhooked symbol carrying functional{}() (for t397) or any symbol carrying injective{}() (for
//     t493) that the text applies, that is no counted symbol of the old criterion and whose one-value
//     sentence is not written: the id may bear there by a point the count criterion does not reach;
//   - a block with readings, or a [[p3]] record, that names one of the three entries.
// A dropped id takes its parameter (kcore/open-points.toml's row) out of [default_end] `defaults`.
// Where the strict open set becomes empty, the strict end is the [default_end]'s finals, moved
// verbatim (the TOML source of the `finals` key, bytes unchanged), and the [default_end] is removed:
// beside agreeing strict finals it is refused (expect.ts EXACT_STRICT_DEFAULT). That move is made
// only where the [default_end] `defaults` name no parameter but the dropped ids'; otherwise the
// control is listed. A held control (countopen rule 2: an exact strict finals end that holds the start
// as written beside a [default_end] of the values) whose count the ruling fixes is converted the same
// way: its strict finals become the [default_end]'s, which is removed.
//
// The edit touches TOML structure and ids only: the `open` line, the `defaults` line and the
// [default_end] table's header are rewritten or removed, and the `finals` key's source is moved. Each
// edited file is read back (Python's tomllib, plumbing as in countopen.ts) and must equal the intended
// table, with every finals string identical to the one it moved; and countopen's verdict of the
// edited end under the ruling must miss no id. No KORE or K text is read, split, searched or compared
// here; KORE questions go to the binding through countopen.ts.

import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { T397, T400, T493, countedSymbols, oneValueWritten, verdictOf } from "./countopen.ts";

const nativeDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const CONTROLS = path.join(nativeDir, "controls");
const REGISTRY = path.resolve(nativeDir, "..", "..", "..", "..", "kcore", "open-points.toml");
const COUNT_IDS = [T397, T400, T493];

type P = any;

const TOML_MANY = "import json, sys, tomllib\nout = {}\nfor p in sys.argv[1:]:\n    with open(p, 'rb') as f:\n        out[p] = tomllib.load(f)\njson.dump(out, sys.stdout)\n";
function readTomlMany(files: string[]): Record<string, P> {
  return JSON.parse(execFileSync("python3", ["-I", "-c", TOML_MANY, ...files], { encoding: "utf8", maxBuffer: 1 << 30 }));
}
const TOML_TEXT = "import json, sys, tomllib\njson.dump(tomllib.loads(sys.stdin.read()), sys.stdout)\n";
function readTomlText(text: string): P {
  return JSON.parse(execFileSync("python3", ["-I", "-c", TOML_TEXT], { input: text, encoding: "utf8", maxBuffer: 1 << 30 }));
}

// The parameter of each of the three ids, from the registry's rows (entry + parameter name).
function parameters(): Map<string, string> {
  const reg = readTomlMany([REGISTRY])[REGISTRY];
  const out = new Map<string, string>();
  for (const r of reg.parameter ?? []) if (COUNT_IDS.includes(r.entry) && r.point === undefined) out.set(r.entry, r.name);
  for (const id of COUNT_IDS) if (!out.has(id)) throw new Error(`no registry row of ${id} in ${REGISTRY}`);
  return out;
}

const canon = (x: P): string =>
  Array.isArray(x)
    ? "[" + x.map(canon).join(",") + "]"
    : x && typeof x === "object"
      ? "{" + Object.keys(x).sort().map((k) => JSON.stringify(k) + ":" + canon(x[k])).join(",") + "}"
      : JSON.stringify(x);

const asList = (o: P): string[] => (Array.isArray(o) ? o : [o]);
const HEADER = /^\[\[?[A-Za-z0-9_.-]+\]\]?\s*$/;

// The symbols the text applies, in any axiom and in the start (KORE JSON from the binding).
function appliedIn(binding: P, d: P, start: string): Set<string> {
  const out = new Set<string>();
  const walk = (p: P): void => {
    if (p === null || typeof p !== "object") return;
    if (Array.isArray(p)) { for (const c of p) walk(c); return; }
    if (p.tag === "App" && typeof p.name === "string") out.add(p.name);
    if ((p.tag === "LeftAssoc" || p.tag === "RightAssoc") && typeof p.symbol === "string") out.add(p.symbol);
    for (const k of Object.keys(p)) if (k !== "name" && k !== "symbol") walk(p[k]);
  };
  for (const s of d.sentences({ kind: "Axiom" })) walk(s.sentence.pattern);
  walk(binding.parseKore(start).kore.term);
  return out;
}

interface Row { id: string; action: "drop" | "held" | "review" | "none"; drop: string[]; reasons: string[]; becomesFinals: boolean }

function judge(binding: P, params: Map<string, string>, id: string, text: string, start: string, end: P): Row {
  const row: Row = { id, action: "none", drop: [], reasons: [], becomesFinals: false };
  const blocks: P[] = Array.isArray(end.end) ? end.end : [];
  const strict = blocks.find((b: P) => !b.readings || b.readings.length === 0) ?? {};
  const named: string[] = "open" in strict ? asList(strict.open) : [];
  const countNamed = named.filter((i) => COUNT_IDS.includes(i));
  const oldV = verdictOf(binding, id, text, start, end, false, false);
  const newV = verdictOf(binding, id, text, start, end, false, true);
  const held = oldV.kind === "held" && newV.kind === "none" && "finals" in strict && end.default_end !== undefined;
  if (countNamed.length === 0 && !held) return row;
  const reasons = row.reasons;
  if (held) row.action = "held";
  // An id with no symbol of the text to bear at: t400 where every symbol its test selects (and kseq,
  // dotk) has its one-value sentence written; t397 where every symbol carrying functional{}() has; t493
  // where no symbol carries injective{}() (its injectivity readings bear at a symbol whose count is
  // fixed). Such an id is dropped whether or not the old criterion asked it.
  const d0 = binding.KoreDefinition.parse(text);
  const fixed0 = oneValueWritten(binding, text);
  const carrying = (a: string) => d0.sentences({ kind: "Symbol" }).filter((s: P) => s.sentence.attributes.some((x: P) => x.name === a)).map((s: P) => s.sentence.name);
  const vacuous = (x: string) =>
    x === T400 ? countedSymbols(d0, fixed0).size === 0
      : x === T397 ? carrying("functional").every((n: string) => fixed0.has(n))
        : carrying("injective").length === 0;
  for (const x of countNamed) {
    if (!oldV.required.includes(x) && vacuous(x)) row.drop.push(x);
    else if (!oldV.required.includes(x)) reasons.push(`${x}: the old criterion did not ask it`);
    else if (newV.required.includes(x)) reasons.push(`${x}: the ruling still asks it (${newV.terms.join(",")})`);
    else row.drop.push(x);
  }
  if (strict.defaults !== undefined) reasons.push("the strict block carries defaults");
  const de = end.default_end;
  if (de === undefined) reasons.push("no [default_end]");
  else if (!("finals" in de)) reasons.push(`[default_end] is ${Object.keys(de).filter((k) => k !== "defaults").join(",")}, not finals`);
  if (row.drop.includes(T493) && de?.defaults?.[params.get(T493)!] !== undefined) reasons.push(`[default_end] defaults name ${params.get(T493)}`);
  // Another symbol the id may bear at.
  const d = binding.KoreDefinition.parse(text);
  const fixed = oneValueWritten(binding, text);
  const oldCounted = countedSymbols(d);
  const used = appliedIn(binding, d, start);
  for (const s of d.sentences({ kind: "Symbol" })) {
    const sym = s.sentence;
    if (!used.has(sym.name) || fixed.has(sym.name) || oldCounted.has(sym.name)) continue;
    const attrs = sym.attributes.map((a: P) => a.name);
    if (row.drop.includes(T397) && attrs.includes("functional") && !sym.hooked && !attrs.includes("hook")) reasons.push(`${T397}: ${sym.name} carries functional{}() with no written one-value sentence`);
    if (row.drop.includes(T493) && attrs.includes("injective")) reasons.push(`${T493}: ${sym.name} carries injective{}() with no written one-value sentence`);
  }
  const mentions = (x: P) => COUNT_IDS.some((i) => JSON.stringify(x).includes(`"${i}`));
  for (const b of blocks) if (b !== strict && mentions(b.readings ?? [])) reasons.push("a block with readings names one of the three entries");
  for (const p3 of end.p3 ?? []) if (mentions(p3)) reasons.push("a [[p3]] record names one of the three entries");
  const left = named.filter((i) => !row.drop.includes(i));
  row.becomesFinals = held || (row.drop.length > 0 && left.length === 0);
  if (row.becomesFinals && de !== undefined) {
    const dropParams = new Set((held ? COUNT_IDS : row.drop).map((i) => params.get(i)!));
    const others = Object.keys(de.defaults ?? {}).filter((k) => !dropParams.has(k));
    if (others.length > 0) reasons.push(`[default_end] defaults name ${others.join(",")}, which no remaining id of the strict end states`);
  }
  if (reasons.length > 0) row.action = "review";
  else if (!held) row.action = row.drop.length > 0 ? "drop" : "none";
  return row;
}

// The line spans of a TOML text's tables: header line index to the next header (exclusive).
function tables(lines: string[]): { header: string; from: number; to: number }[] {
  const heads = lines.map((l, i) => (HEADER.test(l) ? i : -1)).filter((i) => i >= 0);
  return heads.map((h, k) => ({ header: lines[h].trim(), from: h, to: k + 1 < heads.length ? heads[k + 1] : lines.length }));
}

const inlineTable = (o: Record<string, string>) =>
  Object.keys(o).length === 0 ? "{}" : "{ " + Object.entries(o).map(([k, v]) => `${k} = ${JSON.stringify(v)}`).join(", ") + " }";

// The edited text of an end.toml, and the table it must read back as.
function edit(text: string, end: P, row: Row, params: Map<string, string>): { text: string; want: P } {
  const lines = text.split("\n");
  const ts = tables(lines);
  const ends = ts.filter((t) => t.header === "[[end]]");
  const blocks: P[] = end.end;
  if (ends.length !== blocks.length) throw new Error(`${row.id}: ${ends.length} [[end]] headers, ${blocks.length} blocks`);
  const si = blocks.findIndex((b: P) => !b.readings || b.readings.length === 0);
  const sb = ends[si];
  const des = ts.filter((t) => t.header === "[default_end]");
  if (des.length !== 1) throw new Error(`${row.id}: ${des.length} [default_end] headers`);
  const de = des[0];
  const want = JSON.parse(JSON.stringify(end));
  const strict = want.end[si];
  const dropParams = new Set((row.action === "held" ? COUNT_IDS : row.drop).map((i) => params.get(i)!));
  // The key line of a table: its one line `key = ...`, which must read alone as that key's value.
  const keyLine = (t: { from: number; to: number }, key: string, value: P): number => {
    const at = [];
    for (let i = t.from + 1; i < t.to; i++) if (lines[i].startsWith(`${key} =`) || lines[i].startsWith(`${key}=`)) at.push(i);
    if (at.length !== 1) throw new Error(`${row.id}: ${at.length} lines of ${key}`);
    if (canon(readTomlText(lines[at[0]])[key]) !== canon(value)) throw new Error(`${row.id}: ${key} spans more than its line`);
    return at[0];
  };
  const replace = new Map<number, string[]>();
  if (row.becomesFinals) {
    // The finals key's source: the [default_end] table without its header and its defaults line.
    const dl = end.default_end.defaults !== undefined ? keyLine(de, "defaults", end.default_end.defaults) : -1;
    let body = lines.slice(de.from + 1, de.to).filter((_, k) => de.from + 1 + k !== dl);
    while (body.length > 0 && body[body.length - 1].trim() === "") body.pop();
    const moved = readTomlText(body.join("\n") + "\n");
    if (Object.keys(moved).join(",") !== "finals" || canon(moved.finals) !== canon(end.default_end.finals)) throw new Error(`${row.id}: [default_end] holds more than finals and defaults`);
    const strictKey = row.action === "held" ? "finals" : "open";
    replace.set(keyLine(sb, strictKey, strict[strictKey]), body);
    for (let i = de.from; i < de.to; i++) replace.set(i, []);
    // The blank line before the removed table goes with it.
    if (de.from > 0 && lines[de.from - 1].trim() === "" && !replace.has(de.from - 1)) replace.set(de.from - 1, []);
    delete strict.open;
    strict.finals = end.default_end.finals;
    delete want.default_end;
  } else {
    const left = asList(strict.open).filter((i: string) => !row.drop.includes(i));
    replace.set(keyLine(sb, "open", strict.open), [`open = ${JSON.stringify(left).replace(/","/g, '", "')}`]);
    strict.open = left;
    if (end.default_end.defaults !== undefined) {
      const kept = Object.fromEntries(Object.entries(end.default_end.defaults as Record<string, string>).filter(([k]) => !dropParams.has(k)));
      replace.set(keyLine(de, "defaults", end.default_end.defaults), [`defaults = ${inlineTable(kept)}`]);
      want.default_end.defaults = kept;
    }
  }
  const out: string[] = [];
  lines.forEach((l, i) => { if (replace.has(i)) out.push(...replace.get(i)!); else out.push(l); });
  let edited = out.join("\n");
  if (text.endsWith("\n") && !edited.endsWith("\n")) edited += "\n";
  return { text: edited, want };
}

function main(): void {
  const args = process.argv.slice(2);
  let bindingPath: string | undefined;
  let write = false, json = false;
  const only: string[] = [];
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--binding" && i + 1 < args.length) bindingPath = args[++i];
    else if (args[i] === "--write") write = true;
    else if (args[i] === "--json") json = true;
    else if (args[i].startsWith("--")) { process.stderr.write(`countsweep.ts: unknown argument ${args[i]}\n`); process.exit(2); }
    else only.push(args[i]);
  }
  if (bindingPath === undefined) { process.stderr.write("countsweep.ts: --binding is required\n"); process.exit(2); }
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath));
  const params = parameters();
  const ids = fs.readdirSync(CONTROLS).filter((id) => fs.existsSync(path.join(CONTROLS, id, "end.toml")) && fs.existsSync(path.join(CONTROLS, id, "start.kore")))
    .filter((id) => only.length === 0 || only.some((o) => id === o || id.startsWith(o + "-"))).sort();
  const ends = readTomlMany(ids.map((id) => path.join(CONTROLS, id, "end.toml")));
  const rows: Row[] = [];
  let bad = 0;
  for (const id of ids) {
    const dir = path.join(CONTROLS, id);
    const kore = path.join(dir, `${id}.kore`);
    if (!fs.existsSync(kore)) continue;
    const text = fs.readFileSync(kore, "utf8"), start = fs.readFileSync(path.join(dir, "start.kore"), "utf8");
    const end = ends[path.join(dir, "end.toml")];
    let row: Row;
    try { row = judge(binding, params, id, text, start, end); } catch (e) { row = { id, action: "review", drop: [], reasons: [`the binding refused: ${e}`], becomesFinals: false }; }
    if (row.action === "none") continue;
    rows.push(row);
    if (!write || (row.action !== "drop" && row.action !== "held")) continue;
    const file = path.join(dir, "end.toml");
    const { text: edited, want } = edit(fs.readFileSync(file, "utf8"), end, row, params);
    const back = readTomlText(edited);
    if (canon(back) !== canon(want)) { bad++; process.stderr.write(`countsweep.ts: ${id}: the edited end.toml does not read back as intended; not written\n`); continue; }
    const after = verdictOf(binding, id, text, start, back, false, true);
    if (after.missing.length > 0 || after.surplus.length > 0) { bad++; process.stderr.write(`countsweep.ts: ${id}: the edited end misses ${after.missing.join(",")} (surplus ${after.surplus.join(",")}); not written\n`); continue; }
    fs.writeFileSync(file, edited);
  }
  if (json) process.stdout.write(JSON.stringify(rows, null, 1) + "\n");
  else for (const r of rows) process.stdout.write(`${r.action} ${r.id}${r.drop.length ? ` drop=${r.drop.join(",")}` : ""}${r.becomesFinals ? " finals" : ""}${r.reasons.length ? ` :: ${r.reasons.join("; ")}` : ""}\n`);
  const n = (a: Row["action"], f?: boolean) => rows.filter((r) => r.action === a && (f === undefined || r.becomesFinals === f)).length;
  process.stderr.write(`countsweep.ts: ${ids.length} controls; drop ${n("drop")} (${n("drop", true)} to finals), held ${n("held")}, review ${n("review")}${write ? `; ${bad} not written` : ""}\n`);
  if (bad > 0) process.exit(1);
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
