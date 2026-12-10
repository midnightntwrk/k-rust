// The form of the catalogue's entries: every entry.toml (or the named ones) against SCHEMA.md.
//
//   bun tools/check.ts [texts/<id> | cases/<id> ...]      (from krs/semantics/kore; no argument: every entry)
//
// It reads each entry's entry.toml with Bun's TOML parser and prints one line per fault,
// `<entry dir>: <cause> <kind>: <what>`, then a summary line; exit 0 where no fault is found, 1 where
// one is, 2 on a usage error (an argument that is no entry directory). It writes nothing.
//
// It is the TypeScript successor of the schema and registry causes of the retired tools/check.py
// (deleted in 81d6b49788; SCHEMA.md section 5). Two causes, as section 5 numbers them:
//   schema    (cause 1) entry.toml does not parse or does not have the form SCHEMA.md sections 1-3
//             and 2.5 state;
//   registry  (cause 4) the entry's [default] (or [[default]]), its readings' `value`, its
//             default-mode ends' `readings` or its aliases' targets disagree with KCore's registry,
//             kcore/open-points.toml at the checkout's root ($KORE_IN_K_OPEN_POINTS overrides it), or a
//             row of the registry is not of the form the catalogue reads (section 5, cause 4).
// And, on a run over every entry, two package checks check.py ran: no cycle of `rests_on` (an entry
// resting on itself through a chain rests on nothing; SCHEMA.md 2.2 makes the reason a derivation
// from rests_on, which a cycle cannot be), and no number of an id carried by two directories of one
// id space (SCHEMA.md 1, "A number is never reused": cases/ cNN, texts/ tNN, native/controls/ cNNNN).
// Each check below names the SCHEMA.md section it enforces. Where SCHEMA.md and check.py differ,
// this follows SCHEMA.md as it stands, and says so at the check.
//
// Every KORE- or K-bearing string (finals patterns, `unwritable.sort`, a quote, a statement, the
// [rules] names) is opaque here: it is checked to be a string (a non-empty one where SCHEMA.md asks a
// text), and never parsed, printed, compared or normalized. Prose is searched only for catalogue ids
// (`kk:<id>`, SCHEMA.md 2.3 "The open set of a text with no end") and for `external_quote[N]`
// citations (2.2), never for KORE.
//
// Left out of check.py, and why:
//   - stale (cause 2) and differs (cause 3): evidence.json's hashes (of the K text, of kore.txt, of
//     the answer fields), ruling_canonical, and the comparison of each implementation's finals with
//     the readings' all compare KORE (tools/korek.py's canonical text, kore.txt's bytes); running
//     kore.k through krust is an execution, not a record check. native/tools/expect.ts and the kink
//     flow own those through the k-rust binding.
//   - `[text].kompile` against evidence.json's kompile exit (cause 1): evidence.json is written by the
//     deleted tools/case.py and its kompile record is part of the stale cause's evidence; left with it.
//   - an [[observe]] pointer holding (cause 1): it searches kore.txt, KORE text, for a substring.
//     Only the form of [[observe]] is checked.
//   - interpreter = "refused" naming "the open point of an unsettled entry ... by a reason of kore.k's
//     refusals" (cause 1): the refusal table was tools/korek.py's REFUSALS, deleted with it. Only the
//     necessary condition is checked: some unsettled entry of rests_on.
//   - krust's pending registry rows (section 5, cause 4, "A pending registry row"): their file,
//     crates/k-rust-backend/registry-pending-rows.json, was deleted with check.py (section 5's note),
//     so there is no pending state and a default no registry row pairs with fails.
//   - --ruling-sha (native/tools/rulinghash.ts computes it), --reading-ids, --mutant-name,
//     --readings-report, --readings-baseline and the readings coverage, PREMCHECK, the ratchet,
//     END_DEFAULTS, FRONTEND-TESTS.toml, UNMUTATED.toml, EQUIVALENT.toml and DEFAULTS-EXEMPT.toml: they
//     are TOML, but they are coverage of kore.k's mutants, not the form of an entry; out of scope.
//   - that a `quote` stands at its `locator`, that the reason follows from the basis, the rule on
//     `source = "kompiled"` (section 5 leaves them out too), the spelling of [rules] names (n1/n1.ts,
//     the ledger, joins them to its rows), and which `value` a reading claims (judged by hand, 2.4).
//
// Bun.TOML.parse rejects a key or a table defined twice, and gives the same tables as Python's
// tomllib on every entry.toml of the catalogue (compared 2026-12-11). JavaScript keeps a table's keys
// in their order of first appearance, which the layout check (SCHEMA.md 2.4 and 2.5) reads; a table
// continued after a later one (an [[observe]] after [rules], or [ruling.kore.default_end] written after
// [default], as at t410) is seen at its first header only, so the layout check sees part of the order.

import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

type Table = Record<string, unknown>;

const PACKAGE = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const REPOSITORY = path.resolve(PACKAGE, "../../..");

// ---- the vocabulary of SCHEMA.md -----------------------------------------------------------------

const KIND_DIR: Record<string, string> = { case: "cases", text: "texts" };
// SCHEMA.md 1: an id is cNN-name for a case and tNN-name for a text entry
const ID_FORM: Record<string, RegExp> = { case: /^c\d\d+-[a-z0-9-]+$/, text: /^t\d\d+-[a-z0-9-]+$/ };
const STATUSES = ["settled", "unsettled"];
const KOMPILE = ["accepts", "rejects", "not-run"];
const SOURCES = ["manual", "tutorial", "domains", "builtin-module", "kore-syntax", "kore-implicits", "prelude", "kompiled", "matching-logic"];
const FRONTEND = ["as-ruled", "differs", "manual-silent"];
// SCHEMA.md 3: form -> the further fields a settled text ruling of that form carries
const FORMS: Record<string, string[]> = {
  "means": [], "same-text": ["other"], "differs-in": ["other", "sentences"], "no-sentence": [],
  "rejected": [], "no-model": [], "hook-value": ["hook", "points"], "invalid": [],
};
const OBSERVED = ["kore.txt", "kompile.txt"];
const INTERPRETER = "kore.k";
const IMPLEMENTATIONS = ["haskell", "llvm", "kcore", INTERPRETER];
const INTERPRETERS = ["outside", "refused", "unsupported", "not-run"];
// SCHEMA.md 2.1, "The families"
const FAMILIES = ["steps", "priority", "equations", "connectives", "sorts", "attributes", "tokens",
  "frontend", "validity", "integers", "float", "strings", "collections", "kequal"];
// SCHEMA.md 2.1: the fields, per table
const TOP_KEYS = ["id", "kind", "family", "subject", "retro", "rests_on", "holds_under", "origin", "text",
  "ruling", "reading", "default", "disposition", "observe", "note", "rules"];
const TEXT_KEYS = ["files", "declaration", "kompile", "frontend", "frontend_difference"];
const RULING_KEYS = ["status", "reason", "basis", "kore", "finals", "finals_canonical", "statement", "form",
  "other", "sentences", "hook", "points", "interpreter", "unsupported_ticket", "separates", "refuses", "external_quote"];
// SCHEMA.md 2.1 and 2.3 admit [[ruling.kore.p3]] (a8, 2026-12-10); section 5's list of [ruling.kore]'s
// fields predates it and omits it, as check.py's KORE_KEYS did
const KORE_KEYS = ["statement", "basis", "end", "default_end", "open", "rests_on", "p3"];
const READING_KEYS = ["name", "statement", "finals", "finals_canonical", "answer", "consequence", "points", "kore", "value", "same_as"];
const ALIAS_KEYS = ["name", "same_as"];
const ALIAS_FINALS = ["finals", "finals_canonical"];
const CASE_ALIAS_KEYS = [...ALIAS_KEYS, ...ALIAS_FINALS, "kore"];
const ALIAS_FORM = /^kk:([^/#\s]+)(?:\/([^/#\s]+))?#([^/#\s]+)$/;
const READING_VALUES = ["some", "none", "some-or-none", "not-a-value", "nomodel"];
// SCHEMA.md 2.3: [ruling.kore].end holds exactly one of these
const END_KEYS = ["finals", "open", "nomodel", "refused", "unsupported", "unwritable", "undetermined"];
const UNDETERMINED_ENTRY = "kk:t423-unstated-fact-conditional-end (7)";
const START = "start.kore";
const DEFAULT_KEYS = ["parameter", "reading", "policy", "picks", "decided_by", "reason"];
const POINT_DEFAULT_KEYS = [...DEFAULT_KEYS, "point"];
const DECIDED_BY = "KCore";
// SCHEMA.md 2.4: a descriptive name, lower-case words joined by hyphens, never a catalogue or ticket id
const DESCRIPTIVE = /^[a-z][a-z0-9]*(?:-[a-z0-9]+)*$/;
const CATALOGUE_ID_WORD = /(?:^|-)(?:kk|[tc]\d+)(?=-|$)/;
const EXTERNAL_QUOTE_KEYS = ["pin", "locator", "text", "verified"];
const EXTERNAL_QUOTE_CITE = /external_quote\[(\d+)\]/g;
// SCHEMA.md 2.3, "The P3 record": an entry's record is under "strict" or "default" (a control's may
// also be under "reading", native/README.md; an entry's is not)
const P3_KEYS = ["nomodel", "under", "evidence", "certificate"];
const P3_UNDER = ["strict", "default"];
const P3_EVIDENCE = ["argued", "certified", "proved", "unknown"];
// SCHEMA.md 2.5: the kinds of construct of [rules], and `undescribed`
const RULE_KINDS = ["hook", "grammar", "validity", "attribute", "sort", "symbol"];
const OPEN_POINT_STATUSES = ["decided", "undecided"];
const OPEN_POINTS_ENV = "KORE_IN_K_OPEN_POINTS";

// ---- small predicates ----------------------------------------------------------------------------

const isTable = (v: unknown): v is Table => typeof v === "object" && v !== null && !Array.isArray(v) && !(v instanceof Date);
const isText = (v: unknown): v is string => typeof v === "string" && v.trim() !== "";
const isTexts = (v: unknown): v is string[] => Array.isArray(v) && v.every((x) => typeof x === "string");
const distinct = (xs: unknown[]): boolean => new Set(xs).size === xs.length;
const has = (t: Table, k: string): boolean => Object.hasOwn(t, k);
const get = (t: unknown, k: string): unknown => (isTable(t) && Object.hasOwn(t, k) ? t[k] : undefined);
const tablesOf = (v: unknown): Table[] => (Array.isArray(v) ? v.filter(isTable) : []);
const show = (v: unknown): string => (v === undefined ? "nothing" : JSON.stringify(v));
const extra = (t: Table, allowed: string[]): string[] => Object.keys(t).filter((k) => !allowed.includes(k)).sort();
const isDescriptive = (v: unknown): boolean => isText(v) && DESCRIPTIVE.test(v) && !CATALOGUE_ID_WORD.test(v);
const sameSet = (a: string[], b: string[]): boolean => new Set(a).size === new Set(b).size && a.every((x) => b.includes(x));
const escapeRe = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");

// ---- faults --------------------------------------------------------------------------------------

type Cause = "schema" | "registry";
interface Fault { cause: Cause; kind: string; text: string }
class Faults {
  list: Fault[] = [];
  constructor(readonly cause: Cause) {}
  add(kind: string, text: string): void { this.list.push({ cause: this.cause, kind, text }); }
}

// ---- the catalogue -------------------------------------------------------------------------------

interface Entry { dir: string; abs: string; id: string; entry: Table | null; parseFault?: string }

class Catalogue {
  entries = new Map<string, Entry>();
  index = new Map<string, string | null>();
  registry: Table[] | null = null;
  registryPath: string;
  registryFault: string | null = null;
  specNames: Set<string> | null = null;
  specFault: string | null = null;
  mutationIds: Set<string> | null = null;
  parameters = new Map<string, string[]>();
  familyRequired = false;

  constructor(readonly pkg: string) {
    for (const sub of ["texts", "cases"]) {
      const root = path.join(pkg, sub);
      if (!fs.existsSync(root)) continue;
      for (const name of fs.readdirSync(root).sort()) {
        const abs = path.join(root, name);
        if (!fs.statSync(abs).isDirectory()) continue;
        const e: Entry = { dir: `${sub}/${name}`, abs, id: name, entry: null };
        const file = path.join(abs, "entry.toml");
        if (!fs.existsSync(file)) e.parseFault = "no entry.toml";
        else {
          try {
            const parsed = Bun.TOML.parse(fs.readFileSync(file, "utf8"));
            if (isTable(parsed)) e.entry = parsed; else e.parseFault = "entry.toml is not a table";
          } catch (err) {
            e.parseFault = `entry.toml does not parse: ${String(err)}`;
          }
        }
        this.entries.set(name, e);
        const status = get(e.entry?.ruling, "status");
        this.index.set(name, typeof status === "string" ? status : null);
      }
    }
    // SCHEMA.md 2.1, "The families": a missing family is a fault wherever some entry carries one
    this.familyRequired = [...this.entries.values()].some((e) => e.entry !== null && has(e.entry, "family"));
    // SCHEMA.md 2.4: no two entries name one parameter
    for (const e of this.entries.values()) {
      for (const d of defaultsOf(e.entry ?? {})) {
        const p = d.parameter;
        if (isText(p)) this.parameters.set(p, [...(this.parameters.get(p) ?? []), e.id]);
      }
    }
    this.registryPath = process.env[OPEN_POINTS_ENV] || path.join(REPOSITORY, "kcore", "open-points.toml");
    if (fs.existsSync(this.registryPath)) {
      try {
        const rows = get(Bun.TOML.parse(fs.readFileSync(this.registryPath, "utf8")), "parameter") ?? [];
        if (Array.isArray(rows) && rows.every(isTable)) this.registry = rows as Table[];
        else this.registryFault = "parameter is not an array of tables";
      } catch (err) {
        this.registryFault = `does not parse: ${String(err)}`;
      }
    }
    const specs = path.join(pkg, "specs", "SPECS.toml");
    if (!fs.existsSync(specs)) this.specFault = "no specs/SPECS.toml in the package, whose [[spec]] rows ruling.external_quote pins name";
    else {
      try {
        const rows = get(Bun.TOML.parse(fs.readFileSync(specs, "utf8")), "spec") ?? [];
        if (!Array.isArray(rows)) this.specFault = "specs/SPECS.toml: spec is not an array of tables";
        else this.specNames = new Set(tablesOf(rows).map((s) => s.name).filter(isText));
      } catch (err) {
        this.specFault = `specs/SPECS.toml does not parse: ${String(err)}`;
      }
    }
    const mutations = path.join(pkg, "MUTATIONS.toml");
    if (fs.existsSync(mutations)) {
      try {
        this.mutationIds = new Set(tablesOf(get(Bun.TOML.parse(fs.readFileSync(mutations, "utf8")), "mutation")).map((m) => String(m.id)));
      } catch {
        this.mutationIds = null;
      }
    }
  }

  // the entry a full id `kk:<id>` names, or undefined
  named(v: unknown): string | undefined {
    return isText(v) && v.startsWith("kk:") && this.index.has(v.slice(3)) ? v.slice(3) : undefined;
  }
  statusOf(fullId: string): string | null | undefined { return this.index.get(fullId.slice(3)); }
  entryOf(id: string): Table | null { return this.entries.get(id)?.entry ?? null; }
}

// ---- readings, points and defaults (SCHEMA.md 2.4) ----------------------------------------------

function readingsOf(entry: Table): Table[] { return tablesOf(entry.reading); }

// the entry's default tables: its one [default], or each table of its [[default]]
function defaultsOf(entry: Table): Table[] {
  const v = entry.default;
  if (isTable(v)) return [v];
  return tablesOf(v);
}

// an entry of several open points: its default is [[default]], or a reading has points (2.4)
function severalPoints(entry: Table): boolean {
  return Array.isArray(entry.default) || readingsOf(entry).some((r) => has(r, "points"));
}

function readingsOfPoint(entry: Table, point: string): string[] {
  return readingsOf(entry).filter((r) => isTexts(r.points) && r.points.includes(point)).map((r) => String(r.name));
}

const isAlias = (r: unknown): boolean => isTable(r) && has(r, "same_as");

// 2.4, "Reading ids": kk:<id>#<reading>, or kk:<id>/<point>#<reading> at an entry of several points
function readingIds(entry: Table): { hyp: string; name: string }[] {
  const id = String(entry.id);
  const several = severalPoints(entry);
  const out: { hyp: string; name: string }[] = [];
  for (const r of readingsOf(entry)) {
    if (!isText(r.name)) continue;
    if (!several) out.push({ hyp: `kk:${id}#${r.name}`, name: r.name });
    else if (isTexts(r.points)) for (const p of r.points) out.push({ hyp: `kk:${id}/${p}#${r.name}`, name: r.name });
  }
  return out;
}

// the entry and reading a reading id names, or null
function aliasTarget(cat: Catalogue, target: unknown, current: Table): { entry: Table; reading: Table } | null {
  const m = typeof target === "string" ? ALIAS_FORM.exec(target) : null;
  if (!m) return null;
  const e = current.id === m[1] ? current : cat.entryOf(m[1]);
  if (!e) return null;
  for (const { hyp, name } of readingIds(e)) {
    if (hyp === target) {
      const r = readingsOf(e).find((x) => x.name === name);
      if (r) return { entry: e, reading: r };
    }
  }
  return null;
}

function aliasNomodelEnd(r: Table): boolean {
  const kore = r.kore;
  return isTable(kore) && sameSet(Object.keys(kore), ["end"]) && isTable(kore.end) && sameSet(Object.keys(kore.end), ["nomodel"]);
}

function handWrittenKore(entry: Table): boolean {
  const files = get(entry.text, "files");
  return entry.kind === "text" && get(entry.text, "kompile") === "not-run" && isTexts(files) && files.length === 1 && files[0].endsWith(".kore");
}

function openIdsOf(kore: unknown): Set<string> {
  const end = get(kore, "end");
  if (!isTable(end) || !sameSet(Object.keys(end), ["open"])) return new Set();
  const ids = isText(end.open) ? [end.open] : end.open;
  return isTexts(ids) ? new Set(ids) : new Set();
}

function koreOpenIds(kore: unknown): Set<string> {
  const ids = get(kore, "open");
  return isTexts(ids) ? new Set(ids) : new Set();
}

function restsOf(entry: Table): string[] { return isTexts(entry.rests_on) ? entry.rests_on : []; }

// ---- cause 1: the form of one entry --------------------------------------------------------------

function basisFaults(f: Faults, basis: unknown, where: string): void {
  // SCHEMA.md 2.1 and 2.2: [[ruling.basis]] at least one, each source (closed list), locator, quote
  if (!Array.isArray(basis) || basis.length === 0) { f.add("no-basis", `${where}: no basis`); return; }
  basis.forEach((b, i) => {
    if (!isTable(b) || !SOURCES.includes(b.source as string)) f.add("basis-source", `${where}.basis[${i}]: source is not one of ${SOURCES.join(", ")}`);
    else if (!isText(b.locator) || !isText(b.quote)) f.add("basis-fields", `${where}.basis[${i}]: no locator or no quote`);
    else {
      const more = extra(b, ["source", "locator", "quote"]);
      if (more.length) f.add("unknown-field", `${where}.basis[${i}] has fields ${more.join(", ")}, not of source, locator and quote`);
    }
  });
}

function schemaFaults(cat: Catalogue, e: Entry, entry: Table): Fault[] {
  const f = new Faults("schema");
  const cid = e.id;
  // SCHEMA.md 2.1: the top-level fields
  for (const k of extra(entry, TOP_KEYS)) f.add("unknown-field", `unknown field ${k}`);
  const kind = entry.kind;
  if (typeof kind !== "string" || !has(KIND_DIR, kind)) { f.add("kind", "kind is not case or text"); return f.list; }
  // SCHEMA.md 1 and 2.1: the id is the directory's name, of its kind's form, under its kind's directory
  if (entry.id !== cid) f.add("id", `id is not the directory name ${cid}`);
  if (!ID_FORM[kind].test(cid)) f.add("id-form", `the id of a ${kind} has the form ${kind === "case" ? "cNN-name" : "tNN-name"}`);
  if (e.dir.split("/")[0] !== KIND_DIR[kind]) f.add("kind-directory", `a ${kind} entry stands under ${KIND_DIR[kind]}/`);
  // SCHEMA.md 2.1, "The families"
  if (has(entry, "family")) {
    if (!FAMILIES.includes(entry.family as string)) f.add("family", `family ${show(entry.family)} is not one of ${FAMILIES.join(", ")}`);
  } else if (cat.familyRequired) f.add("family", "no family");
  if (!isText(entry.subject)) f.add("subject", "no subject");
  if (has(entry, "retro") && !isTexts(entry.retro)) f.add("retro", "retro is not a list of row ids");
  if (has(entry, "origin") && !isText(entry.origin)) f.add("origin", "origin is not a text");
  layoutFaults(f, entry);

  // SCHEMA.md 2.1: [text]
  const text = entry.text;
  if (!isTable(text)) { f.add("text", "no [text]"); return f.list; }
  for (const k of extra(text, TEXT_KEYS)) f.add("unknown-field", `unknown field text.${k}`);
  if (!KOMPILE.includes(text.kompile as string)) f.add("text-kompile", `text.kompile is not one of ${KOMPILE.join(", ")}`);
  const files = text.files, decl = text.declaration;
  if ((files === undefined) === (decl === undefined)) f.add("text-files", "[text] has exactly one of files and declaration");
  else if (decl !== undefined) {
    if (kind !== "text") f.add("text-declaration", "only a text entry quotes a declaration");
    if (!isTable(decl) || !SOURCES.includes(decl.source as string) || !isText(decl.locator) || !isText(decl.quote))
      f.add("text-declaration", "text.declaration needs source, locator and quote");
    if (text.kompile === "accepts" || text.kompile === "rejects") f.add("text-declaration", "a declaration quoted alone is not kompiled: text.kompile is not-run");
  } else if (!isTexts(files) || files.length === 0) f.add("text-files", "text.files is not a list of file names");
  else {
    // SCHEMA.md 2.1 (the example's comment): a case's files are def.k and pgm; a text entry's one K or KORE file
    if (kind === "case" && !(files.length === 2 && files[0] === "def.k" && files[1] === "pgm")) f.add("text-files", "the files of a case are def.k and pgm");
    if (kind === "text" && files.length !== 1) f.add("text-files", "a text entry has one K or KORE file");
    for (const name of files) {
      if (path.basename(name) !== name || !fs.existsSync(path.join(e.abs, name)) || !fs.statSync(path.join(e.abs, name)).isFile())
        f.add("text-files", `text.files: no file ${name} in the entry`);
    }
  }
  if (has(text, "frontend") && !FRONTEND.includes(text.frontend as string)) f.add("text-frontend", `text.frontend is not one of ${FRONTEND.join(", ")}`);
  if (text.frontend === "differs" && !isText(text.frontend_difference)) f.add("text-frontend", 'text.frontend = "differs" needs frontend_difference');

  // SCHEMA.md 2.1: [ruling]
  const ruling = entry.ruling;
  if (!isTable(ruling)) { f.add("ruling", "no [ruling]"); return f.list; }
  for (const k of extra(ruling, RULING_KEYS)) f.add("unknown-field", `unknown field ruling.${k}`);
  const status = ruling.status;
  if (!STATUSES.includes(status as string)) { f.add("status", `ruling.status is not one of ${STATUSES.join(", ")}`); return f.list; }
  refusesFaults(f, entry, ruling);
  if (has(entry, "reading") && !Array.isArray(entry.reading) || has(entry, "disposition") && !Array.isArray(entry.disposition)
    || readingsOf(entry).length !== (Array.isArray(entry.reading) ? entry.reading.length : 0)
    || tablesOf(entry.disposition).length !== (Array.isArray(entry.disposition) ? entry.disposition.length : 0)) {
    f.add("arrays", "reading and disposition are arrays of tables");
    return f.list;
  }
  const readings = readingsOf(entry);
  const names = readings.map((r) => r.name);

  // SCHEMA.md 2.4: [default] / [[default]], against the entry alone; no two entries name one parameter
  if (has(entry, "default")) {
    defaultsFaults(f, entry.default, names, status as string);
    for (const d of defaultsOf(entry)) {
      const p = d.parameter;
      const others = isText(p) ? [...new Set((cat.parameters.get(p) ?? []).filter((i) => i !== cid))].sort() : [];
      if (others.length) f.add("parameter-shared", `default.parameter ${p} is also the parameter of ${others.map((i) => `kk:${i}`).join(", ")}: a parameter names one entry`);
    }
  }
  pointsFaults(f, entry);

  // SCHEMA.md 2.1 and 2.2, "disposition": implementation, is, reason; at a settled entry `difference` only
  const seen = new Set<string>();
  tablesOf(entry.disposition).forEach((d, i) => {
    const impl = d.implementation, how = d.is;
    if (!isText(impl) || !isText(d.reason) || !isText(how)) { f.add("disposition", `disposition[${i}] needs implementation, is and reason`); return; }
    for (const k of extra(d, ["implementation", "is", "reason"])) f.add("unknown-field", `unknown field disposition[${i}].${k}`);
    // SCHEMA.md 2.2, last item: the implementations are named haskell, llvm, kcore and kore.k (a
    // [[note]] may name any tool, and is not held to these)
    if (!IMPLEMENTATIONS.includes(impl)) f.add("disposition", `disposition[${i}].implementation ${impl} is not one of ${IMPLEMENTATIONS.join(", ")}`);
    if (seen.has(impl)) f.add("disposition", `two dispositions name ${impl}`);
    seen.add(impl);
    const colon = how.indexOf(":");
    const form = colon < 0 ? how : how.slice(0, colon), name = colon < 0 ? "" : how.slice(colon + 1);
    if (status === "unsettled" && (form === "reading" || form === "coincides")) {
      if (!names.includes(name)) f.add("disposition", `disposition[${i}]: is = "${how}" names no reading`);
    } else if (how !== "difference") {
      f.add("disposition", `disposition[${i}]: at a ${status} entry is = ${status === "unsettled" ? '"difference", "reading:<name>" or "coincides:<name>"' : '"difference"'}`);
    }
  });
  // SCHEMA.md 2.1: [[observe]] (its form only: whether the pointer holds reads kore.txt, left out)
  if (has(entry, "observe") && (!Array.isArray(entry.observe) || tablesOf(entry.observe).length !== entry.observe.length)) f.add("observe", "observe is an array of tables");
  tablesOf(entry.observe).forEach((o, i) => {
    if (!OBSERVED.includes(o.file as string) || has(o, "contains") === has(o, "absent") || !isText(o.contains ?? o.absent))
      f.add("observe", `observe[${i}] needs file (${OBSERVED.join(" or ")}) and one of contains and absent`);
    for (const k of extra(o, ["file", "contains", "absent"])) f.add("unknown-field", `unknown field observe[${i}].${k}`);
  });
  // SCHEMA.md 2.1: [[note]], implementation and text
  if (has(entry, "note") && (!Array.isArray(entry.note) || tablesOf(entry.note).length !== entry.note.length)) f.add("note", "note is an array of tables");
  tablesOf(entry.note).forEach((n, i) => {
    if (!isText(n.implementation) || !isText(n.text)) f.add("note", `note[${i}] needs implementation and text`);
    for (const k of extra(n, ["implementation", "text"])) f.add("unknown-field", `unknown field note[${i}].${k}`);
  });

  // SCHEMA.md 2.2, "rests_on": entries, each named by its full id; a settled entry rests only on
  // settled entries, but where its open set names the unsettled one (its open [ruling.kore].end, or
  // at a text with no end its [ruling.kore].open): it then rests on it at the KORE level only
  let rests: string[] = [];
  if (has(entry, "rests_on") && !isTexts(entry.rests_on)) f.add("rests-on", "rests_on is not a list of entries");
  else rests = restsOf(entry);
  const kore = ruling.kore;
  const koreOnly = new Set([...openIdsOf(kore), ...koreOpenIds(kore)]);
  for (const r of rests) {
    if (!cat.named(r)) f.add("rests-on-none", `rests_on: ${r} names no entry`);
    else if (status === "settled" && cat.statusOf(r) !== "settled" && !koreOnly.has(r))
      f.add("rests-on-unsettled", `a settled entry rests on ${r}, which is ${cat.statusOf(r)}, and its open set does not name it`);
  }
  // SCHEMA.md 2.2, "holds_under": its form only, at a settled entry; unsettled entries, each once, none of rests_on
  if (has(entry, "holds_under")) {
    const holds = entry.holds_under;
    if (status !== "settled") f.add("holds-under", "holds_under stands at an entry that is not settled");
    if (!isTexts(holds) || holds.length === 0 || !distinct(holds)) f.add("holds-under", "holds_under is not a non-empty list of entries, each once");
    else for (const h of holds) {
      if (!cat.named(h)) f.add("holds-under", `holds_under: ${h} names no entry`);
      else if (cat.statusOf(h) === "settled") f.add("holds-under", `holds_under: ${h} is settled`);
      else if (rests.includes(h)) f.add("holds-under", `holds_under: ${h} is also in rests_on`);
    }
  }

  // SCHEMA.md 2.1 and 2.2: reason and basis
  if (!isText(ruling.reason)) f.add("reason", "ruling: no reason");
  basisFaults(f, ruling.basis, "ruling");
  // SCHEMA.md 2.1 and 2.3: [ruling.kore]
  if (kore !== undefined && !isTable(kore)) f.add("kore", "ruling.kore is not a table");
  else if (isTable(kore)) {
    for (const k of extra(kore, KORE_KEYS)) f.add("unknown-field", `unknown field ruling.kore.${k}`);
    // a statement and its basis, or (2.3, "end alone") at a hand-written KORE text an end with no statement and no basis
    if (has(kore, "statement") || !has(kore, "end")) {
      if (!isText(kore.statement)) f.add("kore-statement", "ruling.kore: no statement");
      else basisFaults(f, kore.basis, "ruling.kore");
    } else if (has(kore, "basis") || !handWrittenKore(entry)) f.add("kore-statement", "ruling.kore holds end alone only at a hand-written KORE text, with no basis");
    if (has(kore, "end")) endFormFaults(f, cat, e, entry, kore.end, "ruling.kore.end", {});
    if (has(kore, "default_end")) defaultEndFaults(f, cat, e, entry);
    if (has(kore, "open")) koreOpenFaults(f, cat, entry);
    if (has(kore, "rests_on")) {
      // SCHEMA.md 2.2, "[ruling.kore].rests_on": full ids, each once, among rests_on
      const used = kore.rests_on;
      if (!isTexts(used) || !distinct(used)) f.add("kore-rests-on", "ruling.kore.rests_on is a list of ids, each once");
      else for (const r of used) {
        if (!cat.named(r)) f.add("kore-rests-on", `ruling.kore.rests_on: ${show(r)} names no entry by its full id`);
        else if (!rests.includes(r)) f.add("kore-rests-on", `ruling.kore.rests_on: ${r} is not one of rests_on`);
      }
    }
    p3Faults(f, cat, kore);
  }
  readingEndFaults(f, cat, e, entry);
  externalQuoteFaults(f, cat, entry);
  rulesFaults(f, entry);
  // SCHEMA.md 1 (start.kore) and 2.3, "The start": start.kore stands beside a hand-written KORE text
  if (kind === "text" && fs.existsSync(path.join(e.abs, START)) && !handWrittenKore(entry)) f.add("start", `${START} stands beside a hand-written KORE text only`);

  const answers = ["finals", "finals_canonical", "statement"].filter((k) => has(ruling, k));
  if (status === "settled") {
    // SCHEMA.md 2.1: interpreter, unsupported_ticket and separates are an unsettled case's
    for (const k of ["interpreter", "unsupported_ticket", "separates"]) if (has(ruling, k)) f.add("settled-field", `ruling.${k} belongs to an unsettled case`);
    if (readings.length) f.add("settled-reading", "a settled entry has no reading");
    if (kind === "case") {
      // SCHEMA.md 2.1: a settled case's ruling is its finals
      if (has(ruling, "statement") || has(ruling, "form")) f.add("case-statement", "the ruling of a case is its finals, not a statement");
      if (!["finals", "finals_canonical"].some((k) => isTexts(ruling[k]))) f.add("case-finals", "a settled case needs finals (a list of terms; [] for no final configuration)");
    } else {
      // SCHEMA.md 3: a settled text entry has statement and form
      if (has(ruling, "finals") || has(ruling, "finals_canonical")) f.add("text-finals", "the ruling of a text entry is a statement, not finals");
      if (!isText(ruling.statement)) f.add("text-statement", "a settled text entry needs a statement");
      const form = ruling.form;
      if (typeof form !== "string" || !has(FORMS, form)) f.add("form", `ruling.form is not one of ${Object.keys(FORMS).join(", ")}`);
      else {
        for (const k of FORMS[form]) if (!has(ruling, k)) f.add("form-field", `form = "${form}" needs ${k}`);
        // SCHEMA.md 3: invalid is of a hand-written KORE text only
        if (form === "invalid" && !handWrittenKore(entry)) f.add("form-invalid", 'form = "invalid" is of a hand-written KORE text only: one .kore file in text.files, text.kompile not-run');
        if (FORMS[form].includes("other") && isText(ruling.other) && !cat.named(ruling.other)) f.add("form-other", `ruling.other: ${ruling.other} names no entry`);
      }
    }
  } else {
    // SCHEMA.md 2.2, "unsettled": no answer of its own, at least two readings (an alias counting
    // through its target, 2.4), each with name, statement, one answer, consequence
    if (answers.length) f.add("unsettled-answer", `an unsettled entry has no answer of its own (${answers.join(", ")}): its readings carry one each`);
    const targets = new Set(readings.filter((r) => isAlias(r) && typeof r.same_as === "string").map((r) => r.same_as));
    if (readings.filter((r) => !isAlias(r)).length + targets.size < 2) f.add("readings-two", "an unsettled entry needs at least two readings");
    if (!distinct(names)) f.add("reading-names", "two readings have one name");
    aliasFaults(f, cat, entry);
    readings.forEach((r, i) => {
      if (isAlias(r)) return;
      for (const k of extra(r, READING_KEYS)) f.add("unknown-field", `unknown field reading[${i}].${k}`);
      if (!isText(r.name) || !isText(r.statement)) f.add("reading-fields", `reading[${i}] needs name and statement`);
      const hasFinals = ["finals", "finals_canonical"].some((k) => isTexts(r[k]));
      if (hasFinals === isText(r.answer)) f.add("reading-answer", `reading[${i}] needs one answer: finals, or answer in prose`);
      if (!isText(r.consequence)) f.add("reading-fields", `reading[${i}] needs a consequence`);
      valueFormFaults(f, entry, i, r);
    });
    if (kind === "case") {
      // SCHEMA.md 2.1 and 2.2, "interpreter"
      const interp = ruling.interpreter;
      if (!INTERPRETERS.includes(interp as string) && !names.includes(interp)) f.add("interpreter", 'an unsettled case needs interpreter: a reading\'s name, "outside", "refused", "unsupported" or "not-run"');
      else if (interp === "unsupported" && !isText(ruling.unsupported_ticket)) f.add("interpreter", 'interpreter = "unsupported" needs unsupported_ticket, the ticket that covers the construct');
      else if (interp === "refused" && !rests.some((r) => cat.statusOf(r) === "unsettled"))
        // the necessary condition only: which refusal reason names which point was tools/korek.py's REFUSALS, deleted
        f.add("interpreter", 'interpreter = "refused" needs an unsettled entry in rests_on whose open point the refusal names');
      else if (interp === "outside" && !seen.has(INTERPRETER)) f.add("interpreter", `interpreter = "outside" needs a disposition for ${INTERPRETER}`);
      else if (interp !== "outside" && seen.has(INTERPRETER)) f.add("interpreter", `a disposition names ${INTERPRETER}, whose reading interpreter gives: only interpreter = "outside" has one`);
      if (interp !== "unsupported" && has(ruling, "unsupported_ticket")) f.add("interpreter", 'ruling.unsupported_ticket belongs to interpreter = "unsupported"');
      if (interp === "not-run" && !tablesOf(entry.note).some((n) => n.implementation === INTERPRETER))
        f.add("interpreter", `interpreter = "not-run" needs a [[note]] of implementation ${INTERPRETER} saying why the run was not made`);
      // SCHEMA.md 2.1: separates, mutations of MUTATIONS.toml
      if (has(ruling, "separates")) {
        if (!isTexts(ruling.separates)) f.add("separates", "ruling.separates is not a list of mutation ids");
        else if (cat.mutationIds) for (const m of ruling.separates) if (!cat.mutationIds.has(m)) f.add("separates", `ruling.separates: no mutation ${m} in MUTATIONS.toml`);
      }
    } else {
      for (const k of ["interpreter", "unsupported_ticket", "separates"]) if (has(ruling, k)) f.add("settled-field", `ruling.${k} belongs to an unsettled case`);
    }
  }
  return f.list;
}

// SCHEMA.md 2.4 ("[default] ... last in the file") and 2.5 ("[rules] ... the last of entry.toml, after
// every other table"): [rules] is the last table, and [default] the last but [rules]. Read from the
// order of the top-level keys' first appearance.
function layoutFaults(f: Faults, entry: Table): void {
  const keys = Object.keys(entry);
  const rest = keys.filter((k) => k !== "rules");
  if (has(entry, "rules") && keys[keys.length - 1] !== "rules") f.add("layout", `[rules] is not the last table of entry.toml (${keys.slice(keys.indexOf("rules") + 1).join(", ")} after it)`);
  if (has(entry, "default") && rest[rest.length - 1] !== "default") f.add("layout", `[default] is not written last (but for [rules]): ${rest.slice(rest.indexOf("default") + 1).join(", ")} after it`);
}

// SCHEMA.md 2.1 and 3: [ruling].refuses is the boolean true, at a settled text entry of form means
function refusesFaults(f: Faults, entry: Table, ruling: Table): void {
  if (!has(ruling, "refuses")) return;
  if (ruling.refuses !== true) f.add("refuses", "ruling.refuses is true where it stands, and is otherwise left out");
  if (entry.kind !== "text" || ruling.status !== "settled" || ruling.form !== "means") f.add("refuses", "ruling.refuses stands at a settled text entry of form means only");
}

function refusesItself(ruling: Table): boolean {
  return ruling.form === "invalid" || (ruling.form === "means" && ruling.refuses === true);
}

// SCHEMA.md 2.4: [default], or [[default]], a non-empty array of tables each with a point, no two of
// one point or one parameter
function defaultsFaults(f: Faults, value: unknown, names: unknown[], status: string): void {
  if (isTable(value)) { defaultFaults(f, value, names, status, "default", DEFAULT_KEYS); return; }
  if (!Array.isArray(value) || value.length === 0) { f.add("default-form", "default is a table, [default], or a non-empty array of tables, [[default]]"); return; }
  const points = new Map<string, number[]>(), parameters = new Map<string, number[]>();
  value.forEach((d, i) => {
    const where = `default[${i}]`;
    defaultFaults(f, d, names, status, where, POINT_DEFAULT_KEYS);
    if (!isTable(d)) return;
    if (!isDescriptive(d.point)) f.add("default-point", `${where}.point is the name of one of the entry's open points, a descriptive name, lower-case words joined by hyphens, never a catalogue or ticket id`);
    else points.set(d.point as string, [...(points.get(d.point as string) ?? []), i]);
    if (isText(d.parameter)) parameters.set(d.parameter, [...(parameters.get(d.parameter) ?? []), i]);
  });
  for (const [p, at] of points) if (at.length > 1) f.add("default-point", `default tables ${at.join(", ")} are of one point, ${p}: one table per point`);
  for (const [p, at] of parameters) if (at.length > 1) f.add("default-parameter", `default tables ${at.join(", ")} name one parameter, ${p}: a parameter decides one point`);
}

function defaultFaults(f: Faults, d: unknown, names: unknown[], status: string, where: string, keys: string[]): void {
  if (!isTable(d)) { f.add("default-form", `${where} is not a table`); return; }
  for (const k of extra(d, keys)) f.add("unknown-field", `unknown field ${where}.${k}`);
  if (status !== "unsettled") f.add("default-settled", `${where} stands at an unsettled entry only: a settled entry leaves no point open`);
  if (!isDescriptive(d.parameter)) f.add("default-parameter", `${where}.parameter is a descriptive name, lower-case words joined by hyphens, never a catalogue or ticket id`);
  if (has(d, "reading") === has(d, "policy")) f.add("default-form", `${where} has exactly one of reading and policy`);
  if (has(d, "reading")) {
    if (!isText(d.reading) || !names.includes(d.reading)) f.add("default-reading", `${where}.reading ${show(d.reading)} is no [[reading]] of the entry`);
    if (has(d, "picks")) f.add("default-form", `${where}.picks stands with policy only`);
  }
  if (has(d, "policy")) {
    const picks = d.picks;
    if (!isText(d.policy)) f.add("default-form", `${where}.policy is not a text`);
    if (!isTexts(picks) || !distinct(picks) || picks.length < 2) f.add("default-picks", `${where}: a policy needs picks, the two or more readings it can pick, each once`);
    else for (const p of picks) if (!names.includes(p)) f.add("default-reading", `${where}.picks: ${show(p)} is no [[reading]] of the entry`);
  }
  if (d.decided_by !== DECIDED_BY) f.add("default-decided-by", `${where}.decided_by is "${DECIDED_BY}", who decides a default`);
  if (!isText(d.reason)) f.add("default-reason", `${where}: no reason`);
}

// SCHEMA.md 2.4, "A reading's points": at an entry of several points every reading has points, a
// non-empty list of descriptive names, each once; none beside [default]; a [[default]] table's reading
// or picks are readings of its point
function pointsFaults(f: Faults, entry: Table): void {
  const readings = readingsOf(entry);
  const several = severalPoints(entry);
  let pointed = false;
  readings.forEach((r, i) => {
    if (!has(r, "points")) {
      if (several) f.add("reading-points", `reading[${i}] has no points at an entry of several points, where every reading names the non-empty list of the points it is of`);
      return;
    }
    pointed = true;
    const p = r.points;
    if (!isTexts(p) || p.length === 0 || !distinct(p) || !p.every(isDescriptive))
      f.add("reading-points", `reading[${i}].points is a non-empty list of the names of the points the reading is of, each once, each a descriptive name`);
  });
  if (pointed && isTable(entry.default)) f.add("reading-points", "a [[reading]] has points beside [default], the form of an entry of one point: an entry of several points writes [[default]], one table per point");
  if (Array.isArray(entry.default)) {
    entry.default.forEach((d, i) => {
      if (!isTable(d) || !isText(d.point)) return;
      const own = readingsOfPoint(entry, d.point);
      const named = isText(d.reading) ? [d.reading] : isTexts(d.picks) ? d.picks : [];
      for (const n of named) if (!own.includes(n)) f.add("default-reading", `default[${i}]: ${show(n)} is no reading of point ${d.point}, whose readings are those whose points name it: ${show(own)}`);
    });
  }
}

// SCHEMA.md 2.4, "A reading's value": one of the five at an entry of one point; at an entry of
// several points a table keyed by exactly the reading's points
function valueFormFaults(f: Faults, entry: Table, i: number, r: Table): void {
  if (!has(r, "value")) return;
  const value = r.value, where = `reading[${i}].value`;
  if (!severalPoints(entry)) {
    if (isTable(value)) f.add("value-form", `${where} is a table at an entry of one point, whose value is one of ${READING_VALUES.join(", ")}`);
    else if (!READING_VALUES.includes(value as string)) f.add("value-form", `${where} ${show(value)} is not one of ${READING_VALUES.join(", ")}`);
    return;
  }
  const points = r.points;
  if (!isTexts(points) || points.length === 0) return;
  if (!isTable(value)) { f.add("value-form", `${where} ${show(value)} is no table at an entry of several points, whose value is a table keyed by the reading's points`); return; }
  const missing = points.filter((p) => !has(value, p)).sort();
  const more = Object.keys(value).filter((k) => !points.includes(k)).sort();
  if (missing.length) f.add("value-form", `${where} has no key for ${missing.join(", ")}, a point of the reading's points`);
  if (more.length) f.add("value-form", `${where} has a key ${more.join(", ")}, which the reading's points does not name`);
  for (const p of points) if (has(value, p) && !READING_VALUES.includes(value[p] as string)) f.add("value-form", `${where}.${p} ${show(value[p])} is not one of ${READING_VALUES.join(", ")}`);
}

// SCHEMA.md 2.4, "A reading alias": name and same_as only (a case alias with its finals, or a
// nomodel [reading.kore.end] in their place); same_as a reading id of the catalogue, no chain, no
// cycle; no [default] beside aliases; own readings and aliases not at one point; no alias at an
// entry of several points
function aliasFaults(f: Faults, cat: Catalogue, entry: Table): void {
  const readings = readingsOf(entry);
  const aliases = readings.map((r, i) => [i, r] as const).filter(([, r]) => isAlias(r));
  if (!aliases.length) return;
  const several = severalPoints(entry);
  if (several) f.add("alias-points", "an alias (same_as) stands at an entry of one point only: it carries no points, and its point at an entry of several is not ruled");
  else if (readings.some((r) => !isAlias(r))) f.add("alias-mixed", "an entry of one point holds its own readings or aliases (same_as), not both: they would be of its one point");
  if (isTable(entry.default)) f.add("alias-default", "an entry whose readings are aliases (same_as) carries no [default] for their point: the target's registry row decides it");
  const isCase = entry.kind === "case";
  for (const [i, r] of aliases) {
    const where = `reading[${i}]`;
    const more = extra(r, isCase ? CASE_ALIAS_KEYS : ALIAS_KEYS);
    if (isCase) {
      if (more.length || !isText(r.name)) f.add("alias-fields", `${where}: a case alias holds name, same_as and its finals (finals or finals_canonical) only${more.length ? `, not ${more.join(", ")}: they are read from its target` : ""}`);
      const held = ALIAS_FINALS.filter((k) => has(r, k));
      if (has(r, "kore")) {
        if (!aliasNomodelEnd(r)) f.add("alias-fields", `${where}.kore: a case alias's kore holds end alone, whose one key is nomodel`);
        if (held.length) f.add("alias-fields", `${where}: a case alias whose end is no model holds no finals (${held.join(", ")}): under no model the program has no final configuration`);
      } else if (!held.length) f.add("alias-fields", `${where}: a case alias needs its finals (finals or finals_canonical), or, where its target's reading leaves the case no model, a [reading.kore.end] of nomodel`);
      for (const k of held) if (!isTexts(r[k])) f.add("alias-fields", `${where}.${k} is a list of texts`);
    } else if (more.length || !isText(r.name)) {
      f.add("alias-fields", `${where}: an alias holds name and same_as only${more.length ? `, not ${more.join(", ")}: they are read from its target` : ""}`);
    }
    const target = r.same_as;
    if (typeof target !== "string" || !ALIAS_FORM.test(target)) { f.add("alias-target", `${where}.same_as is no reading id kk:<id>[/<point>]#<reading>`); continue; }
    const found = aliasTarget(cat, target, entry);
    if (!found) { f.add("alias-target", `${where}.same_as: ${target} is no reading id of the catalogue`); continue; }
    if (!isAlias(found.reading)) continue;
    const mine = several || !isText(r.name) ? null : `kk:${entry.id}#${r.name}`;
    let cycle = target === mine;
    let cur: Table = found.reading;
    const visited = new Set([target]);
    while (!cycle && isAlias(cur)) {
      const next = cur.same_as;
      if (next === mine) cycle = true;
      else if (typeof next !== "string" || visited.has(next)) break;
      else {
        visited.add(next);
        const step = aliasTarget(cat, next, entry);
        if (!step) break;
        cur = step.reading;
      }
    }
    if (cycle) f.add("alias-cycle", `${where}.same_as: ${target} leads back to this reading: a cycle`);
    else f.add("alias-chain", `${where}.same_as: ${target} is itself an alias (of ${String(found.reading.same_as)}): a target is a reading of its own, never a chain`);
  }
}

// SCHEMA.md 2.2, "A value stated by reference", "External quotes": an array of tables of pin,
// locator, text (non-empty texts) and verified (a bool); each pin a [[spec]] of specs/SPECS.toml; each
// external_quote[N] cited in reason, the statements and a reading's statement, answer, consequence an
// index of the array. No pinned copy is read.
function externalQuoteFaults(f: Faults, cat: Catalogue, entry: Table): void {
  const ruling = entry.ruling as Table;
  const quotes = has(ruling, "external_quote") ? ruling.external_quote : [];
  if (!Array.isArray(quotes) || !quotes.every(isTable)) { f.add("external-quote", "ruling.external_quote is an array of tables"); return; }
  if (quotes.length && cat.specFault) f.add("external-quote", cat.specFault);
  (quotes as Table[]).forEach((q, i) => {
    const where = `ruling.external_quote[${i}]`;
    for (const k of extra(q, EXTERNAL_QUOTE_KEYS)) f.add("unknown-field", `unknown field ${where}.${k}`);
    for (const k of EXTERNAL_QUOTE_KEYS) {
      if (!has(q, k)) f.add("external-quote", `${where} needs ${k}`);
      else if (k === "verified") { if (typeof q[k] !== "boolean") f.add("external-quote", `${where}.verified is not true or false`); }
      else if (!isText(q[k])) f.add("external-quote", `${where}.${k} is not a text`);
    }
    if (cat.specNames && isText(q.pin) && !cat.specNames.has(q.pin)) f.add("external-quote", `${where}.pin ${q.pin} names no [[spec]] of specs/SPECS.toml`);
  });
  const cited: [string, unknown][] = [["ruling.reason", ruling.reason], ["ruling.statement", ruling.statement], ["ruling.kore.statement", get(ruling.kore, "statement")]];
  readingsOf(entry).forEach((r, i) => { for (const k of ["statement", "answer", "consequence"]) cited.push([`reading[${i}].${k}`, r[k]]); });
  for (const [where, prose] of cited) {
    if (typeof prose !== "string") continue;
    const missing = [...new Set([...prose.matchAll(EXTERNAL_QUOTE_CITE)].map((m) => Number(m[1])).filter((n) => n >= quotes.length))].sort((a, b) => a - b);
    for (const n of missing) f.add("external-quote-cite", `${where} cites external_quote[${n}], and the entry has ${quotes.length} ruling.external_quote tables`);
  }
}

// SCHEMA.md 2.5: [rules], one non-empty list of strings per kind of construct (a kind ruled none of is
// left out), and `undescribed`, each one of the entry's hook claims ([rules].hook or [ruling].hook); a
// hook-value entry (form = "hook-value") does not repeat its [ruling].hook in [rules]. The names are
// opaque strings.
function rulesFaults(f: Faults, entry: Table): void {
  if (!has(entry, "rules")) return;
  const rules = entry.rules;
  if (!isTable(rules)) { f.add("rules", "rules is a table, [rules]"); return; }
  for (const k of extra(rules, [...RULE_KINDS, "undescribed"])) f.add("unknown-field", `unknown field rules.${k}`);
  for (const k of [...RULE_KINDS, "undescribed"]) {
    if (has(rules, k) && (!isTexts(rules[k]) || (rules[k] as string[]).length === 0 || !(rules[k] as string[]).every(isText)))
      f.add("rules", `rules.${k} is a non-empty list of names (a kind the entry rules none of is left out)`);
  }
  const rulingHook = get(entry.ruling, "hook");
  const rulingHooks = isText(rulingHook) ? [rulingHook] : isTexts(rulingHook) ? rulingHook : [];
  const hooks = [...(isTexts(rules.hook) ? rules.hook : []), ...rulingHooks];
  if (isTexts(rules.undescribed)) for (const h of rules.undescribed) if (!hooks.includes(h)) f.add("rules-undescribed", `rules.undescribed: ${h} is none of the entry's hook claims ([rules].hook or [ruling].hook)`);
  if (isTexts(rules.hook) && get(entry.ruling, "form") === "hook-value") for (const h of rules.hook) if (rulingHooks.includes(h)) f.add("rules-hook-repeated", `rules.hook repeats ${h}, which [ruling].hook names already`);
}

// SCHEMA.md 2.3, "The open set of a text with no end", [ruling.kore].open: its form only
function koreOpenFaults(f: Faults, cat: Catalogue, entry: Table): void {
  const ruling = entry.ruling as Table, kore = ruling.kore as Table;
  const value = kore.open, where = "ruling.kore.open";
  if (entry.kind !== "text") f.add("kore-open", `${where} stands at a text entry only`);
  if (has(kore, "end")) f.add("kore-open", `${where} stands at a text with no ruling.kore.end; beside an end, the end states the open set`);
  if (!isTexts(value) || value.length === 0 || !distinct(value)) { f.add("kore-open", `${where} is a non-empty list of ids, each once`); return; }
  const rests = restsOf(entry), own = `kk:${entry.id}`;
  const prose = [kore.statement, ruling.reason].filter(isText).join(" ");
  for (const one of value) {
    if (!cat.named(one)) { f.add("kore-open", `${where}: ${show(one)} names no entry by its full id`); continue; }
    if (cat.statusOf(one) !== "unsettled") f.add("kore-open", `${where}: ${one} is settled and has no open point`);
    if (one !== own && !rests.includes(one)) f.add("kore-open", `${where}: ${one} is neither this entry nor one of rests_on`);
    if (!new RegExp(escapeRe(one) + "(?![a-z0-9-])").test(prose)) f.add("kore-open-unnamed", `${where}: ${one} is named neither in ruling.kore.statement nor in ruling.reason`);
  }
}

// SCHEMA.md 2.3, "The P3 record": [[ruling.kore.p3]], records of nomodel (a non-empty set of full
// ids), under ("strict" or "default"), evidence (closed list) and certificate exactly where evidence
// is certified; a nomodel end needs a record under strict with its set, a nomodel default_end one
// under default (native/tools/expect.ts checks the same, ENTRY_P3, on the entries it reads)
function p3Faults(f: Faults, cat: Catalogue, kore: Table): void {
  const records = has(kore, "p3") ? kore.p3 : [];
  const sets = new Map<string, string[]>();
  if (!Array.isArray(records) || !records.every(isTable)) f.add("p3", "ruling.kore.p3 is an array of tables, [[ruling.kore.p3]]");
  else (records as Table[]).forEach((r, i) => {
    const where = `ruling.kore.p3[${i}]`;
    for (const k of extra(r, P3_KEYS)) f.add("unknown-field", `unknown field ${where}.${k}`);
    const ids = r.nomodel;
    if (!isTexts(ids) || ids.length === 0 || !distinct(ids)) f.add("p3", `${where}.nomodel is a non-empty array of full ids, each once`);
    else for (const id of ids) if (!cat.named(id)) f.add("p3", `${where}.nomodel: ${show(id)} names no entry by its full id`);
    if (!P3_UNDER.includes(r.under as string)) f.add("p3", `${where}.under is one of ${P3_UNDER.join(", ")}`);
    else if (sets.has(r.under as string)) f.add("p3", `${where}: a second record under ${r.under}`);
    else if (isTexts(ids)) sets.set(r.under as string, ids);
    if (!P3_EVIDENCE.includes(r.evidence as string)) f.add("p3", `${where}.evidence is one of ${P3_EVIDENCE.join(", ")}`);
    if ((r.evidence === "certified") !== isText(r.certificate)) f.add("p3", `${where}: certificate is written exactly where evidence is certified`);
  });
  const needs: [string, unknown][] = [["strict", get(kore.end, "nomodel")], ["default", get(kore.default_end, "nomodel")]];
  for (const [under, ids] of needs) {
    if (!isTexts(ids)) continue;
    const rec = sets.get(under);
    if (!rec || !sameSet(rec, ids)) f.add("p3-missing", `the ${under === "strict" ? "ruling.kore.end" : "ruling.kore.default_end"} is nomodel ${show(ids)}, and no [[ruling.kore.p3]] record under ${under} states that set`);
  }
}

interface EndOptions {
  openAt?: Set<string>; // default-mode or reading end: the ids its open may name
  refuseAt?: Set<string>; // default-mode end: the unsettled ids its refused may name
  openRule?: string;
  aliasNomodel?: string; // a case alias's end: its target entry
  taken?: Set<string>; // a reading's end: the reading ids it is under
}

// SCHEMA.md 2.3, "The expected end": exactly one key, each of its own form; finals and nomodel (and
// undetermined) at an unsettled entry are settled at the KORE level, so the KORE-level rests_on names
// no unsettled entry; open names unsettled entries that are the entry or of rests_on; nomodel a
// non-empty set of settled entries that are the entry or of rests_on (a reading id at an end under
// that reading); refused a settled entry, the entry itself only at form invalid or means with
// refuses = true; unwritable a table of sort and entry; undetermined t423 (7); unsupported a ticket.
// An end at a text entry is of a hand-written KORE text, and finals, open and nomodel there need
// start.kore. Patterns are checked to be strings and not parsed.
function endFormFaults(f: Faults, cat: Catalogue, e: Entry, entry: Table, end: unknown, where: string, o: EndOptions): void {
  const ruling = entry.ruling as Table;
  if (!isTable(end) || Object.keys(end).length !== 1 || !END_KEYS.includes(Object.keys(end)[0])) {
    f.add("end-form", `${where} has exactly one of ${END_KEYS.join(", ")}`);
    return;
  }
  const [key, value] = Object.entries(end)[0];
  const status = o.openAt === undefined ? ruling.status : "settled";
  const rests = restsOf(entry), own = `kk:${entry.id}`;
  if (["finals", "nomodel", "undetermined"].includes(key) && status !== "settled") {
    const koreRests = get(ruling.kore, "rests_on");
    const [used, field] = isTexts(koreRests) ? [koreRests, "ruling.kore.rests_on"] : [rests, "rests_on"];
    for (const r of used) if (cat.named(r) && cat.statusOf(r) === "unsettled")
      f.add("end-settled-at-kore", `${where}.${key} at an unsettled entry is settled at the KORE level, so its ${field} names no unsettled entry, and it names ${r}`);
  }
  if (key === "finals") {
    if (!Array.isArray(value) || !value.every(isText)) f.add("end-finals", `${where}.finals is not a list of patterns, each a string`);
  } else if (key === "open") {
    let ids: unknown = isText(value) ? [value] : value;
    if (!isTexts(ids) || ids.length === 0 || !distinct(ids)) { f.add("end-open", `${where}.open is an id, or a non-empty list of ids, each once`); ids = []; }
    for (const one of ids as string[]) {
      if (!cat.named(one)) f.add("end-open", `${where}.open: ${show(one)} names no entry by its full id`);
      else if (cat.statusOf(one) !== "unsettled") f.add("end-open", `${where}.open: ${one} is settled and has no open point`);
      else if (o.openAt !== undefined && !o.openAt.has(one)) f.add("end-open", `${where}.open: ${one} is not ${o.openRule}`);
      else if (one !== own && !rests.includes(one)) f.add("end-open", `${where}.open: ${one} is neither this entry nor one of rests_on`);
    }
  } else if (key === "nomodel") {
    // NOMODELSET (2.3): a non-empty array of distinct ids; the plain string is a fault
    if (!isTexts(value) || value.length === 0 || !distinct(value)) f.add("end-nomodel", `${where}.nomodel is a non-empty array of ids, each once`);
    else for (const v of value) nomodelIdFaults(f, cat, v, where, o, own, rests);
  } else if (key === "refused") {
    if (!cat.named(value)) f.add("end-refused", `${where}.refused: ${show(value)} names no entry by its full id`);
    else if (o.refuseAt?.has(value as string) && cat.statusOf(value as string) === "unsettled") { /* default mode: an id of the open end whose entry decides a default */ }
    else if (cat.statusOf(value as string) !== "settled") f.add("end-refused", `${where}.refused: ${value} is not settled${o.refuseAt === undefined ? "" : ", nor an id of ruling.kore.end whose entry decides a default"}`);
    else if (value === own && !refusesItself(ruling)) f.add("end-refused", `${where}.refused names this entry, whose form is not invalid, nor means with refuses = true`);
  } else if (key === "unwritable") {
    if (!isTable(value) || !sameSet(Object.keys(value), ["sort", "entry"]) || !isText(value.sort) || !isText(value.entry))
      f.add("end-unwritable", `${where}.unwritable is a table of exactly sort and entry, each a string`);
    else if (!cat.named(value.entry.split(" (")[0])) f.add("end-unwritable", `${where}.unwritable.entry: ${show(value.entry)} names no entry by its full id`);
  } else if (key === "undetermined") {
    if (!isTable(value) || !sameSet(Object.keys(value), ["entry"]) || !isText(value.entry)) f.add("end-undetermined", `${where}.undetermined is a table of the one key entry, a string`);
    else if (value.entry !== UNDETERMINED_ENTRY) f.add("end-undetermined", `${where}.undetermined.entry is ${show(value.entry)}, not ${UNDETERMINED_ENTRY}`);
  } else if (!isText(value) || value.startsWith("kk:")) f.add("end-unsupported", `${where}.unsupported is not the name of a ticket`);
  // SCHEMA.md 2.3 ("A value the text names none of", last sentence) and 3: refused at invalid and at refuses = true
  if (ruling.form === "invalid" && key !== "refused") f.add("end-refused", "the end of a text of form invalid is refused");
  if (ruling.refuses === true && key !== "refused") f.add("end-refused", "the end of an entry with refuses = true is refused");
  // SCHEMA.md 2.3, "The start"
  if (entry.kind === "text") {
    if (!handWrittenKore(entry)) f.add("end-text", "an end at a text entry is of a hand-written KORE text only");
    // finals, open and nomodel need the start (2.3, "The start"); check.py also asked it of undetermined,
    // which SCHEMA.md does not
    else if (["finals", "open", "nomodel"].includes(key) && !fs.existsSync(path.join(e.abs, START))) f.add("end-start", `an end of ${key} needs its start, ${START}, in the entry`);
  }
}

function nomodelIdFaults(f: Faults, cat: Catalogue, value: string, where: string, o: EndOptions, own: string, rests: string[]): void {
  const m = ALIAS_FORM.exec(value);
  if (m) {
    // a reading id: only at an end under that reading
    if (!cat.index.has(m[1])) f.add("end-nomodel", `${where}.nomodel: ${value} names no entry by its full id`);
    else if (!o.taken || !o.taken.has(value)) f.add("end-nomodel", `${where}.nomodel: ${value} is a reading id, and the end is not under that reading${o.taken?.size ? ` (it is under ${[...o.taken].sort().join(", ")})` : ": a strict or default-mode end names an entry"}`);
  } else if (!cat.named(value)) f.add("end-nomodel", `${where}.nomodel: ${show(value)} names no entry by its full id`);
  else if (o.aliasNomodel !== undefined) {
    // a case alias's end: the alias's target entry, settled or not, and no other id
    if (value !== o.aliasNomodel) f.add("end-nomodel", `${where}.nomodel: ${value} is not the alias's target entry, ${o.aliasNomodel}, the one id a case alias's nomodel names`);
  } else if (cat.statusOf(value) !== "settled") f.add("end-nomodel", `${where}.nomodel: ${value} is not settled`);
  else if (value !== own && !rests.includes(value)) f.add("end-nomodel", `${where}.nomodel: ${value} is neither this entry nor one of rests_on`);
}

// the default tables (each with a parameter) of the entry a full id names, this entry's own included
function defaultsOfId(cat: Catalogue, entry: Table, id: string): Table[] {
  const other = id === `kk:${entry.id}` ? entry : cat.named(id) ? cat.entryOf(id.slice(3)) : null;
  return defaultsOf(other ?? {}).filter((d) => isText(d.parameter));
}

// SCHEMA.md 2.3, "The default-mode end": beside an open end only
function defaultEndFaults(f: Faults, cat: Catalogue, e: Entry, entry: Table): void {
  const kore = (entry.ruling as Table).kore as Table;
  const value = kore.default_end, where = "ruling.kore.default_end";
  if (!isTable(value)) { f.add("default-end", `${where} is not a table`); return; }
  const strict = openIdsOf(kore);
  if (!strict.size) { f.add("default-end", `${where} stands beside an open ruling.kore.end only: where the end is exact, the default-mode end is that end and is not repeated`); return; }
  defaultEndTableFaults(f, cat, e, entry, value, where, strict, "ruling.kore.end", true);
}

// SCHEMA.md 2.3, "The default-mode end" and "... under a reading": a non-empty readings table of
// parameter = reading, each the default of an entry the open end names or the entry rests on (never
// the entry's own under a reading), its reading that default's reading, a pick, or the policy's own
// name; every id of the open end whose entry has a default has its parameter there; an open naming
// only ids whose entries have none; a refused may name one whose entry has one
function defaultEndTableFaults(f: Faults, cat: Catalogue, e: Entry, entry: Table, value: Table, where: string, strict: Set<string>, strictWhere: string, ownAdmitted: boolean): void {
  const rests = new Set(restsOf(entry)), own = `kk:${entry.id}`;
  const defaults = new Map<string, [string, Table]>();
  const over = [...new Set([...strict, ...rests, ...(ownAdmitted ? [own] : [])])].filter((x) => ownAdmitted || x !== own).sort();
  for (const one of over) for (const d of defaultsOfId(cat, entry, one)) defaults.set(d.parameter as string, [one, d]);
  let readings = value.readings;
  if (!isTable(readings) || Object.keys(readings).length === 0 || !Object.values(readings).every(isText)) {
    f.add("default-end-readings", `${where}.readings is a non-empty table of parameter = reading`);
    readings = {};
  }
  const mine = ownAdmitted ? new Set<string>() : new Set(defaultsOfId(cat, entry, own).map((d) => d.parameter as string));
  for (const [parameter, reading] of Object.entries(readings as Table).sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))) {
    if (mine.has(parameter)) { f.add("default-end-readings", `${where}.readings: ${parameter} is the entry's own default, whose point the reading fixes`); continue; }
    const found = defaults.get(parameter);
    if (!found) { f.add("default-end-readings", `${where}.readings: ${parameter} is the [default] parameter of no entry the end names or the entry rests on`); continue; }
    const [one, d] = found;
    const allowed = has(d, "reading") ? [d.reading] : isTexts(d.picks) ? d.picks : [];
    const policy = !has(d, "reading") && isText(d.policy) ? d.policy : null;
    if (!allowed.includes(reading) && reading !== policy)
      f.add("default-end-readings", `${where}.readings: ${parameter} = ${show(reading)}, where the default of ${one} is ${has(d, "reading") ? show(allowed[0]) : `a pick of ${show(allowed)}`}${policy ? ` or its policy ${show(policy)}` : ""}`);
  }
  const read = new Set(Object.keys(readings as Table).filter((p) => defaults.has(p)).map((p) => defaults.get(p)![0]));
  const withDefault = new Set([...defaults.values()].map(([one]) => one));
  for (const one of [...strict].filter((x) => withDefault.has(x) && !read.has(x)).sort())
    f.add("default-end-readings", `${where}.readings names no reading for ${one}, which ${strictWhere} names and whose [default] decides one`);
  const end: Table = {};
  for (const [k, v] of Object.entries(value)) if (k !== "readings") end[k] = v;
  endFormFaults(f, cat, e, entry, end, where, {
    openAt: new Set([...strict].filter((x) => !withDefault.has(x))),
    refuseAt: new Set([...strict].filter((x) => withDefault.has(x))),
    openRule: `an id of ${strictWhere} whose entry decides no default`,
  });
}

// the readings whose [reading.kore.end] [ruling.kore.default_end] restates (SCHEMA.md 2.3, "The end
// under a reading", the item on an entry with its own default): default_end under exactly one
// parameter, one of the entry's own defaults, naming a reading of it (not the policy's own name)
function restatedReadings(entry: Table): string[] {
  const readings = get(get(get(entry.ruling, "kore"), "default_end"), "readings");
  if (!isTable(readings) || Object.keys(readings).length !== 1) return [];
  const own = new Map(defaultsOf(entry).filter((d) => isText(d.parameter)).map((d) => [d.parameter as string, d]));
  const [[parameter, reading]] = Object.entries(readings);
  const d = own.get(parameter);
  if (!d || !isText(reading)) return [];
  if (!has(d, "reading") && reading === d.policy) return [];
  return [reading];
}

// SCHEMA.md 2.3, "The end under a reading" and "The default-mode end under a reading"
function readingEndFaults(f: Faults, cat: Catalogue, e: Entry, entry: Table): void {
  const readings = readingsOf(entry);
  const kore = get(entry.ruling, "kore");
  const strict = openIdsOf(kore);
  const own = `kk:${entry.id}`;
  readings.forEach((r, i) => {
    if (!has(r, "kore")) return;
    const where = `reading[${i}].kore`, value = r.kore;
    if (isAlias(r)) {
      // a case alias's end (2.4, "A reading alias"): nomodel alone, beside a strict end open on the target entry
      const m = typeof r.same_as === "string" ? ALIAS_FORM.exec(r.same_as) : null;
      if (entry.kind !== "case" || !aliasNomodelEnd(r) || !m) return;
      const target = `kk:${m[1]}`;
      if (!strict.has(target)) { f.add("reading-end", `${where}.end stands beside an open ruling.kore.end that names the alias's target entry, ${target}, whose point the alias fixes`); return; }
      endFormFaults(f, cat, e, entry, (value as Table).end, `${where}.end`, {
        openAt: new Set([...strict].filter((x) => x !== target)), aliasNomodel: target, taken: new Set([r.same_as as string]),
        openRule: "an id of ruling.kore.end other than the alias's target",
      });
      return;
    }
    if (!isTable(value) || !(sameSet(Object.keys(value), ["end"]) || sameSet(Object.keys(value), ["end", "default_end"]))) {
      f.add("reading-end", `${where} is a table holding end alone, or end and default_end`);
      return;
    }
    if (!strict.has(own)) { f.add("reading-end", `${where}.end stands beside an open ruling.kore.end that names the entry only`); return; }
    const taken = new Set(readingIds(entry).filter((x) => x.name === r.name).map((x) => x.hyp));
    endFormFaults(f, cat, e, entry, value.end, `${where}.end`, {
      openAt: new Set([...strict].filter((x) => x !== own)), taken,
      openRule: "an id of ruling.kore.end other than the entry, whose point the reading fixes",
    });
    if (has(value, "default_end")) {
      const dw = `${where}.default_end`;
      if (!isTable(value.default_end)) f.add("default-end", `${dw} is not a table`);
      else {
        const ids = openIdsOf({ end: value.end });
        if (!ids.size) f.add("default-end", `${dw} stands beside an open [reading.kore.end] only: where the reading's end is exact, it is the end in default mode as well, and is not repeated`);
        else defaultEndTableFaults(f, cat, e, entry, value.default_end, dw, ids, `${where}.end`, false);
      }
    }
  });
  const byName = new Map(readings.map((r) => [r.name, r]));
  for (const name of restatedReadings(entry)) {
    const r = byName.get(name);
    if (r && !has(r, "kore")) f.add("reading-end-missing", `reading ${name}, which ruling.kore.default_end restates, has no [reading.kore.end]: the restatement would go unchecked`);
  }
}

// ---- cause 4: the registry (SCHEMA.md 2.4 and section 5, cause 4) -------------------------------

const rowText = (row: Table, key: string): string | null => (isText(row[key]) ? (row[key] as string) : null);
const asSet = (v: unknown): string => (isTexts(v) ? JSON.stringify([...v].sort()) : JSON.stringify(v ?? null));

// section 5, cause 4, last item: the registry's own rows, as the catalogue reads them
function registryRowFaults(cat: Catalogue, rows: Table[]): string[] {
  const out: string[] = [];
  const names = new Map<string, number[]>(), entries = new Map<string, number[]>();
  rows.forEach((row, i) => {
    const where = isText(row.name) ? `parameter[${i}] (${row.name})` : `parameter[${i}]`;
    if (!isDescriptive(row.name)) out.push(`${where}: name is not a descriptive name`);
    else names.set(row.name as string, [...(names.get(row.name as string) ?? []), i]);
    if (has(row, "point") && !isDescriptive(row.point)) out.push(`${where}: point is not a descriptive name`);
    if (!cat.named(row.entry)) out.push(`${where}: entry ${show(row.entry)} names no entry of the catalogue by its full id`);
    else entries.set(row.entry as string, [...(entries.get(row.entry as string) ?? []), i]);
    const dflt = rowText(row, "default"), policy = rowText(row, "policy");
    if (!OPEN_POINT_STATUSES.includes(row.status as string)) out.push(`${where}: status is not one of ${OPEN_POINT_STATUSES.join(", ")}`);
    else if (row.status === "decided" && (dflt === null) === (policy === null)) out.push(`${where}: a decided parameter has exactly one of default and policy`);
    else if (row.status === "undecided" && (dflt || policy || has(row, "picks"))) out.push(`${where}: an undecided parameter has no default, policy or picks`);
    if (policy !== null && !isTexts(row.picks)) out.push(`${where}: a policy needs picks, a list of readings`);
    if (policy === null && has(row, "picks")) out.push(`${where}: picks stands with policy only`);
  });
  for (const [name, at] of names) if (at.length > 1) out.push(`parameters ${at.join(", ")} have one name, ${name}`);
  for (const [entry, at] of entries) {
    if (at.length < 2) continue;
    const points = at.map((i) => rows[i].point);
    if (!points.every(isText)) { out.push(`parameters ${at.join(", ")} name one entry, ${entry}, and not each with a point of its own: an entry of several points has one row per point`); continue; }
    for (const p of new Set(points as string[])) {
      const same = at.filter((i) => rows[i].point === p);
      if (same.length > 1) out.push(`parameters ${same.join(", ")} name one point, ${p}, of ${entry}`);
    }
  }
  return out;
}

function registryFaults(cat: Catalogue, entry: Table, rows: Table[]): Fault[] {
  const f = new Faults("registry");
  const own = `kk:${entry.id}`;
  const mine = rows.filter((r) => r.entry === own);
  const several = Array.isArray(entry.default);
  const tables = defaultsOf(entry);
  // SCHEMA.md 2.4, "Agreement with the registry" and "Several points", "Agreement": a [default] pairs
  // with the entry's row of no point, a [[default]] table with the row of its point
  const rowsBy = new Map<string | null, Table[]>();
  for (const r of mine) { const k = isText(r.point) ? (r.point as string) : null; rowsBy.set(k, [...(rowsBy.get(k) ?? []), r]); }
  let paired = true;
  for (const [k, at] of rowsBy) if (at.length > 1) { f.add("registry-rows", `${at.length} registry parameters name this entry${k !== null ? ` at point ${k}` : " with no point"}`); paired = false; }
  if (paired) {
    const of = (k: string | null) => (k !== null ? ` of point ${k}` : "");
    const form = (k: string | null) => (k !== null ? `[[default]] table of point ${k}` : "[default]");
    const names = new Set(rows.map((r) => r.name).filter(isText));
    const keysOfTables: (string | null)[] = [];
    tables.forEach((d, i) => {
      const k = several ? (isText(d.point) ? (d.point as string) : null) : null;
      keysOfTables.push(k);
      const where = several ? `default[${i}]` : "default";
      const row = rowsBy.get(k)?.[0];
      if (!row) {
        f.add("registry-unpaired", `${form(k)} stands where no registry parameter names this entry${several ? ` with point = ${show(k)}` : " without a point"}${!names.has(d.parameter as string) ? `; its parameter ${show(d.parameter)} is not in the registry` : ""}`);
        return;
      }
      if (row.status !== "decided") { f.add("registry-undecided", `${form(k)} stands where the registry's parameter ${String(row.name)} is undecided`); return; }
      for (const [mineKey, theirs] of [["parameter", "name"], ["reading", "default"], ["policy", "policy"]]) {
        const a = has(d, mineKey) ? d[mineKey] : null;
        if (a !== rowText(row, theirs)) f.add("registry-disagrees", `${where}.${mineKey} is ${show(a ?? undefined)} where the registry's ${theirs} is ${show(rowText(row, theirs) ?? undefined)}`);
      }
      if (asSet(d.picks) !== asSet(row.picks)) f.add("registry-disagrees", `${where}.picks is ${show(d.picks)} where the registry's picks is ${show(row.picks)}`);
    });
    for (const [k, at] of [...rowsBy].sort(([a], [b]) => (a === null ? -1 : b === null ? 1 : a < b ? -1 : 1))) {
      const row = at[0];
      if (row.status !== "decided" || keysOfTables.includes(k)) continue;
      if (!tables.length) f.add("registry-no-default", `the registry decides parameter ${String(row.name)}${of(k)} of this entry, which has no default`);
      else if (several && k === null) f.add("registry-no-default", `the registry decides parameter ${String(row.name)} of this entry with no point, where the entry's default is [[default]], one table per point`);
      else if (!several) f.add("registry-no-default", `the registry decides parameter ${String(row.name)}${of(k)} of this entry, whose default is [default], of an entry of one point: an entry of several points writes [[default]], one table per point`);
      else f.add("registry-no-default", `the registry decides parameter ${String(row.name)}${of(k)} of this entry, which has no [[default]] table of that point`);
    }
    // SCHEMA.md 2.4, "A reading's points": each name of points is the point of a [[default]] table or a registry row of the entry
    const declared = new Set([...keysOfTables, ...rowsBy.keys()].filter((k): k is string => k !== null));
    readingsOf(entry).forEach((r, i) => {
      if (!isTexts(r.points)) return;
      for (const p of r.points) if (!declared.has(p)) f.add("registry-point", `reading[${i}].points names ${show(p)}, the point of no [[default]] table and of no registry row of this entry`);
    });
  }
  // SCHEMA.md 2.3 and section 5, cause 4: a parameter of a default-mode end's readings names a decided
  // row, and its reading is the row's default, a pick, or the policy's own name
  const named = new Map(rows.map((r) => [r.name, r]));
  const ends: [string, unknown][] = [["ruling.kore.default_end", get(get(entry.ruling, "kore"), "default_end")]];
  for (const r of readingsOf(entry)) { const d = get(r.kore, "default_end"); if (d !== undefined) ends.push([`reading ${String(r.name)}.kore.default_end`, d]); }
  for (const [where, value] of ends) {
    const readings = get(value, "readings");
    if (!isTable(readings)) continue;
    for (const [parameter, reading] of Object.entries(readings).sort(([a], [b]) => (a < b ? -1 : 1))) {
      const row = named.get(parameter);
      if (!row || row.status !== "decided") { f.add("registry-default-end", `${where}.readings: the registry decides no parameter ${parameter}${!row ? ", which is not in the registry" : ""}`); continue; }
      const theirs = rowText(row, "default");
      const allowed = theirs !== null ? [theirs] : isTexts(row.picks) ? row.picks : [];
      const policy = theirs === null && allowed.length ? rowText(row, "policy") : null;
      if (!allowed.includes(reading as string) && reading !== policy)
        f.add("registry-default-end", `${where}.readings: ${parameter} = ${show(reading)}, where the registry's ${theirs !== null ? `default is ${show(theirs)}` : `picks are ${show(allowed)}`}${policy !== null ? ` and its policy ${show(policy)}` : ""}`);
    }
  }
  // SCHEMA.md 2.4, "A reading alias": the target is a reading of a parameter with a registry row
  readingsOf(entry).forEach((r, i) => {
    const m = isAlias(r) && typeof r.same_as === "string" ? ALIAS_FORM.exec(r.same_as) : null;
    if (!m) return;
    const point = m[2] ?? undefined;
    if (!rows.some((row) => row.entry === `kk:${m[1]}` && (row.point ?? undefined) === point))
      f.add("registry-alias", `reading[${i}].same_as: ${String(r.same_as)} is a reading of no parameter with a registry row (none of entry kk:${m[1]}${point ? ` and point ${point}` : " and no point"})`);
  });
  // SCHEMA.md 2.4, "A reading's value": every reading of an entry the registry has a row of carries value, an alias's aside
  if (mine.length) readingsOf(entry).forEach((r, i) => {
    if (!has(r, "value") && !isAlias(r)) f.add("registry-value", `reading[${i}] has no value, which every reading of an entry the registry names carries (${READING_VALUES.join(", ")})`);
  });
  // SCHEMA.md 2.4, "A departure" and section 5, cause 4: a row's default and picks are [[reading]] names of the entry (of its point)
  const readingNames = new Set(readingsOf(entry).map((r) => r.name).filter(isText));
  const severalE = severalPoints(entry);
  for (const row of mine) {
    const point = severalE && isText(row.point) ? (row.point as string) : null;
    const ownNames = point === null ? readingNames : new Set(readingsOfPoint(entry, point));
    const given: [string, unknown][] = [...(isText(row.default) ? [["default", row.default] as [string, unknown]] : []), ...(isTexts(row.picks) ? row.picks.map((p) => ["picks", p] as [string, unknown]) : [])];
    for (const [field, name] of given) if (!ownNames.has(name as string))
      f.add("registry-reading", `the registry's parameter ${String(row.name)} gives ${field} ${show(name)}, no [[reading]] of this entry${point === null ? "" : `'s point ${point}`}`);
  }
  return f.list;
}

// ---- package checks ------------------------------------------------------------------------------

// rests_on cycles (check.py's rests_on_cycles): an edge is a top-level rests_on id of an entry
function restsOnCycles(cat: Catalogue): string[][] {
  const edges = new Map<string, string[]>();
  for (const [id, e] of cat.entries) edges.set(id, restsOf(e.entry ?? {}).filter((r) => r.startsWith("kk:") && cat.entries.has(r.slice(3))).map((r) => r.slice(3)));
  const cycles: string[][] = [], done = new Set<string>(), stack: string[] = [], onPath = new Map<string, number>();
  const visit = (id: string): void => {
    onPath.set(id, stack.length); stack.push(id);
    for (const next of edges.get(id) ?? []) {
      if (onPath.has(next)) cycles.push([...stack.slice(onPath.get(next)!), next]);
      else if (!done.has(next)) visit(next);
    }
    stack.pop(); onPath.delete(id); done.add(id);
  };
  for (const id of [...edges.keys()].sort()) if (!done.has(id)) visit(id);
  return cycles;
}

// SCHEMA.md 1, "A number is never reused": within cases/ (cNN), texts/ (tNN) and native/controls/ (cNNNN)
function idClashes(pkg: string): string[] {
  const out: string[] = [];
  for (const [space, letter] of [["cases", "c"], ["texts", "t"], ["native/controls", "c"]]) {
    const root = path.join(pkg, space);
    if (!fs.existsSync(root)) continue;
    const byNumber = new Map<number, string[]>();
    for (const name of fs.readdirSync(root)) {
      const head = name.split("-")[0];
      if (head[0] !== letter || !/^\d+$/.test(head.slice(1)) || !fs.statSync(path.join(root, name)).isDirectory()) continue;
      const n = Number(head.slice(1));
      byNumber.set(n, [...(byNumber.get(n) ?? []), name]);
    }
    for (const [n, names] of [...byNumber].sort(([a], [b]) => a - b)) if (names.length > 1) out.push(`${space}: ${letter}${n} is the number of ${names.length} directories: ${names.sort().join(", ")}`);
  }
  return out;
}

// SCHEMA.md 2.3, "Which end kink expects": an entry with a default beside an open end and no
// default_end is reported pending, not a fault
function defaultEndAbsent(entry: Table): boolean {
  const kore = get(entry.ruling, "kore");
  return isTable(kore) && !has(kore, "default_end") && defaultsOf(entry).length > 0 && openIdsOf(kore).size > 0;
}

// ---- main ----------------------------------------------------------------------------------------

export function checkEntry(cat: Catalogue, e: Entry): Fault[] {
  if (!e.entry) return [{ cause: "schema", kind: "parse", text: e.parseFault ?? "no entry.toml" }];
  const out = schemaFaults(cat, e, e.entry);
  if (cat.registry) out.push(...registryFaults(cat, e.entry, cat.registry));
  return out;
}

export { Catalogue, restsOnCycles, idClashes };

// a path as the summary names it: from the checkout's root where it is inside the checkout
function shownPath(p: string): string {
  const rel = path.relative(REPOSITORY, p);
  return rel.startsWith("..") || path.isAbsolute(rel) ? p : rel;
}

function main(args: string[]): number {
  if (args.some((a) => a.startsWith("-"))) {
    console.error("usage: bun tools/check.ts [texts/<id> | cases/<id> ...]");
    return 2;
  }
  const cat = new Catalogue(PACKAGE);
  let chosen: Entry[];
  if (args.length) {
    chosen = [];
    for (const a of args) {
      const rel = path.relative(PACKAGE, path.resolve(a));
      const e = cat.entries.get(path.basename(rel));
      if (!e || e.dir !== rel) { console.error(`check.ts: ${a} is no entry directory (texts/<id> or cases/<id>)`); return 2; }
      chosen.push(e);
    }
  } else chosen = [...cat.entries.values()];
  let faults = 0;
  const byCause = { schema: 0, registry: 0, package: 0 };
  const failing = new Set<string>();
  if (!cat.familyRequired) console.log('families: no entry carries a family, so none is required (SCHEMA.md 2.1, "The families")');
  if (cat.registryFault) { console.log(`open points: registry rows: ${cat.registryPath} ${cat.registryFault}`); faults++; byCause.package++; }
  else if (!cat.registry) console.log(`open points: skipped: no registry at ${cat.registryPath}; each [default] is checked against its entry only (set ${OPEN_POINTS_ENV} to check against another file)`);
  if (!args.length) {
    if (cat.registry) for (const line of registryRowFaults(cat, cat.registry)) { console.log(`open points: registry rows: ${line}`); faults++; byCause.package++; }
    for (const c of restsOnCycles(cat)) { console.log(`rests_on: cycle: ${c.map((x) => `kk:${x}`).join(" -> ")}`); faults++; byCause.package++; }
    for (const line of idClashes(PACKAGE)) { console.log(`ids: clash: ${line}`); faults++; byCause.package++; }
  }
  const statuses = { settled: 0, unsettled: 0 };
  for (const e of chosen) {
    for (const flt of checkEntry(cat, e)) {
      console.log(`${e.dir}: ${flt.cause} ${flt.kind}: ${flt.text}`);
      faults++; byCause[flt.cause]++; failing.add(e.id);
    }
    const s = cat.index.get(e.id);
    if (s === "settled" || s === "unsettled") statuses[s]++;
  }
  const absent = chosen.filter((e) => e.entry && defaultEndAbsent(e.entry));
  for (const e of absent) console.log(`${e.dir}: pending default_end: a [default] beside an open ruling.kore.end, and no [ruling.kore.default_end] (reported, not a fault)`);
  console.log(`${faults ? "FAIL" : "PASS"} check.ts: ${chosen.length - failing.size} of ${chosen.length} entries pass (${statuses.settled} settled, ${statuses.unsettled} unsettled); `
    + `${faults} faults (schema ${byCause.schema}, registry ${byCause.registry}, package ${byCause.package}); `
    + `open points: ${cat.registry ? `${cat.registry.length} parameters of ${shownPath(cat.registryPath)}` : "not checked"}; default_end pending at ${absent.length}`
    + (args.length ? "; package checks (registry rows, rests_on cycles, id numbers) run on a full run only" : ""));
  return faults ? 1 : 0;
}

if (import.meta.main) process.exit(main(process.argv.slice(2)));
