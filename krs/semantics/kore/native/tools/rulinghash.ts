// The ruling hash of a catalogue entry, and the two checks that rest on it (RULEHASH, k-rust-a8's
// ruling of 2026-12-11 on lane STALEGATE).
//
//   bun  native/tools/rulinghash.ts ID...                 print each entry's full and narrow hash
//   bun  native/tools/rulinghash.ts --all                 the same for every entry of texts/ and cases/
//   bun  native/tools/rulinghash.ts --stamps [--stamps FILE] (--binding BINDING [--definition DIR] | --no-labels)
//   bun  native/tools/rulinghash.ts --trailers [--base REF] [--head REF] [--exempt FILE]
//   bun  native/tools/rulinghash.ts --self-test
//   (node runs it the same way.)
//
// ID is an entry's id, `kk:<dir>` or `<dir>`, a directory of ../texts or ../cases.
//
// FULL_HASH: SCHEMA.md section 6's ruling hash, as the retired tools/check.py computed it (its
// `ruling_hash`): the SHA-256 of the UTF-8 text of the canonical JSON of
//   {"reading": <the [[reading]] blocks, or []>, "ruling": <the [ruling] table>}
// with `verified` left out of each [[ruling.external_quote]] table. Canonical JSON is Python's
// json.dumps(sort_keys=True, separators=(",", ":"), ensure_ascii=False): object keys sorted by code
// point, no whitespace, strings escaped as JSON.stringify escapes them. TOML is read by Python's
// tomllib (`python3 -I`), plumbing over structured data as native/tools/premises.ts reads it; a
// float, a date or time, or an integer beyond 2^53 inside [ruling] or [[reading]] would not survive
// that JSON as the recipe hashed it, so such an entry is refused (exit 2), never hashed approximately.
// The test vectors (--self-test): kk:t100-ctor-unit at 00dc47dfde^ and 00dc47dfde, bd82da30... and
// bde2d21f..., the hashes that commit's message records.
//
// NARROW_HASH: the same recipe over the ruling without what states no part of what it rules: the
// [ruling] table without its [[ruling.basis]] tables, and without `reason` where the entry is
// settled (`status = "settled"`), and its [ruling.kore] table without its [[ruling.kore.basis]] and
// [[ruling.kore.p3]] tables (a P3 record is evidence that a theory has no model, kept beside an end,
// not a statement of the entry). An entry that is not settled keeps its reason: its readings may
// point into it (kk:t790-hook-constant-recognition's readings read "the constructors reason (9)
// names"), so a change there is a change of what a reading states (k-rust-a8, 2026-12-11). Everything else is in it:
// the statements, the ends, the readings, `status`, `form`, `points`, `hook`, `refuses`,
// [[ruling.external_quote]] (a quoted passage the statement relies on, `verified` aside).
//
// STAMPS (--stamps): native/STAMPS.toml lists the code that encodes the exact form or order of an
// entry's ruling, each row reviewed against the entry as written at its narrow hash:
//   [[stamp]]
//   entry     = "kk:<dir>"          the entry the dependent encodes
//   narrow    = "<64 hex digits>"   the entry's narrow hash when the dependent was last reviewed
//   kind      = "rust" | "label" | "mutation"
//   dependent = a Rust source file (repository-relative), a kore.k rule label as kompile writes it
//               (`KORE-NATIVE.<label>`), or a mutation id of native/MUTATIONS.toml
//   item      = (rust only) a string that occurs in that file, naming the encoding item
//   encodes   = what the dependent encodes of the ruling, in words
//   open      = (optional) a finding of the review: the dependent does not follow the entry as
//               written at `narrow`, with its owner. It is printed, and fails nothing.
// The check fails (exit 1) where a row's entry's narrow hash is not the row's `narrow`: the ruling
// moved since the review, and every dependent stamped at the old hash is named for re-review. It also
// fails on a malformed row, an entry that does not exist, a Rust file that does not exist or lacks
// the item, a mutation id MUTATIONS.toml does not hold, and a label no sentence of kore.k carries.
// Labels are looked up through the napi binding as native/tools/defaults.ts does (sentences({label})),
// over DIR/definition.kore (a `krust kcompile` of kore.k) or, without --definition, a compile of
// kore.k by the binding; no K or KORE text is read, split or searched here. --no-labels skips the
// lookup and says so.
//
// TRAILERS (--trailers): every non-merge commit of HEAD that REF (default main) does not hold, `git
// rev-list --no-merges HEAD ^REF` (--head names another commit than HEAD), that changes an existing
// entry's narrow hash must say so in its message: a line holding `Ruling hash OLD -> NEW`, OLD and NEW hex prefixes (8 digits or more) of
// the entry's hashes before and after the commit, both full or both narrow; an id may stand between
// `hash` and OLD (`Ruling hash kk:t100-ctor-unit bd82da30 -> bde2d21f`). An entry created or deleted
// by the commit needs none, and so does a commit native/TRAILERS-EXEMPT.toml (or --exempt FILE)
// lists: one written before the rule it would break. Only commit metadata and the entries' TOML
// are read. With an empty range (HEAD within REF) nothing is checked, and the line says so.
//
// Exit 0 when the checks hold, 1 on a violation (each named on stdout), 2 on a usage error, a file
// or ref it cannot read, or an entry it refuses to hash.

import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const toolsDir = path.dirname(fileURLToPath(import.meta.url));
const nativeDir = path.resolve(toolsDir, "..");
const koreDir = path.resolve(nativeDir, "..");
const repoRoot = path.resolve(koreDir, "../../..");
const ENTRY_DIRS = ["texts", "cases"];
const MAIN_MODULE = "KORE-NATIVE";
const SYNTAX_FILE = "kore-syntax.k";

class Refusal extends Error {}

function usage(message: string): never {
  process.stderr.write(`rulinghash.ts: ${message}\n`);
  process.stderr.write(
    "usage: rulinghash.ts ID... | --all | --stamps [--stamps FILE] (--binding BINDING [--definition DIR] | --no-labels) | --trailers [--base REF] [--head REF] [--exempt FILE] | --self-test\n",
  );
  process.exit(2);
}

// ---- TOML, through tomllib -------------------------------------------------------------------

// Each source is a file path or a TOML text; the result is, per source, its tables as JSON, or the
// reason tomllib (or the JSON-safety test) refused it.
type Source = { path: string } | { text: string };
type Parsed = { ok: unknown } | { error: string };

const TOML_SCRIPT = `
import datetime, json, sys, tomllib
def safe(v, where):
    if isinstance(v, bool) or v is None or isinstance(v, str): return
    if isinstance(v, int):
        if abs(v) > 2 ** 53: raise ValueError(f"{where}: an integer beyond 2^53")
        return
    if isinstance(v, float): raise ValueError(f"{where}: a float")
    if isinstance(v, (datetime.date, datetime.time, datetime.datetime)): raise ValueError(f"{where}: a date or time")
    if isinstance(v, dict):
        for k, x in v.items(): safe(x, f"{where}.{k}")
        return
    if isinstance(v, list):
        for i, x in enumerate(v): safe(x, f"{where}[{i}]")
        return
    raise ValueError(f"{where}: a value of type {type(v).__name__}")
out = []
for s in json.load(sys.stdin):
    try:
        if "path" in s:
            with open(s["path"], "rb") as f:
                d = tomllib.load(f)
        else:
            d = tomllib.loads(s["text"])
        safe(d, "")
        out.append({"ok": d})
    except Exception as e:
        out.append({"error": f"{type(e).__name__}: {e}"})
json.dump(out, sys.stdout)
`;

function readTomls(sources: Source[]): Parsed[] {
  if (sources.length === 0) return [];
  let out: string;
  try {
    out = execFileSync("python3", ["-I", "-c", TOML_SCRIPT], {
      input: JSON.stringify(sources),
      encoding: "utf8",
      maxBuffer: 1 << 30,
    });
  } catch (e) {
    throw new Refusal(`python3 -I could not read the TOML: ${e}`);
  }
  return JSON.parse(out) as Parsed[];
}

function readToml(source: Source, where: string): Record<string, unknown> {
  const [parsed] = readTomls([source]);
  if ("error" in parsed) throw new Refusal(`${where}: ${parsed.error}`);
  if (!isTable(parsed.ok)) throw new Refusal(`${where}: not a table`);
  return parsed.ok;
}

const isTable = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v);

// ---- The hashes --------------------------------------------------------------------------------

function compareCodePoints(a: string, b: string): number {
  const x = Array.from(a);
  const y = Array.from(b);
  for (let i = 0; i < Math.min(x.length, y.length); i++) {
    const d = x[i].codePointAt(0)! - y[i].codePointAt(0)!;
    if (d !== 0) return d;
  }
  return x.length - y.length;
}

// Python's json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False) of a value
// tomllib gives (no floats, dates or integers beyond 2^53: readTomls refuses them).
export function canonicalJson(v: unknown): string {
  if (typeof v === "string" || typeof v === "boolean") return JSON.stringify(v);
  if (typeof v === "number") {
    if (!Number.isSafeInteger(v)) throw new Refusal(`canonical JSON: ${v} is no safe integer`);
    return String(v);
  }
  if (Array.isArray(v)) return `[${v.map(canonicalJson).join(",")}]`;
  if (isTable(v)) {
    const keys = Object.keys(v).sort(compareCodePoints);
    return `{${keys.map((k) => `${JSON.stringify(k)}:${canonicalJson(v[k])}`).join(",")}}`;
  }
  throw new Refusal(`canonical JSON: a value of type ${v === null ? "null" : typeof v}`);
}

const sha256 = (text: string): string => createHash("sha256").update(text, "utf8").digest("hex");

// FULL_HASH's value: the [ruling] table, each external quote without `verified`, and the readings.
function fullValue(entry: Record<string, unknown>): Record<string, unknown> {
  let ruling = Object.hasOwn(entry, "ruling") ? entry.ruling : {};
  if (isTable(ruling) && Array.isArray(ruling.external_quote)) {
    ruling = {
      ...ruling,
      external_quote: ruling.external_quote.map((q) => {
        if (!isTable(q)) return q;
        const { verified: _verified, ...rest } = q;
        return rest;
      }),
    };
  }
  return { ruling, reading: Object.hasOwn(entry, "reading") ? entry.reading : [] };
}

// NARROW_HASH's value: FULL_HASH's without the reason, the basis and the P3 records.
function narrowValue(entry: Record<string, unknown>): Record<string, unknown> {
  const full = fullValue(entry);
  let ruling = full.ruling;
  if (isTable(ruling)) {
    const { reason, basis: _basis, ...rest } = ruling;
    const kept: Record<string, unknown> = ruling.status === "settled" || reason === undefined ? rest : { ...rest, reason };
    if (isTable(kept.kore)) {
      const { basis: _kbasis, p3: _p3, ...kore } = kept.kore;
      kept.kore = kore;
    }
    ruling = kept;
  }
  return { ...full, ruling };
}

export type Hashes = { full: string; narrow: string };

export function hashes(entry: Record<string, unknown>): Hashes {
  return { full: sha256(canonicalJson(fullValue(entry))), narrow: sha256(canonicalJson(narrowValue(entry))) };
}

// ---- Entries -----------------------------------------------------------------------------------

const bareId = (id: string): string => (id.startsWith("kk:") ? id.slice(3) : id);

// The entry.toml of an id, repository-relative, or undefined.
function entryPath(id: string): string | undefined {
  const dir = bareId(id);
  if (dir === "" || dir.includes("/") || dir.startsWith(".")) return undefined;
  for (const d of ENTRY_DIRS) {
    const rel = path.join("krs/semantics/kore", d, dir, "entry.toml");
    if (fs.existsSync(path.join(repoRoot, rel))) return rel;
  }
  return undefined;
}

function allEntryIds(): string[] {
  const ids: string[] = [];
  for (const d of ENTRY_DIRS) {
    const dir = path.join(koreDir, d);
    for (const name of fs.readdirSync(dir).sort()) {
      if (fs.existsSync(path.join(dir, name, "entry.toml"))) ids.push(name);
    }
  }
  return ids;
}

function currentHashes(ids: string[]): Map<string, Hashes> {
  const paths = ids.map((id) => {
    const rel = entryPath(id);
    if (rel === undefined) throw new Refusal(`kk:${bareId(id)}: no entry of that id in texts/ or cases/`);
    return rel;
  });
  const parsed = readTomls(paths.map((p) => ({ path: path.join(repoRoot, p) })));
  const out = new Map<string, Hashes>();
  parsed.forEach((p, i) => {
    if ("error" in p) throw new Refusal(`${paths[i]}: ${p.error}`);
    if (!isTable(p.ok)) throw new Refusal(`${paths[i]}: not a table`);
    out.set(bareId(ids[i]), hashes(p.ok));
  });
  return out;
}

// ---- git ---------------------------------------------------------------------------------------

function git(args: string[]): string {
  return execFileSync("git", args, { cwd: repoRoot, encoding: "utf8", maxBuffer: 1 << 30 });
}

function gitOrUndefined(args: string[]): string | undefined {
  try {
    return execFileSync("git", args, { cwd: repoRoot, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"], maxBuffer: 1 << 30 });
  } catch {
    return undefined;
  }
}

// ---- --stamps ----------------------------------------------------------------------------------

interface Binding {
  compileDefinition(options: { definition: string; moduleName: string; sourceName?: string; sources?: { name: string; text: string }[] }): {
    definitionKore: string;
  };
  KoreDefinition: { parse(source: string): { sentences(filter?: { label?: string }): unknown[] } };
}

type Labels = { has(label: string): boolean } | undefined;

function labelLookup(bindingPath: string, definitionDir: string | undefined): Labels {
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
  let kore: string;
  if (definitionDir !== undefined) {
    kore = fs.readFileSync(path.join(definitionDir, "definition.kore"), "utf8");
  } else {
    const koreK = path.join(nativeDir, "kore.k");
    kore = binding.compileDefinition({
      definition: fs.readFileSync(koreK, "utf8"),
      moduleName: MAIN_MODULE,
      sourceName: "kore.k",
      sources: [{ name: SYNTAX_FILE, text: fs.readFileSync(path.join(nativeDir, SYNTAX_FILE), "utf8") }],
    }).definitionKore;
  }
  const definition = binding.KoreDefinition.parse(kore);
  return { has: (label: string) => definition.sentences({ label }).length > 0 };
}

const STAMP_KEYS = new Set(["entry", "narrow", "kind", "dependent", "item", "encodes", "open"]);
const KINDS = new Set(["rust", "label", "mutation"]);

type Stamp = { entry: string; narrow: string; kind: string; dependent: string; item?: string; encodes: string; open?: string };

function describe(s: Stamp): string {
  return s.kind === "rust" ? `rust ${s.dependent} [${s.item}]` : `${s.kind} ${s.dependent}`;
}

type StampReport = { violations: string[]; rows: number; entries: number; stale: Map<string, Stamp[]>; staleLines: string[]; openLines: string[] };

function stamps(stampsFile: string, labels: Labels): number {
  const r = checkStamps(stampsFile, labels);
  for (const s of r.violations) process.stdout.write(`violation: ${s}\n`);
  for (const s of r.staleLines) process.stdout.write(`${s}\n`);
  for (const s of r.openLines) process.stdout.write(`${s}\n`);
  process.stdout.write(
    `${r.rows} stamps of ${r.entries} entries, ${r.stale.size} entries moved since their stamps, ${r.openLines.length} open findings, ${r.violations.length} violations${labels === undefined ? " (labels not checked: --no-labels)" : ""}\n`,
  );
  return r.violations.length === 0 && r.stale.size === 0 ? 0 : 1;
}

function checkStamps(stampsFile: string, labels: Labels): StampReport {
  const doc = readToml({ path: stampsFile }, stampsFile);
  const violations: string[] = [];
  const v = (s: string) => violations.push(s);
  for (const key of Object.keys(doc)) if (key !== "stamp") v(`unknown key ${key}: the file holds [[stamp]] rows only`);
  const rows = doc.stamp;
  if (!Array.isArray(rows) || rows.length === 0) {
    v("stamp: not a non-empty array of tables");
    return { violations, rows: 0, entries: 0, stale: new Map(), staleLines: [], openLines: [] };
  }
  const mutationIds = new Set<string>();
  const mutations = readToml({ path: path.join(nativeDir, "MUTATIONS.toml") }, "MUTATIONS.toml").mutation;
  if (Array.isArray(mutations)) for (const m of mutations) if (isTable(m) && typeof m.id === "string") mutationIds.add(m.id);

  const good: Stamp[] = [];
  const seen = new Set<string>();
  rows.forEach((row, i) => {
    const where = `[[stamp]] ${i + 1}`;
    if (!isTable(row)) return v(`${where}: not a table`);
    for (const key of Object.keys(row)) if (!STAMP_KEYS.has(key)) v(`${where}: unknown key ${key}`);
    const str = (k: string) => (typeof row[k] === "string" && (row[k] as string).trim() !== "" ? (row[k] as string) : undefined);
    const s = { entry: str("entry"), narrow: str("narrow"), kind: str("kind"), dependent: str("dependent"), item: str("item"), encodes: str("encodes"), open: str("open") };
    let ok = true;
    const bad = (m: string) => {
      v(`${where}: ${m}`);
      ok = false;
    };
    if (s.entry === undefined || !s.entry.startsWith("kk:")) bad("entry is no kk:<dir> id");
    else if (entryPath(s.entry) === undefined) bad(`entry ${s.entry} is no entry of texts/ or cases/`);
    if (s.narrow === undefined || !/^[0-9a-f]{64}$/.test(s.narrow)) bad("narrow is no 64-digit lowercase hex hash");
    if (s.kind === undefined || !KINDS.has(s.kind)) bad("kind is none of rust, label, mutation");
    if (s.dependent === undefined) bad("dependent is no non-empty string");
    if (s.encodes === undefined) bad("encodes is no non-empty string");
    if (row.open !== undefined && s.open === undefined) bad("open is no non-empty string");
    if (s.kind === "rust") {
      if (s.item === undefined) bad("a rust row needs item, a string of the file");
      else if (s.dependent !== undefined) {
        const file = path.join(repoRoot, s.dependent);
        if (path.isAbsolute(s.dependent) || !fs.existsSync(file)) bad(`${s.dependent}: no such file`);
        else if (!fs.readFileSync(file, "utf8").includes(s.item)) bad(`${s.dependent}: does not contain ${JSON.stringify(s.item)}`);
      }
    } else if (row.item !== undefined) bad("item belongs to a rust row only");
    if (s.kind === "mutation" && s.dependent !== undefined && !mutationIds.has(s.dependent)) bad(`no mutation of MUTATIONS.toml has the id ${s.dependent}`);
    if (s.kind === "label" && s.dependent !== undefined) {
      if (!s.dependent.startsWith(`${MAIN_MODULE}.`)) bad(`label ${s.dependent} is not written ${MAIN_MODULE}.<label>`);
      else if (labels !== undefined && !labels.has(s.dependent)) bad(`no sentence of kore.k carries the label ${s.dependent}`);
    }
    const key = JSON.stringify([s.entry, s.kind, s.dependent, s.item ?? null]);
    if (seen.has(key)) bad(`stamps ${s.entry} at ${s.kind} ${s.dependent}${s.item ? ` (${s.item})` : ""} twice`);
    seen.add(key);
    if (ok) good.push(s as Stamp);
  });

  const now = currentHashes([...new Set(good.map((s) => s.entry))]);
  const stale = new Map<string, Stamp[]>();
  for (const s of good) {
    if (now.get(bareId(s.entry))!.narrow !== s.narrow) {
      const k = `${s.entry} ${s.narrow}`;
      if (!stale.has(k)) stale.set(k, []);
      stale.get(k)!.push(s);
    }
  }
  const staleLines: string[] = [];
  for (const [k, list] of stale) {
    const [entry, old] = k.split(" ");
    const rel = entryPath(entry)!;
    const last = gitOrUndefined(["log", "-1", "--format=%h %as %s", "--", rel])?.trim();
    staleLines.push(`stale: ${entry} narrow ${old.slice(0, 8)} -> ${now.get(bareId(entry))!.narrow.slice(0, 8)}${last ? ` (entry last changed by ${last})` : ""}; re-review against the entry as written, then restamp:`);
    for (const s of list) staleLines.push(`  ${describe(s)}: ${s.encodes}`);
  }
  const openLines = good.filter((s) => s.open !== undefined).map((s) => `open: ${s.entry} at ${describe(s)}: ${s.open}`);
  return { violations, rows: good.length, entries: now.size, stale, staleLines, openLines };
}

// ---- --trailers --------------------------------------------------------------------------------

export function trailerPairs(message: string): { old: string; new: string }[] {
  const out: { old: string; new: string }[] = [];
  const re = /Ruling hash:?\s+(?:kk:[A-Za-z0-9._-]+\s+)?([0-9a-f]{8,64})\s*->\s*([0-9a-f]{8,64})(?![0-9a-f])/g;
  for (const m of message.matchAll(re)) out.push({ old: m[1], new: m[2] });
  return out;
}

export function trailerNames(message: string, before: Hashes, after: Hashes): boolean {
  return trailerPairs(message).some(
    (p) => (before.full.startsWith(p.old) && after.full.startsWith(p.new)) || (before.narrow.startsWith(p.old) && after.narrow.startsWith(p.new)),
  );
}

const ENTRY_FILE = /^krs\/semantics\/kore\/(texts|cases)\/[^/]+\/entry\.toml$/;

// The commits of TRAILERS-EXEMPT.toml (its header states the schema), by full id.
function exemptCommits(file: string): Map<string, string> {
  const doc = readToml({ path: file }, file);
  const out = new Map<string, string>();
  for (const key of Object.keys(doc)) if (key !== "exempt") throw new Refusal(`${file}: unknown key ${key}: the file holds [[exempt]] rows only`);
  const rows = doc.exempt ?? [];
  if (!Array.isArray(rows)) throw new Refusal(`${file}: exempt is no array of tables`);
  rows.forEach((row, i) => {
    const where = `${file} [[exempt]] ${i + 1}`;
    if (!isTable(row) || typeof row.commit !== "string" || typeof row.reason !== "string" || row.reason.trim() === "" || Object.keys(row).some((k) => k !== "commit" && k !== "reason")) {
      throw new Refusal(`${where}: not a table of a commit and a non-empty reason`);
    }
    if (!/^[0-9a-f]{40}$/.test(row.commit)) throw new Refusal(`${where}: commit is no full 40-digit id`);
    if (gitOrUndefined(["cat-file", "-e", `${row.commit}^{commit}`]) === undefined) throw new Refusal(`${where}: no commit ${row.commit} in this repository`);
    if (out.has(row.commit)) throw new Refusal(`${where}: ${row.commit} exempted twice`);
    out.set(row.commit, row.reason);
  });
  return out;
}

function trailers(base: string, head: string, exemptFile: string): number {
  for (const ref of [base, head]) {
    if (gitOrUndefined(["rev-parse", "--verify", "--quiet", `${ref}^{commit}`]) === undefined) usage(`--trailers: no commit ${ref} (pass --base REF or --head REF)`);
  }
  const exempt = exemptCommits(exemptFile);
  const all = git(["rev-list", "--no-merges", "--reverse", head, `^${base}`]).split("\n").filter((c) => c !== "");
  const commits = all.filter((c) => !exempt.has(c));
  const exempted = all.length - commits.length;
  const violations: string[] = [];
  let moved = 0;
  for (const c of commits) {
    const parents = git(["rev-list", "--parents", "-n", "1", c]).trim().split(" ").slice(1);
    if (parents.length !== 1) continue;
    const changed = git(["diff-tree", "--no-commit-id", "-r", "--no-renames", "--name-status", parents[0], c, "--", "krs/semantics/kore/texts", "krs/semantics/kore/cases"])
      .split("\n")
      .map((l) => l.split("\t"))
      .filter(([status, file]) => status === "M" && file !== undefined && ENTRY_FILE.test(file))
      .map(([, file]) => file);
    if (changed.length === 0) continue;
    const message = git(["log", "-1", "--format=%B", c]);
    const sources: Source[] = [];
    for (const file of changed) {
      sources.push({ text: git(["cat-file", "blob", `${parents[0]}:${file}`]) }, { text: git(["cat-file", "blob", `${c}:${file}`]) });
    }
    const parsed = readTomls(sources);
    changed.forEach((file, i) => {
      const [b, a] = [parsed[2 * i], parsed[2 * i + 1]];
      if ("error" in b || "error" in a || !isTable(b.ok) || !isTable(a.ok)) {
        throw new Refusal(`${c.slice(0, 10)} ${file}: ${"error" in b ? b.error : "error" in a ? a.error : "not a table"}`);
      }
      const before = hashes(b.ok);
      const after = hashes(a.ok);
      if (before.narrow === after.narrow) return;
      moved++;
      if (!trailerNames(message, before, after)) {
        const id = `kk:${file.split("/")[4]}`;
        violations.push(
          `${c.slice(0, 10)} changes ${id}'s narrow hash and its message names no matching pair; add the line: Ruling hash ${id} ${before.full.slice(0, 8)} -> ${after.full.slice(0, 8)}`,
        );
      }
    });
  }
  for (const s of violations) process.stdout.write(`violation: ${s}\n`);
  process.stdout.write(
    all.length === 0
      ? `no commit of ${head} outside ${base}: nothing to check\n`
      : `${commits.length} commits of ${head} outside ${base} (${exempted} exempt), ${moved} narrow-hash changes, ${violations.length} violations\n`,
  );
  return violations.length === 0 ? 0 : 1;
}

// ---- --self-test -------------------------------------------------------------------------------

function selfTest(): number {
  let failed = 0;
  const check = (name: string, got: unknown, want: unknown) => {
    const ok = JSON.stringify(got) === JSON.stringify(want);
    if (!ok) failed++;
    process.stdout.write(`${ok ? "ok" : "FAIL"}: ${name}${ok ? "" : `: got ${JSON.stringify(got)}, want ${JSON.stringify(want)}`}\n`);
  };
  const refuses = (name: string, f: () => unknown) => {
    let refused = false;
    try {
      f();
    } catch (e) {
      refused = e instanceof Refusal;
    }
    check(name, refused, true);
  };

  // FULL_HASH's test vectors: kk:t100-ctor-unit's entry.toml at 00dc47dfde^ and 00dc47dfde, whose
  // message records "Ruling hash bd82da30 -> bde2d21f". The narrow hashes were computed beside them
  // by an independent implementation of the recipe (Python's json.dumps over tomllib).
  const fixtures = path.join(toolsDir, "rulinghash-fixtures");
  const vectors: [string, Hashes][] = [
    ["t100-ctor-unit.00dc47dfde-parent.toml", {
      full: "bd82da30f59b010ab0c18a273d8ea850114466ee11874ae855ad34f75f4674f2",
      narrow: "4ca3ec82362962521125e7bc18672dc6bf34a3904e7a67d21c6ce40d2f1a1f8b",
    }],
    ["t100-ctor-unit.00dc47dfde.toml", {
      full: "bde2d21fa7e07b3418be8366bb5120a4e2767060815b1b3e111ce12a0c952b35",
      narrow: "0a84e4d699e30a965c70eb2367367ab19d9567aa5587402d8502bf102d3bd327",
    }],
  ];
  for (const [file, want] of vectors) check(`FULL_HASH and NARROW_HASH of ${file}`, hashes(readToml({ path: path.join(fixtures, file) }, file)), want);

  // Canonical JSON: Python's json.dumps(sort_keys=True, separators=(",", ":"), ensure_ascii=False).
  check(
    "canonical JSON sorts keys by code point and escapes as json.dumps",
    canonicalJson({ b: [1, true, "é\n\"\\\u0001\u007f "], a: { z: "", "é": 0, Z: false }, "\u{1F600}": "x", "�": "y" }),
    '{"a":{"Z":false,"z":"","é":0},"b":[1,true,"é\\n\\"\\\\\\u0001\u007f "],"�":"y","\u{1F600}":"x"}',
  );
  check("FULL_HASH of an entry with no [ruling] and no [[reading]]", hashes({ id: "x" }).full, sha256('{"reading":[],"ruling":{}}'));
  refuses("canonical JSON refuses a non-integer number", () => canonicalJson({ a: 1.5 }));

  // What each hash reads.
  const base = {
    ruling: {
      status: "settled",
      statement: "S",
      reason: "R",
      basis: [{ source: "manual", locator: "l", quote: "q" }],
      external_quote: [{ pin: "p", locator: "l", text: "t", verified: true }],
      kore: { statement: "K", basis: [{ source: "kompiled", locator: "l", quote: "q" }], p3: [{ under: "strict", nomodel: ["kk:x"], evidence: "argued" }] },
    },
    reading: [{ name: "a", statement: "A" }],
  };
  const h0 = hashes(base);
  const moved = (f: (e: typeof base) => void) => {
    const e = structuredClone(base);
    f(e);
    const h = hashes(e);
    return { full: h.full !== h0.full, narrow: h.narrow !== h0.narrow };
  };
  check("a quote's verified moves neither hash", moved((e) => (e.ruling.external_quote[0].verified = false)), { full: false, narrow: false });
  check("a settled entry's reason moves the full hash alone", moved((e) => (e.ruling.reason = "R2")), { full: true, narrow: false });
  const unsettled = structuredClone(base);
  unsettled.ruling.status = "unsettled";
  const hu = hashes(unsettled);
  const movedUnsettled = (f: (e: typeof base) => void) => {
    const e = structuredClone(unsettled);
    f(e);
    const h = hashes(e);
    return { full: h.full !== hu.full, narrow: h.narrow !== hu.narrow };
  };
  check("an unsettled entry's reason moves both", movedUnsettled((e) => (e.ruling.reason = "R2")), { full: true, narrow: true });
  check("an unsettled entry's [[ruling.basis]] moves the full hash alone", movedUnsettled((e) => e.ruling.basis.push({ source: "s", locator: "l", quote: "q" })), { full: true, narrow: false });
  check("[[ruling.basis]] moves the full hash alone", moved((e) => e.ruling.basis.push({ source: "s", locator: "l", quote: "q" })), { full: true, narrow: false });
  check("[[ruling.kore.basis]] moves the full hash alone", moved((e) => (e.ruling.kore.basis = [])), { full: true, narrow: false });
  check("[[ruling.kore.p3]] moves the full hash alone", moved((e) => (e.ruling.kore.p3[0].evidence = "proved")), { full: true, narrow: false });
  check("[ruling].statement moves both", moved((e) => (e.ruling.statement = "S2")), { full: true, narrow: true });
  check("[ruling.kore].statement moves both", moved((e) => (e.ruling.kore.statement = "K2")), { full: true, narrow: true });
  check("an external quote's text moves both", moved((e) => (e.ruling.external_quote[0].text = "t2")), { full: true, narrow: true });
  check("a reading moves both", moved((e) => (e.reading[0].statement = "A2")), { full: true, narrow: true });

  // The trailer.
  const before = { full: "bd82da30f59b", narrow: "1111222233334444" };
  const after = { full: "bde2d21fa7e0", narrow: "5555666677778888" };
  check("a trailer in a sentence names the full pair", trailerNames("t100 (4): ... Ruling hash bd82da30 -> bde2d21f.\n", before, after), true);
  check("a trailer with an id and a colon", trailerNames("x\n\nRuling hash: kk:t100-ctor-unit bd82da30 -> bde2d21f\n", before, after), true);
  check("a trailer of the narrow pair", trailerNames("Ruling hash 11112222 -> 55556666", before, after), true);
  check("a full old beside a narrow new names nothing", trailerNames("Ruling hash bd82da30 -> 55556666", before, after), false);
  check("a prefix of seven digits names nothing", trailerNames("Ruling hash bd82da3 -> bde2d21", before, after), false);
  check("another entry's pair names nothing", trailerNames("Ruling hash 73d462b0 -> bce69866", before, after), false);
  check("no trailer", trailerNames("t100: wording", before, after), false);

  // The stamps check, on a file of its own: one current row, two stale rows of one entry, and one
  // row of each kind that names what does not exist.
  const id = "kk:t100-ctor-unit";
  const current = currentHashes([id]).get(bareId(id))!.narrow;
  const old = "0".repeat(64);
  const dir = fs.mkdtempSync(path.join((process.env.TMPDIR ?? "/tmp"), "rulinghash-"));
  const file = path.join(dir, "STAMPS.toml");
  const row = (narrow: string, kind: string, dependent: string, item?: string) =>
    `[[stamp]]\nentry = "${id}"\nnarrow = "${narrow}"\nkind = "${kind}"\ndependent = ${JSON.stringify(dependent)}\n${item === undefined ? "" : `item = ${JSON.stringify(item)}\n`}encodes = "e"\n`;
  fs.writeFileSync(
    file,
    [
      row(current, "rust", "krs/semantics/kore/native/tools/rulinghash.ts", "function checkStamps("),
      row(old, "mutation", "kerr-unit-law-unread"),
      row(old, "label", "KORE-NATIVE.known"),
      row(current, "rust", "krs/semantics/kore/native/tools/rulinghash.ts", "no such item \u0000"),
      row(current, "mutation", "no-such-mutation"),
      row(current, "label", "KORE-NATIVE.unknown"),
      row(current, "label", "KORE-NATIVE.known"),
      row(current, "label", "KORE-NATIVE.known"),
    ].join("\n"),
  );
  try {
    const r = checkStamps(file, { has: (label) => label === "KORE-NATIVE.known" });
    check("--stamps: the stale rows, grouped by entry and old hash", [...r.stale].map(([k, list]) => [k, list.map((s) => s.dependent)]), [
      [`${id} ${old}`, ["kerr-unit-law-unread", "KORE-NATIVE.known"]],
    ]);
    check("--stamps: a missing item, mutation and label, and a dependent stamped twice for one entry", r.violations.map((s) => s.split(":")[0]), [
      "[[stamp]] 4",
      "[[stamp]] 5",
      "[[stamp]] 6",
      "[[stamp]] 7",
      "[[stamp]] 8",
    ]);
    // The trailer exemptions: a row of a commit this repository holds reads, one it does not is refused.
    const head = git(["rev-parse", "HEAD"]).trim();
    const exemptFile = path.join(dir, "TRAILERS-EXEMPT.toml");
    fs.writeFileSync(exemptFile, `[[exempt]]\ncommit = "${head}"\nreason = "r"\n`);
    check("--trailers: an exemption of a commit held", [...exemptCommits(exemptFile).keys()], [head]);
    fs.writeFileSync(exemptFile, `[[exempt]]\ncommit = "${"0".repeat(40)}"\nreason = "r"\n`);
    refuses("--trailers: an exemption of a commit not held", () => exemptCommits(exemptFile));
    fs.writeFileSync(exemptFile, `[[exempt]]\ncommit = "${head.slice(0, 10)}"\nreason = "r"\n`);
    refuses("--trailers: an exemption by an abbreviated id", () => exemptCommits(exemptFile));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }

  process.stdout.write(`${failed === 0 ? "self-test: pass" : `self-test: ${failed} failed`}\n`);
  return failed === 0 ? 0 : 1;
}

// ---- main --------------------------------------------------------------------------------------

function main(): number {
  const args = process.argv.slice(2);
  let mode: "ids" | "all" | "stamps" | "trailers" | "self-test" = "ids";
  const ids: string[] = [];
  let stampsFile = path.join(nativeDir, "STAMPS.toml");
  let bindingPath: string | undefined;
  let definitionDir: string | undefined;
  let noLabels = false;
  let base = "main";
  let head = "HEAD";
  let exemptFile = path.join(nativeDir, "TRAILERS-EXEMPT.toml");
  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (a === "--all") mode = "all";
    else if (a === "--stamps") {
      mode = "stamps";
      if (i + 1 < args.length && !args[i + 1].startsWith("--")) stampsFile = args[++i];
    } else if (a === "--trailers") mode = "trailers";
    else if (a === "--self-test") mode = "self-test";
    else if (a === "--binding" && i + 1 < args.length) bindingPath = args[++i];
    else if (a === "--definition" && i + 1 < args.length) definitionDir = args[++i];
    else if (a === "--no-labels") noLabels = true;
    else if (a === "--base" && i + 1 < args.length) base = args[++i];
    else if (a === "--head" && i + 1 < args.length) head = args[++i];
    else if (a === "--exempt" && i + 1 < args.length) exemptFile = args[++i];
    else if (!a.startsWith("--")) ids.push(a);
    else usage(`unknown argument ${a}`);
  }
  try {
    if (mode === "self-test") return selfTest();
    if (mode === "trailers") return trailers(base, head, exemptFile);
    if (mode === "stamps") {
      if (bindingPath === undefined && !noLabels) usage("--stamps needs --binding BINDING (and optionally --definition DIR), or --no-labels");
      return stamps(stampsFile, noLabels ? undefined : labelLookup(bindingPath!, definitionDir));
    }
    const list = mode === "all" ? allEntryIds() : ids;
    if (list.length === 0) usage("no entry named");
    const h = currentHashes(list);
    for (const id of list) process.stdout.write(`kk:${bareId(id)} ${h.get(bareId(id))!.full} ${h.get(bareId(id))!.narrow}\n`);
    return 0;
  } catch (e) {
    if (e instanceof Refusal) {
      process.stderr.write(`rulinghash.ts: ${e.message}\n`);
      return 2;
    }
    throw e;
  }
}

if (process.argv[1] !== undefined && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) process.exitCode = main();
