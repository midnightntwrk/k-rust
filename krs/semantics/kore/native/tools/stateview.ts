// The state view's data (tracker 3.11 Q17): one record per program of the native kore.k's corpus, for the
// matrix page to read. It reports recorded data and measured runs; it decides nothing. It sets no threshold
// and makes no classification beyond what each field's source states, and every count it gives carries the
// predicate that computes it (GLOBAL-PRACTICE-7; DECISIONS.md, the scripts line).
//
//   bun native/tools/stateview.ts --binding BINDING [--run RUN.json]... -o OUT.json
//
// BINDING is the napi binding's entry (crates/k-rust-napi/dist/index.js). Each RUN.json is a
// `kink-flow run ... --baselines-only` (or `run`) document of native/FLOW.toml or native/LEGACY-FLOW.toml;
// a program no run document names has no `observed`. OUT.json is written; nothing in the tree is.
//
// Sources, per field:
//   - `source`: the program's directory. cases/ holds Haskell-backend kompile output of K 7.1.337
//     (DECISIONS.md, 2026-12-09, "The legacy cases are not retired"): `real-output`. texts/, malformed/ and
//     native/controls/ are written by hand: `hand-written`.
//   - `boundary`: native/BOUNDARY.toml (native/tools/expect.ts's rule BOUNDARY), the verdict and the
//     clauses its reasons map to.
//   - `strict`: a control's end.toml strict [[end]] block's key, the strict run's recorded end, which no
//     run computes (decision-3-1-2026-12-09.html, "The question"). Absent for other programs.
//   - `documents`: each kink case document of the program. `run` is "default" for `kore-k.toml` and
//     `kore-k-llvm.toml` (READINGS readings{}(): kore.k applies the decided defaults) and "readings" for
//     `kore-k.<R>.toml`, with the hypotheses' row names from the file name. `expected` is the head of the
//     document's first `ends` element, the recorded end, read by the binding's parseKast; `widened` is
//     whether BOUNDARY widened it: the program is outside or unjudged and the document accepts a ticket (an `ends`
//     element of head unsupported whose argument is a KAST variable, with or without a `requires`; open(S)
//     is accepted only while some open point is undecided, expect.ts's ACCEPTED_ANSWERS, so it is not read
//     here; a nomodel document's other elements are NOMODEL_BY_KIND's subsets); `p3Beside` is whether it
//     accepts done(_), which only P3_BESIDE adds (native/tools/expect.ts: a nomodel end beside its P3
//     record, which also accepts tickets of TICKETS.toml, undetermined at t423 (7), and, as ACCEPTED_ANSWERS
//     narrows them, open and unwritable answers, inside the boundary or not).
//   - `p3Answer`: per observed p3Beside document whose kink verdict is `holds`, from the observed kinds:
//     "agrees" where every end is nomodel (the record's claim, by NOMODEL_BY_KIND), "beside" where some end
//     is finals, ticket, open-point, undetermined or unwritable, with `information` "P3 recorded beside, P2 answered <kinds>": the answer stands
//     beside the record (OBLIGATIONS.md T3, "Consequence"), neither a hold against a value nor a failure;
//     "other" where kink accepts another fact kind there (none is expected);
//     "unclassified" where the run has no facts (answerFinished does not tell done from nomodel).
//   - `observed`: from the run documents, per document: kink's expectation verdict and, per end of the
//     baseline, the `answerKind` fact (native/FLOW.toml's [[end]] facts) or, where the run has no facts,
//     the declared end function (`answerFinished`, `answerRefused`, `answerUnsupported`).
//   - `waiver`: a document's FLOW.toml expectation waiver: its ticket and the head of the answer it reaches.
//   - `soundByWaiver`: true for a program outside the boundary some of whose documents' waivers reach a
//     value (done or nomodel): "outside, sound by argued waiver" (DECISIONS.md, 2026-12-09, Q25 (c)), the
//     waiver being the recorded T3 argument; neither debt nor coverage.
//   - `p3`: a control's [[p3]] records, or an entry's or a case's [[ruling.kore.p3]] (ENTRY_P3) (native/tools/expect.ts's rule P3_RECORD): under, evidence, and the
//     number of ids.

import * as fs from "node:fs";
import * as path from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

// The answer heads that are values (OBLIGATIONS.md T3): done and nomodel.
const VALUE_HEADS = ["done", "nomodel"];
// The answerKind facts (native/FLOW.toml's [[end]] facts).
const FACT_KINDS = ["finals", "nomodel", "ticket", "open-point", "refused", "unwritable", "undetermined", "unsupported", "stuck"];
// The fact kinds of an answer that stands beside a P3 record (expect.ts's rule P3_BESIDE; DECISIONS.md,
// 2026-12-10: undetermined and unwritable claim nothing about model existence).
const P3_BESIDE_KINDS = ["finals", "ticket", "open-point", "undetermined", "unwritable"];
const here = path.dirname(fileURLToPath(import.meta.url));
const corpusRoot = path.resolve(here, "..", "..");
const DOCUMENT_NAME = /^kore-k(\.([^/]+)|-llvm)?\.toml$/;

type Toml = Record<string, any>;
const readToml = (file: string): Toml => Bun.TOML.parse(fs.readFileSync(file, "utf8")) as Toml;

function main(): number {
  const args = process.argv.slice(2);
  let bindingPath: string | undefined;
  let out: string | undefined;
  const runs: string[] = [];
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--binding") bindingPath = args[++i];
    else if (args[i] === "--run") runs.push(args[++i]);
    else if (args[i] === "-o") out = args[++i];
    else { process.stderr.write(`stateview.ts: unknown argument ${args[i]}\n`); return 2; }
  }
  if (bindingPath === undefined || out === undefined) { process.stderr.write("stateview.ts: --binding and -o are required\n"); return 2; }
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath));
  const head = (answer: string): string => {
    const term = binding.parseKast(answer).kast.term;
    return term.node === "KApply" ? term.label.name : term.node;
  };
  // A wildcard end of head `h`: h(_), an answer whose one argument is a KAST variable (BOUNDARY: unsupported
  // and open; P3_BESIDE: done, unsupported and open beside undetermined(_) and unwritable(_, _)).
  const wildcard = (answer: string, h: string): boolean => {
    const term = binding.parseKast(answer).kast.term;
    return term.node === "KApply" && term.label.name === h && term.args?.length === 1 && term.args[0].node === "KVariable";
  };
  // P3_BESIDE's reading of an observed p3Beside document that holds (the header's `p3Answer`).
  const p3AnswerOf = (o: { verdict: string | null; kinds: string[] }): Record<string, string> | undefined => {
    if (o.verdict !== "holds") return undefined;
    if (o.kinds.length > 0 && o.kinds.every((k) => k === "nomodel")) return { p3Answer: "agrees" };
    if (o.kinds.some((k) => P3_BESIDE_KINDS.includes(k))) return { p3Answer: "beside", information: `P3 recorded beside, P2 answered ${[...new Set(o.kinds)].sort().join(", ")}` };
    // Another fact kind kink accepts there (none is expected), or a run with no facts.
    return o.kinds.length > 0 && o.kinds.every((k) => FACT_KINDS.includes(k)) ? { p3Answer: "other" } : { p3Answer: "unclassified" };
  };

  // Observed ends, by document path relative to the corpus root.
  const observed = new Map<string, { run: string; verdict: string | null; kinds: string[] }>();
  for (const file of runs) {
    const doc = JSON.parse(fs.readFileSync(file, "utf8"));
    for (const p of doc.programs ?? []) {
      const kinds = (p.ends ?? []).map((e: any) => e.facts?.kind ?? e.declared_by ?? e.class ?? "unknown");
      observed.set(p.id, { run: path.basename(file), verdict: p.expectation?.verdict ?? null, kinds });
    }
  }

  // FLOW.toml's expectation waivers, by document path relative to the corpus root: the ticket and the
  // head of the answer kore.k reaches there (the waiver's `reaches`, read by the binding's parseKast).
  const flow = readToml(path.join(corpusRoot, "native", "FLOW.toml"));
  const waivers = new Map<string, { ticket: string | null; reaches: string }>();
  for (const w of (flow.waiver ?? []) as Toml[]) {
    if (w.check !== "expectation") continue;
    waivers.set(w.program, { ticket: w.ticket ?? null, reaches: head(w.reaches.ends[0].cells.answer) });
  }

  const boundary = readToml(path.join(corpusRoot, "native", "BOUNDARY.toml"));
  const programs: any[] = [];
  for (const p of boundary.program as Toml[]) {
    const dir = path.join(corpusRoot, p.id);
    const record: any = {
      id: p.id,
      source: p.id.startsWith("cases/") ? "real-output" : "hand-written",
      boundary: { verdict: p.verdict, clauses: [...new Set((p.reasons ?? []).map((r: Toml) => r.clause).filter((c: unknown) => c !== undefined))].sort() },
      documents: [] as any[],
    };
    const endFile = path.join(dir, "end.toml");
    if (p.id.startsWith("native/controls/") && fs.existsSync(endFile)) {
      const t = readToml(endFile);
      const blocks = Array.isArray(t.end) ? t.end : [t.end];
      const strict = blocks.find((b: Toml) => !b.readings || b.readings.length === 0);
      const key = Object.keys(strict ?? {}).find((k) => !["readings", "defaults", "spurious"].includes(k));
      if (key !== undefined) record.strict = key;
      record.p3 = (t.p3 ?? []).map((r: Toml) => ({ under: r.under, evidence: r.evidence, ids: r.nomodel.length }));
    }
    const entryFile = path.join(dir, "entry.toml");
    if ((p.id.startsWith("texts/") || p.id.startsWith("cases/")) && fs.existsSync(entryFile)) {
      const records = readToml(entryFile).ruling?.kore?.p3;
      if (Array.isArray(records)) record.p3 = records.map((r: Toml) => ({ under: r.under, evidence: r.evidence, ids: r.nomodel.length }));
    }
    for (const f of fs.readdirSync(dir).filter((f: string) => DOCUMENT_NAME.test(f)).sort()) {
      const m = DOCUMENT_NAME.exec(f)!;
      const doc = readToml(path.join(dir, f));
      const ends = doc.expect.ends as Toml[];
      const rel = `${p.id}/${f}`;
      const accepts = (h: string) => ends.some((e: Toml) => wildcard(e.cells.answer, h));
      const p3Beside = accepts("done");
      const seen = observed.get(rel);
      const p3Answer = p3Beside && seen !== undefined ? p3AnswerOf(seen) : undefined;
      record.documents.push({
        file: f,
        run: m[2] === undefined ? "default" : "readings",
        ...(m[2] === undefined ? {} : { readings: m[2].split("+") }),
        expected: head(ends[0].cells.answer),
        widened: record.boundary.verdict !== "inside" && accepts("unsupported"),
        p3Beside,
        ...(waivers.has(rel) ? { waiver: waivers.get(rel) } : {}),
        ...(seen !== undefined ? { observed: seen } : {}),
        ...(p3Answer ?? {}),
      });
    }
    // SOUND_BY_WAIVER (DECISIONS.md, 2026-12-09, Q25 (c)): outside the boundary, a value different from the
    // recorded end stays an expectation waiver, which is the recorded T3 argument that the value is sound;
    // such a program is "outside, sound by argued waiver", neither debt nor coverage.
    if (record.boundary.verdict === "outside" && record.documents.some((d: any) => VALUE_HEADS.includes(d.waiver?.reaches))) record.soundByWaiver = true;
    programs.push(record);
  }

  // Counts, each with the predicate that computes it over `programs` (or over their documents).
  const counts: { predicate: string; value: number }[] = [];
  const tally = (predicate: string, n: number) => counts.push({ predicate, value: n });
  for (const source of ["hand-written", "real-output"]) {
    for (const verdict of ["inside", "outside", "unjudged"]) {
      tally(`programs with source = ${source} and boundary.verdict = ${verdict}`, programs.filter((r) => r.source === source && r.boundary.verdict === verdict).length);
    }
  }
  for (const verdict of ["inside", "outside", "unjudged"]) {
    for (const kind of [...new Set(programs.map((r) => r.strict).filter((k) => k !== undefined))].sort()) {
      const n = programs.filter((r) => r.boundary.verdict === verdict && r.strict === kind).length;
      if (n > 0) tally(`controls with boundary.verdict = ${verdict} and strict (the strict [[end]] block's recorded key, run = strict) = ${kind}`, n);
    }
  }
  const docs = programs.flatMap((r) => r.documents.map((d: any) => ({ r, d })));
  const keys = (f: (x: any) => string) => [...new Set(docs.map(f))].sort();
  for (const verdict of ["inside", "outside", "unjudged"]) {
    for (const kind of keys((x) => x.d.expected)) {
      for (const run of ["default", "readings"]) {
        const n = docs.filter((x) => x.r.boundary.verdict === verdict && x.d.expected === kind && x.d.run === run).length;
        if (n > 0) tally(`documents with boundary.verdict = ${verdict}, run = ${run} and expected (the head of ends[0]) = ${kind}`, n);
      }
    }
  }
  for (const verdict of ["inside", "outside", "unjudged"]) {
    for (const v of keys((x) => String(x.d.observed?.verdict ?? "not run"))) {
      const n = docs.filter((x) => x.r.boundary.verdict === verdict && String(x.d.observed?.verdict ?? "not run") === v).length;
      if (n > 0) tally(`documents with boundary.verdict = ${verdict} and observed.verdict (kink's expectation verdict; "not run" where no --run names it) = ${v}`, n);
    }
    for (const k of [...new Set(docs.flatMap((x) => x.d.observed?.kinds ?? []))].sort()) {
      const n = docs.filter((x) => x.r.boundary.verdict === verdict && (x.d.observed?.kinds ?? []).includes(k)).length;
      if (n > 0) tally(`documents with boundary.verdict = ${verdict} and some baseline end whose observed kind = ${k}`, n);
    }
  }
  tally(`programs with boundary.verdict = outside and soundByWaiver ("outside, sound by argued waiver": some document's FLOW.toml expectation waiver reaches a value, done or nomodel)`, programs.filter((r) => r.soundByWaiver).length);
  for (const verdict of ["inside", "outside", "unjudged"]) {
    for (const reaches of [...new Set(docs.map((x) => x.d.waiver?.reaches).filter((k) => k !== undefined))].sort()) {
      const n = docs.filter((x) => x.r.boundary.verdict === verdict && x.d.waiver?.reaches === reaches).length;
      if (n > 0) tally(`documents with boundary.verdict = ${verdict} and a FLOW.toml expectation waiver whose reaches (its head) = ${reaches}`, n);
    }
  }
  for (const verdict of ["inside", "outside", "unjudged"]) {
    const n = docs.filter((x) => x.r.boundary.verdict === verdict && x.d.p3Beside).length;
    if (n > 0) tally(`documents with boundary.verdict = ${verdict} and p3Beside (accepts done(_): a nomodel end beside its P3 record, P3_BESIDE)`, n);
    for (const a of ["agrees", "beside", "other", "unclassified"]) {
      const m = docs.filter((x) => x.r.boundary.verdict === verdict && x.d.p3Answer === a).length;
      if (m > 0) tally(`documents with boundary.verdict = ${verdict} and p3Answer = ${a} (a p3Beside document kink judges holds; "beside" is information, "P3 recorded beside, P2 answered X")`, m);
    }
  }
  for (const under of ["strict", "default", "reading"]) {
    for (const evidence of ["argued", "certified", "proved", "unknown"]) {
      const n = programs.filter((r) => (r.p3 ?? []).some((x: any) => x.under === under && x.evidence === evidence)).length;
      if (n > 0) tally(`programs with a P3 record ([[p3]], or [[ruling.kore.p3]] at an entry or a case) under = ${under} and evidence = ${evidence}`, n);
    }
  }
  fs.writeFileSync(out, JSON.stringify({ format: "kore-native-state-view/1", checker: boundary.checker, runs: runs.map((r) => path.basename(r)), counts, programs }, null, 1) + "\n");
  process.stdout.write(`wrote ${programs.length} programs, ${docs.length} documents, ${counts.length} counts to ${out}\n`);
  return 0;
}

process.exit(main());
