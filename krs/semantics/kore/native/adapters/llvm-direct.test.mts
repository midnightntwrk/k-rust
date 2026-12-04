// bun test adapters/llvm-direct.test.mts (in native/; LLVM_DIRECT_BINDING: the binding's .node file;
// KORE_K_KRUST_DEFINITION: krust's kcompile of kore.k, as llvm-direct.mts reads them).
//
// No LLVM tool runs here unless LLVM_DIRECT_LIVE=1. Every other test replays a transcript of
// llvm-direct.fixtures/ through runLeg, the adapter's logic over its backend:
//   c320, c7, c321        recorded live (LLVM_DIRECT_RECORD, 2026-11-29, binding 9d4a564685, LLVM
//                         backend 0.1.140) on the native controls c320-floatslice-values (kink's
//                         bisection case: Float literals and FLOAT hooks), c7-t425-disjoint (stated
//                         facts and two function equations) and c321-floatslice-t143-abs-zero
//                         (Float finals at both zeros); c320 re-recorded the same day (lane e1,
//                         with the run's guard and stack) after the control gained ge and le:
//                         its end has ten arguments, and its facts sit two sentences later; all
//                         three re-recorded live on their K-shaped texts (lane LLVMFIX, 2026-11-29,
//                         binding 9bca8260cf, main 632877e974): the backend's replies are as before
//                         (c320's byte for byte; c7 and c321 now carry the run's guard and stack);
//   c57, c58              recorded live (LLVM_DIRECT_RECORD, 2026-11-30, lane ADAPTCF-LLVM, the
//                         prebuilt binding .node of the main checkout dated 2026-11-29 17:23, LLVM
//                         backend 0.1.140) on c57-h3-keq-literals-apart and
//                         c58-h3-keq-ctors-apart: kseq and dotk declared with no attributes, run
//                         with their own declarations after step 0b's alignment;
//   c712                  recorded live the same way on c712-req-judged-after-empty: the matching
//                         step exits 0 and llvm-kompile dies by SIGSEGV (exit 139);
//   codegen-aborted       hand-written from kink's bisection log on c320's text with its facts left
//                         unmarked (v1: an uncaught std::out_of_range from llvm-kompile, exit 134),
//                         its pid scrubbed as scrubLog does;
//   c13                   the recorded call records of c13-t13-uncovered's llvm answer at base6
//                         (answers-llvm/, answer note 63dbabb2..: build cc8b19df.., run
//                         7bc497da.., session 07fb45e6.., which the adapter's form of the
//                         control gives under the scope with the 1 GiB stack), their `raw` copied
//                         as JSON: the build succeeds and the run aborts on the runtime's report
//                         `Called finish_rewriting with no output file specified`, one of the 27
//                         stuck function calls a8 ruled backend-internal-error (2026-12-04);
//   matching-aborts      the build replies of kink's LLVM evidence run (2026-11-29, LLVM backend
//                         0.1.140, before ADAPT4's `guard` and `stack`) on the 27 cases whose
//                         llvm-kompile-matching exited 1, taken from llvm-direct's own stderr line
//                         (split at its framing of the two logs; no KORE read), the c712 row once.
// Each control's text, start and end are read from controls/ (TOML structure only for end.toml's
// `module` and `finals`); every term is read, printed and compared by the binding.
//
// The live test, LLVM_DIRECT_LIVE=1 with K_KOMPILE set to the pinned kompile, runs the adapter end
// to end on c320 (one codegen and one run, a few seconds, well under 1 GB).
import { describe, expect, test } from "bun:test";
import { createRequire } from "node:module";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { doneAnswer, type KoreKDefinition } from "./finals-answer.mts";
import {
  ABORTED, ADAPTER_REFUSED, ASSUMES, BACKEND_INTERNAL_ERROR, BACKEND_REFUSED, codegenRefused, codegenSignalled, Failure, formMetrics, formRewrites,
  HYPOTHESIS, LiveBackend, matchingAbortSite, matchingRefused, MATCHING_REFUSALS, MemoBackend, ordinaryFailure, printerSyntax, ReplayBackend, requestRefusal, runCrashed, runLeg, runSignalled,
  RUN_STACK_KIB, runStuckFunctionCall, scrubLog, SIGNAL_MAX, SKIP_ATTRIBUTE, START_READING, STUCK_FUNCTION_CALL,
  type Answer, type Binding, type BuildReply, type Form, type RunReply, type ShapeQueries, type Transcript,
} from "./llvm-direct.mts";
import { Calls, type Lines } from "./calls.mts";
import { HOST_STOPS } from "./llvm-direct-run.mts";

const here = path.dirname(fileURLToPath(import.meta.url));
const native = path.resolve(here, "..");
const fixtures = path.join(here, "llvm-direct.fixtures");
const bindingPath = process.env.LLVM_DIRECT_BINDING;
const krust = process.env.KORE_K_KRUST_DEFINITION;
if (!bindingPath || !krust) throw new Error("set LLVM_DIRECT_BINDING and KORE_K_KRUST_DEFINITION (see the header)");
const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding & ShapeQueries & {
  parseKastNative(source: string): { text: string; json: string };
};
let koreKCache: KoreKDefinition | undefined;
const koreK = () => (koreKCache ??= binding.openRunnableDefinitionNative(krust));
const transcript = (name: string) => JSON.parse(fs.readFileSync(path.join(fixtures, `${name}.transcript.json`), "utf8")) as Transcript;

const control = (id: string) => {
  const dir = path.join(native, "controls", id);
  // An open end (c321 since 75efc311cf) states its finals under the decided defaults, `default_end`.
  const end = Bun.TOML.parse(fs.readFileSync(path.join(dir, "end.toml"), "utf8")) as { module: string; end: { finals?: string[] }[]; default_end?: { finals?: string[] } };
  return { def: fs.readFileSync(path.join(dir, `${id}.kore`), "utf8"), pgm: fs.readFileSync(path.join(dir, "start.kore"), "utf8"), module: end.module, finals: (end.end[0].finals ?? end.default_end?.finals)! };
};
const c320 = control("c320-floatslice-values");
const c7 = control("c7-t425-disjoint");
const c321 = control("c321-floatslice-t143-abs-zero");
const c111 = control("c111-guard-hookless-items");
const S = JSON.stringify({ tag: "SortApp", name: "SortS", args: [] });

async function replay(c: ReturnType<typeof control>, t: Transcript): Promise<Answer> {
  const form = formRewrites(binding, c.def, [c.pgm]) as Form;
  return runLeg({ binding, object: binding.parseKoreDefinitionNative(c.def), module: c.module, pgm: c.pgm, koreK, backend: new ReplayBackend(t), form });
}

// Two answer cells are one term: each K text read back by the binding, compared as KAST.
const sameCell = (left: string, right: string) =>
  binding.kastFirstDifferenceNative(binding.parseKastNative(left).json, binding.parseKastNative(right).json) === null;
// The control's written end as an answer cell, as written: a control's end spells each Float as
// kore.k does, which the leg now writes too (normalizeLlvmEndKoreSpellingNative), so no side is
// respelled. `koreSpelled` checks that claim: the binding respells none of the written Floats.
const written = (c: ReturnType<typeof control>) =>
  doneAnswer(binding, koreK(), binding.parseKoreDefinitionNative(c.def), { module: c.module, sort: S, start: binding.parseKoreNative(c.pgm).json }, c.finals.map((text) => ({ text }))).text;
const koreSpelled = (c: ReturnType<typeof control>) =>
  c.finals.every((text) => (JSON.parse(binding.normalizeLlvmEndKoreSpellingNative(c.def, text)).floats as unknown[]).length === 0);
const cell = (a: Answer) => {
  if (a.end !== "final") throw new Error(`the answer is ${JSON.stringify(a)}, not final`);
  return a.cells.answer;
};

describe("a final answer", () => {
  test("c320: the bisection's case answers final; its Floats are the written end's, in kore.k's spelling", async () => {
    const answer = await replay(c320, transcript("c320"));
    expect(answer.readings).toEqual([...HYPOTHESIS, START_READING]);
    expect(answer.assumes).toEqual(["free-constructors"]);
    // The written end spells 1500.0p53x11, kore.k's spelling; the backend wrote another text of
    // each of the three values, which the leg respells (the metric counts them).
    expect(koreSpelled(c320)).toBe(true);
    expect(sameCell(cell(answer), written(c320))).toBe(true);
    if (answer.end !== "final") return;
    expect(answer.metrics).toEqual({ ...formMetrics(formRewrites(binding, c320.def, [c320.pgm]) as Form), "llvm-floats-canonicalised": 3 });
    expect(answer.metrics?.["llvm-stated-facts-skipped"]).toBe(8);
  });

  test("c7: function equations are compiled, not skipped: d steps to f(a), which is b", async () => {
    const answer = await replay(c7, transcript("c7"));
    expect(sameCell(cell(answer), written(c7))).toBe(true);
  });

  test("where the binding refuses to respell, the end is read plain, its Floats as the backend wrote them, and the refusal is noted", async () => {
    const refusing = { ...binding, normalizeLlvmEndKoreSpellingNative: () => { throw new Error("above-range Float"); } } as typeof binding;
    let noted: string | null = null;
    const answer = await runLeg({
      binding: refusing, object: binding.parseKoreDefinitionNative(c320.def), module: c320.module, pgm: c320.pgm, koreK,
      backend: new ReplayBackend(transcript("c320")), form: formRewrites(binding, c320.def, [c320.pgm]) as Form, floats: (_f, refused) => (noted = refused),
    });
    expect(noted).toBe("above-range Float");
    expect(answer.end).toBe("final");
    expect(sameCell(cell(answer), written(c320))).toBe(false); // the backend's own spelling kept
  });

  test("c321: Float zeros of two formats and a negative number, in kore.k's spelling on both sides", async () => {
    const answer = await replay(c321, transcript("c321"));
    expect(koreSpelled(c321)).toBe(true);
    expect(sameCell(cell(answer), written(c321))).toBe(true);
  });

  test("c57, c58: texts declaring kseq and dotk with no attributes run with their own declarations and give the written end", async () => {
    for (const [id, name] of [["c57-h3-keq-literals-apart", "c57"], ["c58-h3-keq-ctors-apart", "c58"]]) {
      const c = control(id);
      const answer = await replay(c, transcript(name));
      expect(sameCell(cell(answer), written(c))).toBe(true);
      if (answer.end === "final") expect(answer.metrics?.["llvm-prelude-attributes-aligned"]).toBe(2);
    }
  });

  test("acceptance is never the matching step's exit status: codegen built the interpreter", async () => {
    const t = transcript("c320");
    (t[0].reply as BuildReply).matching = { exit: 1, log: "a matching failure" };
    expect((await replay(c320, t)).end).toBe("final");
  });
});

describe("step 0: the text's form", () => {
  test("c320: the prelude's four sentences, the eight stated facts skipped with non-executable, the rewrite and the no-junk axiom not", () => {
    const form = formRewrites(binding, c320.def, [c320.pgm]) as Form;
    expect(form.prelude.map((s) => [s.sentence, s.kind, s.name])).toEqual([[0, "sort", "SortK"], [1, "sort", "SortKItem"], [2, "symbol", "inj"], [3, "axiom", null]]);
    // The hand-written facts (go and c one value each, go and c apart), then the K-shaping's: go and
    // c apart again, c one-way, and one value of each total hook. Every one of these symbols is
    // declared without sort parameters, so each one-value sentence is at the symbol's one instance:
    // one-value, not one-value-at (the binding's reader at main 72a75f0252, ONEVALUE).
    expect(form.skipped.map((s) => [s.sentence, s.fact.form, s.fact.symbols, s.already])).toEqual([
      [17, "one-value", ["Lblgo"], false], [18, "one-value", ["Lblc"], false], [19, "apart", ["Lblgo", "Lblc"], false],
      [21, "apart", ["Lblgo", "Lblc"], false], [22, "one-way", ["Lblc"], false],
      [23, "one-value", ["LblisNaN"], false], [24, "one-value", ["Lblprec"], false], [25, "one-value", ["Lblexpb"], false],
    ]);
    // S's no-junk axiom (the K-shaping's) states no fact the reader recognises: left as written.
    expect(form.unmarked.map((a) => [a.sentence, a.fact, a.erratum, a.silence])).toEqual([[26, null, null, null]]);
    const json = JSON.parse(binding.parseKoreDefinitionNative(form.text).toJson());
    const sentences = json.definition.modules[0].sentences as { tag: string; attributes: { name?: string }[] }[];
    const marked = sentences.flatMap((s, i) => (s.attributes.some((a) => a.name === SKIP_ATTRIBUTE) ? [i] : []));
    expect(marked).toEqual([17, 18, 19, 21, 22, 23, 24, 25]);
    // The text run declares the prelude's sentences now, each identical to the prelude's own, so a
    // second pass reuses all four and writes nothing.
    const again = formRewrites(binding, form.text, [c320.pgm]) as Form;
    expect("end" in again).toBe(false);
    expect(again.prelude.map((s) => [s.sentence, s.kind, s.name])).toEqual([[0, "reused", "SortK"], [1, "reused", "SortKItem"], [2, "reused", "inj"], [3, "reused", null]]);
    expect(formMetrics(again)["llvm-prelude-sentences-added"]).toBe(0);
    expect(formMetrics(again)["llvm-prelude-sentences-reused"]).toBe(4);
    expect(again.text).toBe(form.text);
  });

  test("c3440: a total hook's one-value sentence at each of four instances of a sort-parametric symbol is skipped as one-value-at, with its instance", () => {
    // rr{W1, W2} is declared with hook, function and total; the text writes its one-value sentence
    // at rr{Sort4, Sort8}, rr{Sort16, Sort8}, rr{Sort8, Sort64} and rr{Sort8, Sort8} only, so each
    // states one value at that instance and nothing at the others (the binding's one-value-at). It
    // is a stated fact as c320's isNaN, prec and expb sentences are, and is marked as they are.
    const c3440 = control("c3440-param1-t454-round-instance");
    const form = formRewrites(binding, c3440.def, [c3440.pgm]) as Form;
    expect("end" in form).toBe(false);
    expect(form.skipped.filter((s) => s.fact.form === "one-value-at").map((s) => [s.sentence, s.fact.symbols, s.fact.instance, s.already])).toEqual([
      [18, ["Lblrr"], ["Sort4{}", "Sort8{}"], false], [19, ["Lblrr"], ["Sort16{}", "Sort8{}"], false],
      [20, ["Lblrr"], ["Sort8{}", "Sort64{}"], false], [21, ["Lblrr"], ["Sort8{}", "Sort8{}"], false],
    ]);
    // go and c, K-shaped, are one-value at their one instance: no sort parameter.
    expect(form.skipped.filter((s) => s.fact.form === "one-value").map((s) => s.fact.symbols)).toEqual([["Lblgo"], ["Lblc"]]);
    const json = JSON.parse(binding.parseKoreDefinitionNative(form.text).toJson());
    const sentences = json.definition.modules[0].sentences as { attributes: { name?: string }[] }[];
    expect(sentences.flatMap((s, i) => (s.attributes.some((a) => a.name === SKIP_ATTRIBUTE) ? [i] : []))).toEqual([14, 15, 16, 17, 18, 19, 20, 21]);
  });

  test("c7: ten facts skipped; the two equations and S's no-junk axiom left for the backend", () => {
    const form = formRewrites(binding, c7.def, [c7.pgm]) as Form;
    expect(form.skipped.length).toBe(10);
    // 20 and 21 are e and e', 23 the K-shaping's no-junk axiom of S (22 is the rewrite).
    expect(form.unmarked.map((a) => [a.sentence, a.fact, a.erratum, a.silence])).toEqual([[20, null, null, null], [21, null, null, null], [23, null, null, null]]);
  });

  test("c111: a text that declares SortKItem otherwise than the prelude is could-not-apply adapter-refused with the binding's reason, before any run", () => {
    // c111's own SortKItem declaration differs from the prelude's (measured with the binding at
    // b4d808381d), so it is not reused.
    const answer = formRewrites(binding, c111.def, [c111.pgm]) as Answer;
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([]);
    expect(answer.assumes).toEqual([...ASSUMES]);
    if (answer.end === "could-not-apply") expect(answer.reason.startsWith(`${ADAPTER_REFUSED} `)).toBe(true);
    if (answer.end === "could-not-apply") expect(answer.reason).toContain("already declares SortKItem");
  });

  test("step 0b: a case's kseq and dotk with attributes LLVM does not read get the prelude's list and are reused (c57, c930, t224)", () => {
    for (const [dir, keys] of [["controls/c57-h3-keq-literals-apart", [[], []]], ["controls/c930-kdnank-nan-spelling-keq", [[], []]], ["../texts/t224-all-path-alias", [["constructor", "functional"]]]] as const) {
      const id = path.basename(dir);
      const def = fs.readFileSync(path.join(native, dir, `${id}.kore`), "utf8");
      const form = formRewrites(binding, def, []) as Form;
      expect("end" in form).toBe(false);
      expect(form.aligned.map((a) => a.attributes)).toEqual(keys);
      expect(formMetrics(form)["llvm-prelude-attributes-aligned"]).toBe(keys.length);
      // The binding reused each aligned declaration: its signature is the prelude's.
      for (const a of form.aligned) expect(form.prelude.some((s) => s.kind === "reused" && s.name === a.name)).toBe(true);
      // The text run declares kseq with the prelude's three keys, in its order.
      const run = JSON.parse(binding.parseKoreDefinitionNative(form.text).toJson()).definition.modules[0].sentences as { tag: string; name?: string; attributes: { name?: string }[] }[];
      expect(run.find((s) => s.tag === "Symbol" && s.name === "kseq")!.attributes.map((a) => a.name)).toEqual(["constructor", "functional", "injective"]);
    }
  });

  test("step 0b: a kseq that LLVM would read otherwise (a function) is not aligned, and the binding's refusal stands", () => {
    const c57 = control("c57-h3-keq-literals-apart");
    const json = JSON.parse(binding.parseKoreDefinitionNative(c57.def).toJson()).definition.modules[0];
    const index = (json.sentences as { tag: string; name?: string }[]).findIndex((s) => s.tag === "Symbol" && s.name === "kseq");
    const fn = binding.replaceKoreAttributesNative(c57.def, [{ module: json.name, index, attributes: JSON.stringify([{ tag: "App", name: "function", sorts: [], args: [] }]) }]);
    const answer = formRewrites(binding, fn, []) as Answer;
    expect(answer.end).toBe("could-not-apply");
    if (answer.end === "could-not-apply") expect(answer.reason).toContain("already declares kseq");
  });

  test("step 0b: SortKItem or SortK declared with a key LLVM reads as its category stays refused, the reason naming it (c110, c111, c360, c625)", () => {
    for (const [id, says] of [
      ["c110-guard-set-concat-overlap", 'SortKItem (sentence 1 of module C110-GUARD-SET-CONCAT-OVERLAP) carries hook "INT.Int"'],
      ["c111-guard-hookless-items", "SortKItem (sentence 1 of module C111-GUARD-HOOKLESS-ITEMS) carries hasDomainValues"],
      ["c360-tokslice-hookless-value", "SortK (sentence 1 of module C360-TOKSLICE-HOOKLESS-VALUE) carries hasDomainValues"],
      ["c625-keq-k-sort-hook", 'SortK (sentence 1 of module C625-KEQ-K-SORT-HOOK) carries hook "K.K"'],
    ]) {
      const c = control(id);
      const answer = formRewrites(binding, c.def, [c.pgm]) as Answer;
      expect(answer.end).toBe("could-not-apply");
      if (answer.end !== "could-not-apply") continue;
      expect(answer.class).toBe("adapter-refused");
      expect(answer.reason).toContain(says);
      expect(answer.reason).toContain("which LLVM reads as that sort's category");
    }
  });

  test("step 0i: the named identities apply where a8 admitted them, each listed by name at its DEF position, and nowhere on c320 or c7", () => {
    for (const c of [c320, c7]) {
      const form = formRewrites(binding, c.def, [c.pgm]) as Form;
      expect(form.identities).toEqual([]);
      expect(formMetrics(form)["form-identities-applied"]).toBe(0);
    }
    const cases: [string, [number, string][]][] = [
      ["c705-lhs-top-step", [[13, "top-argument-fresh-variable"]]],
      ["c706-lhs-top-and-apart", [[13, "and-top-left-unit"]]],
      ["c10-t211-owise-premise", [[17, "and-top-right-unit"]]],
      ["c24-self-equation", [[11, "membership-as-pattern"]]],
      ["c840-selfcyc-self-application-final", [[7, "membership-as-pattern"]]],
      ["c95-alias-validity-undecided", [[3, "unapplied-alias-dropped"]]],
    ];
    for (const [id, expected] of cases) {
      const c = control(id);
      const form = formRewrites(binding, c.def, [c.pgm]) as Form;
      expect("end" in form).toBe(false);
      expect(form.identities.map((i) => [i.sentence, i.identity])).toEqual(expected);
      expect(formMetrics(form)["form-identities-applied"]).toBe(expected.length);
    }
    // An alias the start applies is kept.
    const c95 = control("c95-alias-validity-undecided");
    const kept = formRewrites(binding, c95.def, ["fix{}(Lbla{}())"]) as Form;
    expect(kept.identities).toEqual([]);
  });
});

describe("the request: what the adapter cannot ask the backend is adapter-refused, never rejected", () => {
  // Each case's DEF, PGM and MODULE as its kore-k.toml names them (TOML structure only).
  const request = (dir: string) => {
    const at = path.join(native, dir);
    const doc = Bun.TOML.parse(fs.readFileSync(path.join(at, "kore-k.toml"), "utf8")) as { inputs: { DEF: { $file: string }; PGM: { $file: string }; MODULE: string } };
    return { def: fs.readFileSync(path.join(at, doc.inputs.DEF.$file), "utf8"), pgm: fs.readFileSync(path.join(at, doc.inputs.PGM.$file), "utf8"), module: doc.inputs.MODULE };
  };
  const refusalOf = (dir: string) => {
    const r = request(dir);
    return requestRefusal(binding, binding.parseKoreDefinitionNative(r.def), r.module, r.pgm);
  };
  test("c82 (MODULE names no module), n23-dup-module (MODULE declared twice) and t463 (PGM does not read) are adapter-refused, saying which", () => {
    for (const [dir, says] of [
      ["controls/c82-mainmod-t462-module-absent", "names none of DEF's modules"],
      ["../malformed/n23-dup-module", "names 2 of DEF's modules"],
      ["../texts/t463-start-not-valid-pattern", "PGM does not read against module T463-START-NOT-VALID-PATTERN"],
    ]) {
      const answer = refusalOf(dir);
      expect(answer?.end).toBe("could-not-apply");
      if (answer?.end !== "could-not-apply") continue;
      expect(answer.class).toBe("adapter-refused");
      expect(answer.reason.startsWith(`${ADAPTER_REFUSED} no request can be formed: `)).toBe(true);
      expect(answer.reason).toContain(says);
    }
  });

  test("an invalid DEF is no reason of the adapter's: t412 and n22 form a request (the backend is asked)", () => {
    for (const dir of ["../texts/t412-ill-sorted-application", "../malformed/n22-ill-unimported"]) {
      expect(binding.parseKoreDefinitionNative(request(dir).def).validity()).not.toBeNull();
      expect(refusalOf(dir)).toBeNull();
    }
  });

  test("a text of two modules is refused at step 0b with the reason that no text the adapter writes keeps MODULE's meaning (n22)", () => {
    const answer = formRewrites(binding, request("../malformed/n22-ill-unimported").def, []) as Answer;
    expect(answer.end).toBe("could-not-apply");
    if (answer.end === "could-not-apply") {
      expect(answer.class).toBe("adapter-refused");
      expect(answer.reason).toContain("DEF has 2 modules");
      expect(answer.reason).toContain("kore_definition::add_module");
    }
  });

  test("a PGM that is no KORE pattern is adapter-refused; a valid request is not", () => {
    const object = binding.parseKoreDefinitionNative(c320.def);
    expect(requestRefusal(binding, object, c320.module, "(")?.end).toBe("could-not-apply");
    expect(requestRefusal(binding, object, c320.module, c320.pgm)).toBeNull();
  });
});

describe("codegen's refusal and no answer", () => {
  test("codegen's death by SIGSEGV on c712 (recorded) is no refusal: could-not-apply aborted, under the hypothesis", async () => {
    const c712 = control("c712-req-judged-after-empty");
    const t = transcript("c712");
    const build = t[0].reply as BuildReply;
    expect([build.matching.exit, build.codegen.exit, build.built]).toEqual([0, 139, false]);
    expect(codegenRefused(build)).toBe(false); // a signal's status, never a refusal
    expect(codegenSignalled(build)).toBe(true);
    const answer = await replay(c712, t);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([...HYPOTHESIS]);
    expect(answer.assumes).toEqual([...ASSUMES]);
    if (answer.end === "could-not-apply") {
      expect(answer.class).toBe("aborted");
      expect(answer.reason.startsWith(`${ABORTED} llvm-kompile died on the text by SIGSEGV (exit 139)`)).toBe(true);
      expect(answer.reason).not.toContain("core"); // the wrapper's line depends on the host's core settings
    }
    // The same report with an ordinary status is no death; a signal's status with no report of the
    // death, or after a matching step that did not exit 0, gives no answer.
    expect(codegenSignalled({ ...build, codegen: { ...build.codegen, exit: 1 } })).toBe(false);
    expect(codegenSignalled({ ...build, codegen: { exit: 139, log: "" } })).toBe(false);
    expect(codegenSignalled({ ...build, codegen: { ...build.codegen, exit: 134 } })).toBe(false); // SIGABRT's status, SIGSEGV's report
    expect(codegenSignalled({ ...build, matching: { exit: 1, log: "" } })).toBe(false);
    const quiet = await replay(c712, [{ call: "build", reply: { ...build, codegen: { exit: 139, log: "" } } }]).catch((e) => e);
    expect((quiet as Failure).code).toBe(1);
  });

  test("codegen's abort on an uncaught exception (bisection v1, exit 134) is no refusal: could-not-apply aborted", async () => {
    const t = transcript("codegen-aborted");
    const build = t[0].reply as BuildReply;
    expect(codegenRefused(build)).toBe(false);
    expect(codegenSignalled(build)).toBe(true);
    const answer = await replay(c320, t);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([...HYPOTHESIS]);
    expect(answer.assumes).toEqual([...ASSUMES]);
    if (answer.end === "could-not-apply") {
      expect(answer.class).toBe("aborted");
      expect(answer.reason.startsWith(`${ABORTED} llvm-kompile died on the text by SIGABRT (exit 134)`)).toBe(true);
      // The runtime's report is kept: the exception's type and its message.
      expect(answer.reason).toContain("terminate called after throwing an instance of 'std::out_of_range'");
      expect(answer.reason).toContain("what():  map::at");
    }
    // A long log ahead of the report (the reason keeps the log's tail) keeps the report too.
    const long = { ...build, codegen: { ...build.codegen, log: `${"llvm-kompile: note\n".repeat(500)}${build.codegen.log}` } };
    const longer = await replay(c320, [{ ...t[0], reply: long }, ...t.slice(1)]);
    expect(longer.end).toBe("could-not-apply");
    if (longer.end === "could-not-apply") {
      expect(longer.reason).toContain("'std::out_of_range'");
      expect(longer.reason).toContain("what():  map::at");
    }
  });

  test("the interpreter's death with the runtime's report of an uncaught exception is could-not-apply aborted; bad_alloc or a bare status gives no answer", async () => {
    // Hand-written in the C++ runtime's form of the report; no run of this corpus has shown one yet.
    const report = "terminate called after throwing an instance of 'std::invalid_argument'\n  what():  Division by zero\n";
    const reply = { exit: 134, output: null, log: report };
    expect(runCrashed(reply)).toBe(true);
    const answer = await replay(c320, [transcript("c320")[0], { call: "run", reply }]);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([...HYPOTHESIS, START_READING]);
    if (answer.end === "could-not-apply") {
      expect(answer.class).toBe("aborted"); // another what() than STUCK_FUNCTION_CALL's names no known site
      expect(answer.reason.startsWith(`${ABORTED} the search interpreter exited 134 on an uncaught exception`)).toBe(true);
      // The runtime's report is kept: the exception's type and its message.
      expect(answer.reason).toContain("'std::invalid_argument'");
      expect(answer.reason).toContain("what():  Division by zero");
    }
    expect(runCrashed({ ...reply, log: report.replace("std::invalid_argument", "std::bad_alloc") })).toBe(false);
    expect(runCrashed({ ...reply, exit: 139, log: "" })).toBe(false);
    expect(runCrashed({ ...reply, exit: 0 })).toBe(false);
  });

  test("c13 (recorded): the run's abort on a stuck function call, which the search mode cannot report, is backend-internal-error (a8 2026-12-04)", async () => {
    const t = transcript("c13");
    const run = t[1].reply as RunReply;
    expect(runStuckFunctionCall(run)).toBe(true);
    expect(runCrashed(run)).toBe(true); // the site is read inside the runtime's report
    const answer = await replay(control("c13-t13-uncovered"), t);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([...HYPOTHESIS, START_READING]);
    if (answer.end === "could-not-apply") {
      expect(answer.class).toBe("backend-internal-error");
      expect(answer.reason.startsWith(`${BACKEND_INTERNAL_ERROR} stuck function call in search mode cannot be reported: a limit of the LLVM backend, not a verdict on the program.`)).toBe(true);
      expect(answer.reason).toContain("abort_when_stuck (lib/codegen/Decision.cpp:853-902)");
      expect(answer.reason).toContain("runtime/util/finish_rewriting.cpp:52-54");
      expect(answer.reason).toContain(`what():  ${STUCK_FUNCTION_CALL}`);
    }
    // Not this site: an allocation failure, a clean exit, or the line with no runtime report.
    expect(runStuckFunctionCall({ ...run, log: `${run.log}std::bad_alloc\n` })).toBe(false);
    expect(runStuckFunctionCall({ ...run, exit: 0 })).toBe(false);
    expect(runStuckFunctionCall({ ...run, log: `${STUCK_FUNCTION_CALL}\n` })).toBe(false);
  });

  test("a built interpreter's death by SIGABRT or SIGSEGV under the scope's guard with the 1 GiB stack limit is aborted; under other limits no answer", async () => {
    // c35's and c266's runs (2026-11-29: under the 8 MiB default, with the stack limit lifted, and
    // twice each under 1 GiB, all with `ulimit -c 0`): exit 139 and 134, the log only timeout's line
    // about the core.
    expect(RUN_STACK_KIB).toBe(String(1024 * 1024)); // 1 GiB in `ulimit -s`'s KiB
    const reply = { exit: 139, output: null, log: "timeout: the monitored command dumped core\n", guard: "systemd-scope" as const, stack: RUN_STACK_KIB };
    expect(runSignalled(reply)).toBe(true);
    expect(runSignalled({ ...reply, exit: 134 })).toBe(true);
    const answer = await replay(c320, [transcript("c320")[0], { call: "run", reply }]);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([...HYPOTHESIS, START_READING]);
    if (answer.end === "could-not-apply") {
      expect(answer.class).toBe("aborted");
      expect(answer.reason.startsWith(`${ABORTED} the search interpreter, built by codegen, died on the start by SIGSEGV (exit 139)`)).toBe(true);
      expect(answer.reason).not.toContain("core"); // timeout's line depends on the host's core settings
    }
    expect(answer.end === "could-not-apply" && answer.reason).toContain("with a stack limit of 1 GiB");
    expect(runSignalled({ ...reply, stack: "8192" })).toBe(false); // the host's limit, not the adapter's
    expect(runSignalled({ ...reply, stack: "unlimited" })).toBe(false); // not the fixed 1 GiB
    expect(runSignalled({ ...reply, guard: "rlimit-as" })).toBe(false); // an address-space limit could give it
    expect(runSignalled({ ...reply, stack: undefined })).toBe(false);
    expect(runSignalled({ ...reply, exit: 137 })).toBe(false);
    expect(runSignalled({ ...reply, log: "std::bad_alloc" })).toBe(false);
    const limited = await replay(c320, [transcript("c320")[0], { call: "run", reply: { ...reply, stack: "8192" } }]).catch((e) => e);
    expect((limited as Failure).code).toBe(1);
  });

  test("a built interpreter's death by SIGFPE under the scope's guard with the 1 GiB stack limit is aborted (c4215); under other limits no answer", async () => {
    // c4215's recorded run (answers-llvm/a7c98c88..): exit 136, the log only timeout's line.
    const reply = { exit: 136, output: null, log: "timeout: the monitored command dumped core\n", guard: "systemd-scope" as const, stack: RUN_STACK_KIB };
    expect(runSignalled(reply)).toBe(true);
    const answer = await replay(c320, [transcript("c320")[0], { call: "run", reply }]);
    expect(answer.end === "could-not-apply" && answer.class).toBe("aborted");
    if (answer.end === "could-not-apply") {
      expect(answer.reason.startsWith(`${ABORTED} the search interpreter, built by codegen, died on the start by SIGFPE (exit 136)`)).toBe(true);
    }
    expect(runSignalled({ ...reply, guard: "rlimit-as" })).toBe(false);
    expect(runSignalled({ ...reply, stack: "8192" })).toBe(false);
  });

  test("the linker's report of an undefined hook function after matching exited 0 is backend-refused (c751-c758); a matching step that exited nonzero is no refusal", async () => {
    // c751's codegen log (2026-11-29), its mktemp object name scrubbed.
    const log = scrubLog("ld.lld: error: undefined symbol: hook_BYTES_decodeBytes\n>>> referenced by tmp.Tfr46DsIJM.o:(apply_rule_5)\nclang++: error: linker command failed with exit code 1 (use -v to see invocation)\n", "/w");
    expect(log).toContain("tmp.<random>.o");
    const build: BuildReply = { matching: { exit: 0, log: "" }, codegen: { exit: 1, log }, built: false };
    expect(codegenRefused(build)).toBe(true);
    const answer = await replay(c320, [{ call: "build", reply: build }]);
    expect(answer.end === "could-not-apply" && answer.class).toBe("backend-refused");
    // A matching step that exited 1 is never codegen's refusal; it is the backend's only by a
    // signature of MATCHING_REFUSALS (the describe below).
    expect(codegenRefused({ ...build, matching: { exit: 1, log: "Exception in thread \"main\" scala.MatchError" } })).toBe(false);
    expect(codegenRefused({ ...build, codegen: { exit: 1, log: "clang++: error: linker command failed with exit code 1" } })).toBe(false);
    // The signature under a signal's status is no refusal (and no death codegenSignalled reads).
    for (const exit of [134, 139, 137]) expect(codegenRefused({ ...build, codegen: { exit, log } })).toBe(false);
    expect(codegenSignalled({ ...build, codegen: { exit: 139, log } })).toBe(false);
  });

  test("the KORE scanner's report of a character outside its lexicon (exit 255, n33 and c1332) is backend-refused; 255 with no signature gives no answer", async () => {
    // The scanner's own line (KOREScanner.l:109 and :128), as llvm-kompile-codegen writes it on a
    // raw character; the location's form is the scanner's, its numbers this test's.
    const log = 'Scanner error at definition.kore:12.34-35: Unknown token "\t"\n\n';
    const build: BuildReply = { matching: { exit: 0, log: "" }, codegen: { exit: 255, log }, built: false };
    expect(codegenRefused(build)).toBe(true);
    const answer = await replay(c320, [{ call: "build", reply: build }]);
    expect(answer.end === "could-not-apply" && answer.class).toBe("backend-refused");
    // 255 is a process's own exit (exit(-1)); no signal's death gives it (129 to 128 + SIGRTMAX).
    expect(ordinaryFailure(255)).toBe(true);
    for (const exit of [129, 134, 139, 137, 143, 128 + SIGNAL_MAX]) expect(ordinaryFailure(exit)).toBe(false);
    for (const exit of [1, 124, 127, 128, 128 + SIGNAL_MAX + 1]) expect(ordinaryFailure(exit)).toBe(true);
    expect(ordinaryFailure(0)).toBe(false);
    const max = spawnSync("bash", ["-c", "kill -l SIGRTMAX"], { encoding: "utf8" });
    expect(Number(max.stdout.trim())).toBe(SIGNAL_MAX);
    // A truly unknown abort with status 255 stays no known refusal; a signature needs all its fragments.
    expect(codegenRefused({ ...build, codegen: { exit: 255, log: "something else failed\n" } })).toBe(false);
    expect(codegenRefused({ ...build, codegen: { exit: 255, log: 'Unknown token "x"\n' } })).toBe(false);
    const unknown = await replay(c320, [{ call: "build", reply: { ...build, codegen: { exit: 255, log: "something else failed\n" } } }]).catch((e) => e);
    expect((unknown as Failure).code).toBe(1);
    expect((unknown as Failure).message).toContain("codegen failed with no known refusal");
    // The signature under a signal's status is no refusal; after a matching step that exited 1, none.
    for (const exit of [134, 139]) expect(codegenRefused({ ...build, codegen: { exit, log } })).toBe(false);
    expect(codegenRefused({ ...build, matching: { exit: 1, log: "" } })).toBe(false);
  });

  test("an end that is a KORE pattern both readers refuse is adapter-refused with the binding's reason; an end that is no KORE pattern gives no answer", async () => {
    const run = transcript("c320")[1].reply as RunReply;
    // Both readers refuse, as on c460's end (a Float \dv with no canonical text); the end reads.
    const refusing = {
      ...binding,
      normalizeLlvmEndKoreSpellingNative: () => { throw new Error("no kore.k spelling"); },
      normalizeLlvmEndNative: () => { throw new Error("the LLVM end is refused: \\dv{SortF{}}(\"0.100000000e1p24x1\"): no canonical Float text: UncomputedFormat"); },
    } as typeof binding;
    const answer = await runLeg({
      binding: refusing, object: binding.parseKoreDefinitionNative(c320.def), module: c320.module, pgm: c320.pgm, koreK,
      backend: new ReplayBackend(transcript("c320")), form: formRewrites(binding, c320.def, [c320.pgm]) as Form,
    });
    expect(answer.end).toBe("could-not-apply");
    if (answer.end === "could-not-apply") {
      expect(answer.class).toBe("adapter-refused");
      expect(answer.reason).toContain("0.100000000e1p24x1");
    }
    // The end is no KORE pattern (the reader's own gap, as on c440's end): no answer.
    const unread = await replay(c320, [transcript("c320")[0], { call: "run", reply: { ...run, output: "(" } }]).catch((e) => e);
    expect(unread).toBeInstanceOf(Failure);
    expect((unread as Failure).code).toBe(1);
  });

  test("a final that does not read is adapter-refused where DEF is invalid by the binding, and no answer where DEF is valid", async () => {
    const t412Dir = path.join(native, "..", "texts", "t412-ill-sorted-application");
    const t412 = { def: fs.readFileSync(path.join(t412Dir, "t412-ill-sorted-application.kore"), "utf8"), module: "T412-ILL-SORTED-APPLICATION" };
    const invalid = binding.parseKoreDefinitionNative(t412.def);
    expect(invalid.validity()).not.toBeNull();
    // c320's run, with PGM read as written (the request's check and step 1) and every final given
    // t412's violation (FinalUnread); DEF's validity is t412's (invalid) or c320's own (valid).
    const valid = binding.parseKoreDefinitionNative(c320.def);
    let calls = 0;
    const stub = (validity: () => string | null) => ({
      moduleNames: () => valid.moduleNames(),
      patternViolation: (m: string, j: string, s?: string) => (calls++ < 2 ? valid.patternViolation(m, j, s) : JSON.stringify({ sort: null, violation: { condition: "ArgumentSort" } })),
      normalizeEnd: (s: string, f: string[], start: string) => valid.normalizeEnd(s, f, start),
      toJson: (p?: boolean) => valid.toJson(p),
      validity,
    });
    const refused = await runLeg({ binding, object: stub(() => invalid.validity()), module: c320.module, pgm: c320.pgm, koreK, backend: new ReplayBackend(transcript("c320")), form: formRewrites(binding, c320.def, [c320.pgm]) as Form });
    expect(refused.end === "could-not-apply" && refused.class).toBe("adapter-refused");
    if (refused.end === "could-not-apply") expect(refused.reason).toContain("ArgumentSort");
    expect(valid.validity()).toBeNull();
    calls = 0;
    const failed = await runLeg({ binding, object: stub(() => valid.validity()), module: c320.module, pgm: c320.pgm, koreK, backend: new ReplayBackend(transcript("c320")), form: formRewrites(binding, c320.def, [c320.pgm]) as Form }).catch((e) => e);
    expect((failed as Failure).code).toBe(1);
  });

  test("no refusal and no death read where the log names std::bad_alloc (the host's memory) or the matching step did not end", () => {
    const aborted = transcript("codegen-aborted")[0].reply as BuildReply;
    const oom = { ...aborted, codegen: { exit: 134, log: aborted.codegen.log.replace("std::out_of_range", "std::bad_alloc") } };
    expect(codegenRefused(oom)).toBe(false);
    expect(codegenSignalled(oom)).toBe(false);
    expect(codegenRefused({ ...aborted, matching: { exit: 1, log: "" } })).toBe(false);
    expect(codegenSignalled({ ...aborted, matching: { exit: 1, log: "" } })).toBe(false);
  });

  test("a codegen failure with no known signature, and a run that exits nonzero, give no answer (exit 1)", async () => {
    const quiet: Transcript = [{ call: "build", reply: { matching: { exit: 0, log: "" }, codegen: { exit: 1, log: "" }, built: false } }];
    const failed = await replay(c320, quiet).catch((e) => e);
    expect(failed).toBeInstanceOf(Failure);
    expect((failed as Failure).code).toBe(1);
    const crashed: Transcript = [transcript("c320")[0], { call: "run", reply: { exit: 139, output: null, log: "" } }];
    const ran = await replay(c320, crashed).catch((e) => e);
    expect((ran as Failure).code).toBe(1);
  });

  test("scrubLog replaces the work directory and the wrapper's pid", () => {
    expect(scrubLog("/w/x/dt: utils.sh: line 25: 2261241 Aborted", "/w/x")).toBe("<workdir>/dt: utils.sh: line 25: <pid> Aborted");
  });
});

// The matching step's 28 recorded aborts (27 cases: c712's t03 document repeats c712's DEF and
// log), each with the arm its signature names or null. Every arm's `cases` must be exactly the rows
// naming it, so an arm's comment and this table cannot drift apart.
type Abort = { case: string; build: BuildReply };
const aborts = JSON.parse(fs.readFileSync(path.join(fixtures, "matching-aborts.json"), "utf8")) as Abort[];
const caseId = (dir: string) => path.basename(dir).split("-")[0];
const defOf = (dir: string) => fs.readFileSync(path.join(native, dir, `${path.basename(dir)}.kore`), "utf8");
const abortOf = (id: string) => {
  const row = aborts.find((a) => caseId(a.case) === id);
  if (!row) throw new Error(`no recorded abort of ${id}`);
  return row;
};
const refusedArm = (def: string, build: BuildReply) => matchingRefused(binding, binding.parseKoreDefinitionNative(def), build)?.name ?? null;
const EXPECTED_ARMS: Record<string, string | null> = {
  t421: "next-or-nu", c651: "next-or-nu",
  c450: "lhs-and-of-applications", c451: "lhs-and-of-applications", c452: "lhs-and-of-applications",
  c652: "lhs-and-negated-set-variable",
  c27: "equation-non-bool-premise", c28: "equation-non-bool-premise",
  c18: "equation-non-bool-premise-on-bound-variable",
  c403: "rewrite-right-only-variable", c93: "rewrite-right-only-variable", c94: "rewrite-right-only-variable",
  c36: "priority-empty",
  c680: "rewrite-at-sort-variable",
  // Not refusals (e1's triage): the wrap (step 0a) put c707-c712's requires one \and too deep;
  // c705, c706 (\top in a left side), c10 (a bare \in conjunct), c24, c840 (an \in-bound variable
  // in the result) and c95 (\mu in an alias nothing applies) have a named identity that brings
  // them inside the backend's shapes; c341 (SortCategory.scala:61) waits on kk:t427.
  c707: null, c708: null, c709: null, c710: null, c711: null, c712: null,
  c705: null, c706: null, c10: null, c24: null, c840: null, c95: null, c341: null,
};

describe("the matching step's refusals, by signature (site and shape)", () => {
  test("every recorded abort is read as its arm or as none, and the table covers every row", () => {
    expect(aborts.map((a) => caseId(a.case)).sort()).toEqual(Object.keys(EXPECTED_ARMS).sort());
    const got = Object.fromEntries(aborts.map((a) => [caseId(a.case), refusedArm(defOf(a.case), a.build)]));
    expect(got).toEqual(EXPECTED_ARMS);
  });

  test("each arm's measured cases are exactly the rows that name it, and each row's site is its arm's", () => {
    for (const arm of MATCHING_REFUSALS) {
      expect([...arm.cases].sort()).toEqual(Object.entries(EXPECTED_ARMS).filter(([, a]) => a === arm.name).map(([c]) => c).sort());
      for (const c of arm.cases) expect(matchingAbortSite(abortOf(c).build.matching.log)).toEqual({ exception: arm.exception, frame: arm.frame });
    }
  });

  test("the site alone is no refusal: an arm's log over a DEF of the same site without the shape", () => {
    // Same site, other DEF: Generator:142 (c450's log; c706, c707), Parser:264 (c27's; c10),
    // Matrix:754 (c403's; c24, c840), ParseError (c651's; c95).
    for (const [log, def] of [["c450", "c706"], ["c450", "c707"], ["c652", "c712"], ["c27", "c10"], ["c403", "c24"], ["c403", "c840"], ["c651", "c95"]] as const) {
      expect(matchingAbortSite(abortOf(def).build.matching.log)).toEqual(matchingAbortSite(abortOf(log).build.matching.log));
      expect(refusedArm(defOf(abortOf(def).case), abortOf(log).build)).toBeNull();
    }
    // Matrix:773 (c18's log) over the wrap-fixable \in-bound cases, whose own site is Matrix:754.
    for (const def of ["c24", "c840"]) expect(refusedArm(defOf(abortOf(def).case), abortOf("c18").build)).toBeNull();
  });

  test("the shape alone is no refusal: an arm's DEF with another site's log, or with no matching abort", () => {
    for (const [def, log] of [["c450", "c27"], ["c36", "c680"], ["c680", "c36"], ["c403", "c450"], ["c27", "c18"], ["c651", "c450"]] as const) {
      expect(refusedArm(defOf(abortOf(def).case), abortOf(log).build)).toBeNull();
    }
    const c450 = abortOf("c450");
    expect(refusedArm(defOf(c450.case), { ...c450.build, matching: { ...c450.build.matching, exit: 0 } })).toBeNull();
    expect(refusedArm(defOf(c450.case), { ...c450.build, matching: { ...c450.build.matching, exit: 137 } })).toBeNull();
    expect(refusedArm(defOf(c450.case), { ...c450.build, built: true })).toBeNull();
    expect(refusedArm(defOf(c450.case), { ...c450.build, matching: { exit: 1, log: "" } })).toBeNull();
  });

  test("the site is the exception's class and the first frame in the backend's code, compared whole", () => {
    // c18: the top frame is Scala's Map, the site Matrix.scala:773; c36: the top frames are Java's.
    expect(matchingAbortSite(abortOf("c18").build.matching.log)?.frame).toBe("org.kframework.backend.llvm.matching.Matrix.$anonfun$getLeaf$17(Matrix.scala:773)");
    expect(matchingAbortSite(abortOf("c36").build.matching.log)?.frame).toBe("org.kframework.backend.llvm.matching.Parser$.rulePriority(Parser.scala:161)");
    // Another line of the same file is another site: Generator.scala:183 (c680's caller frame).
    const c450 = abortOf("c450").build;
    const moved = c450.matching.log.replace("(Generator.scala:142)", "(Generator.scala:183)");
    expect(refusedArm(defOf(abortOf("c450").case), { ...c450, matching: { exit: 1, log: moved } })).toBeNull();
  });

  test("through the leg: c450's abort is could-not-apply backend-refused under the hypothesis; c707's gives no answer", async () => {
    const leg = (dir: string, build: BuildReply) => {
      const def = defOf(dir);
      const end = Bun.TOML.parse(fs.readFileSync(path.join(native, dir, "end.toml"), "utf8")) as { module: string };
      const pgm = fs.readFileSync(path.join(native, dir, "start.kore"), "utf8");
      return runLeg({
        binding, object: binding.parseKoreDefinitionNative(def), module: end.module, pgm,
        koreK, backend: new ReplayBackend([{ call: "build", reply: build }]), form: formRewrites(binding, def, [pgm]) as Form,
      });
    };
    const c450 = abortOf("c450");
    const answer = await leg(c450.case, c450.build);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([...HYPOTHESIS]);
    expect(answer.assumes).toEqual([...ASSUMES]);
    if (answer.end === "could-not-apply") {
      expect(answer.class).toBe("backend-refused");
      expect(answer.reason.startsWith(`${BACKEND_REFUSED} llvm-kompile-matching, signature lhs-and-of-applications `)).toBe(true);
    }
    const c707 = abortOf("c707");
    const failed = await leg(c707.case, c707.build).catch((e) => e);
    expect(failed).toBeInstanceOf(Failure);
    expect((failed as Failure).code).toBe(1);
  });
});

test.skipIf(process.env.LLVM_DIRECT_LIVE !== "1")("live: c320 end to end answers final", () => {
  const request = JSON.stringify({ protocol: "kink-implementation/6", inputs: { DEF: { $text: c320.def }, PGM: { $text: c320.pgm }, MODULE: { $text: c320.module } } });
  const run = spawnSync("bun", [path.join(here, "llvm-direct.mts")], { cwd: native, input: request, encoding: "utf8" });
  expect(run.status).toBe(0);
  expect(JSON.parse(run.stdout).end).toBe("final");
}, 600000);

// The printer's syntax (printerSyntax) on c1302's text built: every symbol declaration carries its
// KORE application notation as format with the matching terminals, its other attributes kept in
// order; inj, sort-parametric, gets that notation without the sort list (a8's ruling (b)); every
// other sentence is the text built's. Read through the binding's JSON only.
test("printerSyntax gives each symbol its KORE notation as format and terminals, a sort-parametric one without its sorts (c1302)", () => {
  const dir = path.join(native, "controls", "c1302-io-t740-log-trace-unit");
  const def = fs.readFileSync(path.join(dir, "c1302-io-t740-log-trace-unit.kore"), "utf8");
  const pgm = fs.readFileSync(path.join(dir, "start.kore"), "utf8");
  const form = formRewrites(binding, def, [pgm]) as Form;
  type Sentence = { tag: string; name?: string; sortParameters?: unknown[]; argumentSorts?: unknown[]; attributes: { tag: string; name?: string; args?: { value?: string }[] }[] };
  const sentences = (text: string) =>
    (JSON.parse(binding.parseKoreDefinitionNative(text).toJson()) as { definition: { modules: { sentences: Sentence[] }[] } }).definition.modules.flatMap((m) => m.sentences);
  const built = sentences(form.text);
  const given = sentences(printerSyntax(binding, form.text));
  expect(given.length).toBe(built.length);
  const value = (s: Sentence, key: string) => s.attributes.find((a) => a.tag === "App" && a.name === key)?.args?.[0]?.value;
  let formatted = 0;
  built.forEach((b, i) => {
    const g = given[i];
    if (b.tag !== "Symbol") {
      expect(g).toEqual(b);
      return;
    }
    const n = (b.argumentSorts ?? []).length;
    const sorts = (b.sortParameters ?? []).length > 0 ? "" : "{}";
    expect(value(g, "format")).toBe(`${b.name}${sorts}(${Array.from({ length: n }, (_, k) => `%${k + 1}`).join(", ")})`);
    expect(value(g, "terminals")).toBe("1" + "01".repeat(n));
    expect(g.attributes.slice(0, -2)).toEqual(b.attributes);
    expect({ ...g, attributes: [] }).toEqual({ ...b, attributes: [] });
    formatted++;
  });
  expect(value(given.find((g) => g.tag === "Symbol" && g.name === "inj")!, "format")).toBe("inj(%1)");
  expect(formatted).toBe(10); // inj, kseq, dotk, a, b, go, c, lf, tr, tk
  // A declaration that states format and terminals keeps them: the syntax of the syntax is itself.
  expect(printerSyntax(binding, printerSyntax(binding, form.text))).toBe(printerSyntax(binding, form.text));
});

// A traced term holding a sort-parametric symbol (a8's ruling (b), 2026-12-05):
// llvm-direct.fixtures/trace-parametric/ declares w{S}(K) : KItem and rewrites go to
// c(tr(w{S}(kseq(w{S}(dotk), dotk)))), tr hooked IO.traceTerm. Recorded live (LLVM_DIRECT_RECORD,
// 2026-12-05, lane ADAPTFIX3, binding d39d2ec308, the pinned K): the build ends, and the run exits 0
// with the printed term on stderr (Lblw(kseq{}(Lblw(dotk{}()), dotk{}()))); the adapter before this format (7a8f041a4e) gave that run exit
// 134, the printer's uncaught std::out_of_range (map::at) on w. The replay reads the recorded run's
// log as the record holds it, and the answer is the text's end, c(dotk).
test("a traced term holding a sort-parametric symbol prints with the sortless format and the run ends (trace-parametric)", async () => {
  const dir = path.join(fixtures, "trace-parametric");
  const c = { def: fs.readFileSync(path.join(dir, "trace-parametric.kore"), "utf8"), pgm: fs.readFileSync(path.join(dir, "start.kore"), "utf8"), module: "TRACE-PARAMETRIC" };
  const form = formRewrites(binding, c.def, [c.pgm]) as Form;
  type Sentence = { tag: string; name?: string; attributes: { tag: string; name?: string; args?: { value?: string }[] }[] };
  const w = (JSON.parse(binding.parseKoreDefinitionNative(printerSyntax(binding, form.text)).toJson()) as { definition: { modules: { sentences: Sentence[] }[] } })
    .definition.modules.flatMap((m) => m.sentences).find((s) => s.tag === "Symbol" && s.name === "Lblw")!;
  expect(w.attributes.find((a) => a.name === "format")?.args?.[0]?.value).toBe("Lblw(%1)");
  expect(w.attributes.find((a) => a.name === "terminals")?.args?.[0]?.value).toBe("101");
  const t = transcript("trace-parametric");
  const run = t[1].reply as RunReply;
  expect(run.exit).toBe(0);
  expect(run.log.length).toBeGreaterThan(0); // the printed term (its bytes are not read here)
  const answer = await runLeg({ binding, object: binding.parseKoreDefinitionNative(c.def), module: c.module, pgm: c.pgm, koreK, backend: new ReplayBackend(t), form });
  const end = doneAnswer(binding, koreK(), binding.parseKoreDefinitionNative(c.def), { module: c.module, sort: S, start: binding.parseKoreNative(c.pgm).json }, [{ text: "Lblc{}(dotk{}())" }]).text;
  expect(sameCell(cell(answer), end)).toBe(true);
});

describe("memoized calls", () => {
  test("the session names the printer's syntax and the host's guard and stack limit, so a record made under one is never served under another", async () => {
    const sessions: string[] = [];
    const calls = { call: async (session: string) => (sessions.push(session), { exit: 0, output: null, log: "" }) } as unknown as Calls;
    const unused = () => { throw new Error("no call is made live"); };
    for (const [syntax, limits] of [
      ["s", { guard: "systemd-scope", stack: RUN_STACK_KIB }], ["s", { guard: "rlimit-as", stack: RUN_STACK_KIB }], ["s", { guard: "systemd-scope", stack: "8192" }],
      ["t", { guard: "systemd-scope", stack: RUN_STACK_KIB }],
    ] as const) {
      const memo = new MemoBackend(calls, unused, "d".repeat(64), syntax.repeat(64), limits);
      await memo.build();
      await memo.run("start");
    }
    expect(sessions[0]).toBe(sessions[1]); // build and run are one session
    expect(JSON.parse(sessions[0])).toEqual({ backend: "llvm", definition_sha256: "d".repeat(64), syntax_sha256: "s".repeat(64), guard: "systemd-scope", stack: RUN_STACK_KIB });
    expect(new Set(sessions).size).toBe(4);
  });

  // The live backend under the real guard (guarded: the systemd scope or the RLIMIT_AS fallback, and
  // `timeout`), its tools stub scripts: a matching step that exits 0, then a codegen or an interpreter
  // that exits with a status or ends itself by a signal. Each call goes through Calls with kink
  // answering `run`, so what the adapter states to kink is checked: a reply is `raw` (recorded), and a
  // call that fails states none, so kink records none.
  describe("a process the host stopped is no reply: the call fails and states none", () => {
    const made = (dir: string, name: string, body: string) => {
      const file = path.join(dir, name);
      fs.writeFileSync(file, `#!/usr/bin/env bash\n${body}\n`);
      fs.chmodSync(file, 0o755);
      return file;
    };
    // The lines the adapter states to kink while `send` is made live, and what it threw.
    const stated = async (send: () => Promise<unknown>) => {
      const said: string[] = [];
      const write = process.stdout.write;
      process.stdout.write = ((chunk: string) => (said.push(String(chunk)), true)) as typeof process.stdout.write;
      let thrown: unknown = null;
      let reply: unknown = null;
      try {
        const lines = { next: async () => JSON.stringify({ run: true }) } as unknown as Lines;
        reply = await new Calls(lines).call("session", "request", send);
      } catch (e) {
        thrown = e;
      } finally {
        process.stdout.write = write;
      }
      return { kinds: said.map((l) => Object.keys(JSON.parse(l))), reply, thrown };
    };
    const matchingOk = 'echo "matching" >&2; exit 0';
    const dying = (signal: string) => `ulimit -c 0; echo "dying" >&2; kill -${signal} $$`;

    test("codegen killed by SIGKILL or stopped at the lifetime (124) fails the build with no record; its death by SIGSEGV (139) is recorded", async () => {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "llvm-direct-host-stop-"));
      try {
        const matching = made(dir, "matching", matchingOk);
        for (const [what, body, said] of [["KILL", dying("KILL"), "died by SIGKILL (status 137)"], ["lifetime", 'echo "slow" >&2; exit 124', "outlived its lifetime"]] as const) {
          const work = path.join(dir, what);
          fs.mkdirSync(work);
          fs.writeFileSync(path.join(work, "definition.kore"), "");
          const live = new LiveBackend({ matching, kompile: made(dir, `codegen-${what}`, body) }, work);
          const asked = await stated(() => live.build());
          expect(asked.thrown).toBeInstanceOf(Failure);
          expect((asked.thrown as Failure).code).toBe(1);
          expect((asked.thrown as Failure).message).toContain(`codegen ${said}`);
          expect(asked.kinds).toEqual([["call"]]);
        }
        const work = path.join(dir, "SEGV");
        fs.mkdirSync(work);
        fs.writeFileSync(path.join(work, "definition.kore"), "");
        const live = new LiveBackend({ matching, kompile: made(dir, "codegen-SEGV", dying("SEGV")) }, work);
        const asked = await stated(() => live.build());
        expect(asked.thrown).toBeNull();
        expect(asked.reply).toMatchObject({ matching: { exit: 0 }, codegen: { exit: 139 }, built: false });
        expect(asked.kinds).toEqual([["call"], ["raw"]]);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }, 60000);

    // The runtime's printer reads <kompiled dir>/syntaxDefinition.kore and macros.kore (printer.cpp:215,
    // :227); the build directory is that kompiled dir. The leg writes syntaxDefinition.kore
    // (printerSyntax), and the build leaves it as written. The bytes here are opaque, no KORE.
    test("the build writes an empty macros.kore before codegen runs and leaves the leg's syntaxDefinition.kore as written", async () => {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "llvm-direct-kompiled-dir-"));
      try {
        const work = path.join(dir, "work");
        fs.mkdirSync(work);
        const bytes = Buffer.from([0x00, 0xff, 0x0a, 0x09, 0x41]);
        const syntax = Buffer.from([0x01, 0xfe, 0x0a]);
        fs.writeFileSync(path.join(work, "definition.kore"), bytes);
        fs.writeFileSync(path.join(work, "syntaxDefinition.kore"), syntax);
        const kompile = made(dir, "kompile", '[ -s syntaxDefinition.kore ] && [ -e macros.kore ] && [ ! -s macros.kore ] || exit 3; : > search; exit 0');
        const asked = await stated(() => new LiveBackend({ matching: made(dir, "matching", matchingOk), kompile }, work).build());
        expect(asked.thrown).toBeNull();
        expect(asked.reply).toMatchObject({ codegen: { exit: 0 }, built: true });
        expect(fs.readFileSync(path.join(work, "syntaxDefinition.kore")).equals(syntax)).toBe(true);
        expect(fs.readFileSync(path.join(work, "definition.kore")).equals(bytes)).toBe(true);
        expect(fs.readFileSync(path.join(work, "macros.kore")).length).toBe(0);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }, 60000);

    test("the interpreter killed by SIGKILL or stopped at the lifetime (124) fails the run with no record; its death by SIGSEGV (139) is recorded", async () => {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "llvm-direct-host-stop-"));
      try {
        const tools = { matching: made(dir, "matching", matchingOk), kompile: made(dir, "kompile", "exit 0") };
        for (const [what, body, said] of [["KILL", dying("KILL"), "died by SIGKILL (status 137)"], ["lifetime", "exit 124", "outlived its lifetime"]] as const) {
          const work = path.join(dir, what);
          fs.mkdirSync(work);
          made(work, "search", body);
          const asked = await stated(() => new LiveBackend(tools, work).run("start"));
          expect(asked.thrown).toBeInstanceOf(Failure);
          expect((asked.thrown as Failure).message).toContain(`run ${said}`);
          expect(asked.kinds).toEqual([["call"]]);
        }
        const work = path.join(dir, "SEGV");
        fs.mkdirSync(work);
        made(work, "search", dying("SEGV"));
        const asked = await stated(() => new LiveBackend(tools, work).run("start"));
        expect(asked.thrown).toBeNull();
        expect(asked.reply).toMatchObject({ exit: 139, output: null });
        expect(asked.kinds).toEqual([["call"], ["raw"]]);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }, 60000);

    // READ_BOUND_BYTES, here a bound of 100 bytes (the constructor's readBound): the interpreter
    // writes an end.kore of 101 bytes, then one of 100. Only sizes are judged; the bytes are no KORE.
    test("an end.kore above the adapter's read bound fails the run with no record, naming its size; one at the bound reads as before", async () => {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "llvm-direct-read-bound-"));
      try {
        const tools = { matching: made(dir, "matching", matchingOk), kompile: made(dir, "kompile", "exit 0") };
        const over = path.join(dir, "over");
        fs.mkdirSync(over);
        made(over, "search", `printf '%0101d' 0 > "$3"`);
        const asked = await stated(() => new LiveBackend(tools, over, 100).run("start"));
        expect(asked.thrown).toBeInstanceOf(Failure);
        expect((asked.thrown as Failure).code).toBe(1);
        expect((asked.thrown as Failure).message).toContain("end.kore 101 bytes exceeds the adapter's read bound 100");
        expect(asked.kinds).toEqual([["call"]]);
        const under = path.join(dir, "under");
        fs.mkdirSync(under);
        made(under, "search", `printf '%0100d' 0 > "$3"`);
        const read = await stated(() => new LiveBackend(tools, under, 100).run("start"));
        expect(read.thrown).toBeNull();
        expect(read.reply).toMatchObject({ exit: 0, output: "0".repeat(100) });
        expect(read.kinds).toEqual([["call"], ["raw"]]);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }, 60000);

    test("the host's stops are SIGHUP, SIGINT, SIGKILL and SIGTERM; the backend's own SIGABRT and SIGSEGV are not", () => {
      expect(Object.values(HOST_STOPS).sort()).toEqual(["SIGHUP", "SIGINT", "SIGKILL", "SIGTERM"]);
      for (const [status, name] of Object.entries(HOST_STOPS)) expect(Number(status) - 128).toBe(os.constants.signals[name as keyof typeof os.constants.signals]);
      for (const status of [0, 1, 124, 134, 139, 255]) expect(HOST_STOPS[status]).toBeUndefined();
    });
  });
});
