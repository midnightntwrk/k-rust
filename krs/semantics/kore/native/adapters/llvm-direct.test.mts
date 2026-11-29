// bun test adapters/llvm-direct.test.mts (in native/; LLVM_DIRECT_BINDING: the binding's .node file;
// KORE_K_KRUST_DEFINITION: krust's kcompile of kore.k, as llvm-direct.mts reads them).
//
// No LLVM tool runs here unless LLVM_DIRECT_LIVE=1. Every other test replays a transcript of
// llvm-direct.fixtures/ through runLeg, the adapter's logic over its backend:
//   c320, c7, c321        recorded live (LLVM_DIRECT_RECORD, 2026-11-29, binding 9d4a564685, LLVM
//                         backend 0.1.140) on the native controls c320-floatslice-values (kink's
//                         bisection case: Float literals and FLOAT hooks), c7-t425-disjoint (stated
//                         facts and two function equations) and c321-floatslice-t143-abs-zero
//                         (Float finals at both zeros);
//   codegen-refused       hand-written from kink's bisection log on c320's text with its facts left
//                         unmarked (v1: an uncaught std::out_of_range from llvm-kompile, exit 134),
//                         its pid scrubbed as scrubLog does.
// Each control's text, start and end are read from controls/ (TOML structure only for end.toml's
// `module` and `finals`); every term is read, printed and compared by the binding.
//
// The live test, LLVM_DIRECT_LIVE=1 with K_KOMPILE set to the pinned kompile, runs the adapter end
// to end on c320 (one codegen and one run, a few seconds, well under 1 GB).
import { describe, expect, test } from "bun:test";
import { createRequire } from "node:module";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { doneAnswer, type KoreKDefinition } from "./finals-answer.mts";
import {
  ADAPTER_REFUSED, ASSUMES, BACKEND_INTERNAL_ERROR, BACKEND_REFUSED, codegenRefused, Failure, formMetrics, formRewrites,
  HYPOTHESIS, ReplayBackend, runCrashed, runLeg, runSignalled, RUN_STACK_KIB, scrubLog, SKIP_ATTRIBUTE, START_READING,
  type Answer, type Binding, type BuildReply, type Form, type RunReply, type Transcript,
} from "./llvm-direct.mts";

const here = path.dirname(fileURLToPath(import.meta.url));
const native = path.resolve(here, "..");
const fixtures = path.join(here, "llvm-direct.fixtures");
const bindingPath = process.env.LLVM_DIRECT_BINDING;
const krust = process.env.KORE_K_KRUST_DEFINITION;
if (!bindingPath || !krust) throw new Error("set LLVM_DIRECT_BINDING and KORE_K_KRUST_DEFINITION (see the header)");
const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding & {
  parseKastNative(source: string): { text: string; json: string };
};
let koreKCache: KoreKDefinition | undefined;
const koreK = () => (koreKCache ??= binding.openRunnableDefinitionNative(krust));
const transcript = (name: string) => JSON.parse(fs.readFileSync(path.join(fixtures, `${name}.transcript.json`), "utf8")) as Transcript;

const control = (id: string) => {
  const dir = path.join(native, "controls", id);
  const end = Bun.TOML.parse(fs.readFileSync(path.join(dir, "end.toml"), "utf8")) as { module: string; end: { finals: string[] }[] };
  return { def: fs.readFileSync(path.join(dir, `${id}.kore`), "utf8"), pgm: fs.readFileSync(path.join(dir, "start.kore"), "utf8"), module: end.module, finals: end.end[0].finals };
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
  doneAnswer(binding, koreK(), binding.parseKoreDefinitionNative(c.def), { module: c.module, sort: S }, c.finals.map((text) => ({ text }))).text;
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
    expect(answer.metrics?.["llvm-stated-facts-skipped"]).toBe(3);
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

  test("acceptance is never the matching step's exit status: codegen built the interpreter", async () => {
    const t = transcript("c320");
    (t[0].reply as BuildReply).matching = { exit: 1, log: "a matching failure" };
    expect((await replay(c320, t)).end).toBe("final");
  });
});

describe("step 0: the text's form", () => {
  test("c320: the prelude's four sentences, the three stated facts skipped with non-executable, the rewrite not", () => {
    const form = formRewrites(binding, c320.def, [c320.pgm]) as Form;
    expect(form.prelude.map((s) => [s.sentence, s.kind, s.name])).toEqual([[0, "sort", "SortK"], [1, "sort", "SortKItem"], [2, "symbol", "inj"], [3, "axiom", null]]);
    expect(form.skipped.map((s) => [s.sentence, s.fact.form, s.fact.symbols, s.already])).toEqual([
      [15, "one-value", ["Lblgo"], false], [16, "one-value", ["Lblc"], false], [17, "apart", ["Lblgo", "Lblc"], false],
    ]);
    expect(form.unmarked).toEqual([]);
    const json = JSON.parse(binding.parseKoreDefinitionNative(form.text).toJson());
    const sentences = json.definition.modules[0].sentences as { tag: string; attributes: { name?: string }[] }[];
    const marked = sentences.flatMap((s, i) => (s.attributes.some((a) => a.name === SKIP_ATTRIBUTE) ? [i] : []));
    expect(marked).toEqual([15, 16, 17]);
    // The text run declares the prelude's sentences now, each identical to the prelude's own, so a
    // second pass reuses all four and writes nothing.
    const again = formRewrites(binding, form.text, [c320.pgm]) as Form;
    expect("end" in again).toBe(false);
    expect(again.prelude.map((s) => [s.sentence, s.kind, s.name])).toEqual([[0, "reused", "SortK"], [1, "reused", "SortKItem"], [2, "reused", "inj"], [3, "reused", null]]);
    expect(formMetrics(again)["llvm-prelude-sentences-added"]).toBe(0);
    expect(formMetrics(again)["llvm-prelude-sentences-reused"]).toBe(4);
    expect(again.text).toBe(form.text);
  });

  test("c7: ten facts skipped, the two equations left for the backend", () => {
    const form = formRewrites(binding, c7.def, [c7.pgm]) as Form;
    expect(form.skipped.length).toBe(10);
    expect(form.unmarked.map((a) => [a.sentence, a.fact, a.erratum, a.silence])).toEqual([[20, null, null, null], [21, null, null, null]]);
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

describe("codegen's refusal and no answer", () => {
  test("codegen's crash on the text (bisection v1) is could-not-apply backend-refused, under the hypothesis", async () => {
    const t = transcript("codegen-refused");
    expect(codegenRefused(t[0].reply as BuildReply)).toBe(true);
    const answer = await replay(c320, t);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([...HYPOTHESIS]);
    expect(answer.assumes).toEqual([...ASSUMES]);
    if (answer.end === "could-not-apply") expect(answer.reason.startsWith(`${BACKEND_REFUSED} llvm-kompile: `)).toBe(true);
  });

  test("the interpreter's death with the runtime's report of an uncaught exception is could-not-apply backend-internal-error; bad_alloc or a bare status gives no answer", async () => {
    // Hand-written in the C++ runtime's form of the report; no run of this corpus has shown one yet.
    const report = "terminate called after throwing an instance of 'std::invalid_argument'\n  what():  Division by zero\n";
    const reply = { exit: 134, output: null, log: report };
    expect(runCrashed(reply)).toBe(true);
    const answer = await replay(c320, [transcript("c320")[0], { call: "run", reply }]);
    expect(answer.end).toBe("could-not-apply");
    expect(answer.readings).toEqual([...HYPOTHESIS, START_READING]);
    if (answer.end === "could-not-apply") expect(answer.reason.startsWith(`${BACKEND_INTERNAL_ERROR} `)).toBe(true);
    expect(runCrashed({ ...reply, log: report.replace("std::invalid_argument", "std::bad_alloc") })).toBe(false);
    expect(runCrashed({ ...reply, exit: 139, log: "" })).toBe(false);
    expect(runCrashed({ ...reply, exit: 0 })).toBe(false);
  });

  test("a built interpreter's death by SIGABRT or SIGSEGV under the scope's guard with the 1 GiB stack limit is backend-internal-error; under other limits no answer", async () => {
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
      expect(answer.class).toBe("backend-internal-error");
      expect(answer.reason.startsWith(`${BACKEND_INTERNAL_ERROR} the search interpreter, built by codegen, died on the start by SIGSEGV (exit 139)`)).toBe(true);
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

  test("the linker's report of an undefined hook function after matching exited 0 is backend-refused (c751-c758); a matching step that exited nonzero is no refusal", async () => {
    // c751's codegen log (2026-11-29), its mktemp object name scrubbed.
    const log = scrubLog("ld.lld: error: undefined symbol: hook_BYTES_decodeBytes\n>>> referenced by tmp.Tfr46DsIJM.o:(apply_rule_5)\nclang++: error: linker command failed with exit code 1 (use -v to see invocation)\n", "/w");
    expect(log).toContain("tmp.<random>.o");
    const build: BuildReply = { matching: { exit: 0, log: "" }, codegen: { exit: 1, log }, built: false };
    expect(codegenRefused(build)).toBe(true);
    const answer = await replay(c320, [{ call: "build", reply: build }]);
    expect(answer.end === "could-not-apply" && answer.class).toBe("backend-refused");
    // The 28 matching aborts (llvm-kompile-matching exits 1) stay no answer, whatever the log.
    expect(codegenRefused({ ...build, matching: { exit: 1, log: "Exception in thread \"main\" scala.MatchError" } })).toBe(false);
    expect(codegenRefused({ ...build, codegen: { exit: 1, log: "clang++: error: linker command failed with exit code 1" } })).toBe(false);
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
    // c320's run, with PGM read as written and every final given t412's violation (FinalUnread);
    // DEF's validity is t412's (invalid) or c320's own (valid).
    const valid = binding.parseKoreDefinitionNative(c320.def);
    let calls = 0;
    const stub = (validity: () => string | null) => ({
      patternViolation: (m: string, j: string, s?: string) => (calls++ === 0 ? valid.patternViolation(m, j, s) : JSON.stringify({ sort: null, violation: { condition: "ArgumentSort" } })),
      normalizeEnd: (s: string, f: string[]) => valid.normalizeEnd(s, f),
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

  test("no refusal where the log names std::bad_alloc (the host's memory) or the matching step did not end", () => {
    const refused = transcript("codegen-refused")[0].reply as BuildReply;
    const oom = { ...refused, codegen: { exit: 134, log: refused.codegen.log.replace("std::out_of_range", "std::bad_alloc") } };
    expect(codegenRefused(oom)).toBe(false);
    expect(codegenRefused({ ...refused, matching: { exit: 1, log: "" } })).toBe(false);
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

test.skipIf(process.env.LLVM_DIRECT_LIVE !== "1")("live: c320 end to end answers final", () => {
  const request = JSON.stringify({ protocol: "kink-implementation/6", inputs: { DEF: { $text: c320.def }, PGM: { $text: c320.pgm }, MODULE: { $text: c320.module } } });
  const run = spawnSync("bun", [path.join(here, "llvm-direct.mts")], { cwd: native, input: request, encoding: "utf8" });
  expect(run.status).toBe(0);
  expect(JSON.parse(run.stdout).end).toBe("final");
}, 600000);
