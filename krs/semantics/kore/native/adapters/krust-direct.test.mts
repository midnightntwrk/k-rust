// bun test adapters/krust-direct.test.mts (in native/; KRUST_DIRECT_BINDING: the binding's .node
// file; KORE_K_KRUST_DEFINITION: krust's kcompile of kore.k, as krust-direct.mts reads them).
//
// Each test runs the adapter itself, `bun adapters/krust-direct.mts default 100` (FLOW.toml's
// mode and DEPTH, without the capped wrapper, which needs a user manager), on a request built from
// a case document: each input of its [inputs] as `{"$text": ..}`, a `$file` read from beside the
// document and passed through unread. The control is c75-dd-t03-applied-blocks: its strict document
// (READINGS readings{}()) is run by krust, and its end compared with the document's by the binding
// (kastFirstDifferenceNative); its two hypothesis documents (kore-k.<entry>.<reading>.toml) name a
// reading of kk:t03-applied-rule-blocks each (the adapter's header, "Hypotheses"): applied-blocks,
// which the default run's record lists, is answered by the default run, the strict document's
// answer, and its end is its own document's; undefined-rhs-does-not-block, which the record does not
// list, is could-not-apply, adapter-refused, stating the default run's readings; and `strict` mode
// refuses either before krust runs, with `readings: []`. krust's own could-not-apply record, which
// the binding gives only under named readings, is given to the adapter by a wrapper binding (the
// last describe block).
// No KORE or K is read, composed or compared here as text.
import { describe, expect, test } from "bun:test";
import { createRequire } from "node:module";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const native = path.resolve(here, "..");
const bindingPath = process.env.KRUST_DIRECT_BINDING;
if (!bindingPath || !process.env.KORE_K_KRUST_DEFINITION) {
  throw new Error("set KRUST_DIRECT_BINDING and KORE_K_KRUST_DEFINITION (see the header)");
}
const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as {
  parseKastNative(source: string): { text: string; json: string };
  kastFirstDifferenceNative(left: string, right: string): number[] | null;
  krustNomodelTermNative(entries: string[]): string;
  printKastNative(kast: string): string;
};

const C75 = path.join(native, "controls/c75-dd-t03-applied-blocks");
const STRICT = "kore-k.toml";
const APPLIED = ["kore-k.t03-applied-rule-blocks.applied-blocks.toml", "kk:t03-applied-rule-blocks#applied-blocks"] as const;
const NOT_BLOCK = ["kore-k.t03-applied-rule-blocks.undefined-rhs-does-not-block.toml", "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"] as const;
const HYPOTHESES = [APPLIED, NOT_BLOCK] as const;

type Document = { inputs: Record<string, string | { $file: string }>; expect: { ends: { cells: { answer: string } }[] } };
const readDocument = (name: string) => Bun.TOML.parse(fs.readFileSync(path.join(C75, name), "utf8")) as Document;

// The request kink sends for a document: each input as `{"$text": ..}`.
function inputsOf(document: Document): Record<string, { $text: string }> {
  return Object.fromEntries(
    Object.entries(document.inputs).map(([name, value]) => [
      name,
      { $text: typeof value === "string" ? value : fs.readFileSync(path.join(C75, value.$file), "utf8") },
    ]),
  );
}

function run(inputs: Record<string, { $text: string }>, mode = "default"): { status: number | null; answer: any; stderr: string } {
  const ran = spawnSync("bun", ["adapters/krust-direct.mts", mode, "100"], {
    cwd: native,
    input: JSON.stringify({ protocol: "kink-implementation/6", inputs }),
    encoding: "utf8",
  });
  return { status: ran.status, answer: ran.status === 0 ? JSON.parse(ran.stdout) : null, stderr: ran.stderr };
}

const same = (left: string, right: string) =>
  binding.kastFirstDifferenceNative(binding.parseKastNative(left).json, binding.parseKastNative(right).json) === null;

describe("c75: the strict document is run by krust", () => {
  test("its end is the document's", () => {
    const document = readDocument(STRICT);
    const { status, answer, stderr } = run(inputsOf(document));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    expect(answer.end).toBe("final");
    expect(Array.isArray(answer.readings)).toBe(true);
    expect(document.expect.ends.some((end) => same(answer.cells.answer, end.cells.answer))).toBe(true);
  });
});

// `ran`: the default run's answer where the adapter ran krust, whose `readings` and `picks` the
// refusal states (the adapter's header, "Hypotheses"); absent where nothing ran.
function expectRefused(answer: any, id: string, ran?: any) {
  expect(answer.end).toBe("could-not-apply");
  expect(answer.class).toBe("adapter-refused");
  expect(answer.reason.startsWith("adapter-refused:")).toBe(true);
  expect(answer.reason).toContain(id);
  expect(answer.readings).toEqual(ran ? ran.readings : []);
  expect(answer.cells).toBeUndefined();
  expect(answer.picks).toEqual(ran ? ran.picks : undefined);
}

describe("c75: a hypothesis the default run's record lists is accepted", () => {
  test(APPLIED[0], () => {
    const document = readDocument(APPLIED[0]);
    const { status, answer, stderr } = run(inputsOf(document));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    expect(answer.end).toBe("final");
    expect(answer.readings).toContain(APPLIED[1]);
    // The default run's answer: the strict document's (readings{}()) in the same mode.
    const plain = run(inputsOf(readDocument(STRICT)));
    expect(plain.status).toBe(0);
    expect(answer).toEqual(plain.answer);
    expect(document.expect.ends.some((end) => same(answer.cells.answer, end.cells.answer))).toBe(true);
  });
});

describe("c75: a hypothesis the default run's record does not list is refused", () => {
  test(NOT_BLOCK[0], () => {
    const { status, answer, stderr } = run(inputsOf(readDocument(NOT_BLOCK[0])));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    // The refusal states the readings the default run took, the strict document's run's, which
    // lists applied-blocks: refusing the hypothesis does not unmake them.
    const plain = run(inputsOf(readDocument(STRICT)));
    expect(plain.status).toBe(0);
    expect(plain.answer.readings).toContain(APPLIED[1]);
    expectRefused(answer, NOT_BLOCK[1], plain.answer);
  });
});

describe("c75: a strict request naming hypotheses is refused", () => {
  for (const [name, id] of HYPOTHESES) {
    test(name, () => {
      const { status, answer, stderr } = run(inputsOf(readDocument(name)), "strict");
      expect(stderr).toBe("");
      expect(status).toBe(0);
      expectRefused(answer, id);
    });
  }
});

describe("a malformed READINGS is a malformed request", () => {
  test("READINGS absent: exit 2", () => {
    const { READINGS: _, ...inputs } = inputsOf(readDocument(STRICT));
    const { status, stderr } = run(inputs);
    expect(status).toBe(2);
    expect(stderr).toContain("READINGS");
  });

  test("READINGS of another head (the start's pattern): exit 2", () => {
    const inputs = inputsOf(readDocument(STRICT));
    const { status, stderr } = run({ ...inputs, READINGS: inputs.PGM });
    expect(status).toBe(2);
    expect(stderr).toContain("READINGS");
  });
});

// The adapter run on c75's strict document (READINGS readings{}(), so no hypothesis is asked) with a
// binding whose krustDirectAnswerNative returns the record under test (KRUST_DIRECT_TEST_RECORD),
// every other export the real binding's: a CommonJS wrapper the adapter loads as
// KRUST_DIRECT_BINDING. The record is the adapter's input as krust gives it; the adapter routes it.
const wrapperDir = fs.mkdtempSync(path.join(os.tmpdir(), "krust-direct-test-"));
const wrapper = path.join(wrapperDir, "binding.cjs");
fs.writeFileSync(
  wrapper,
  `const real = require(${JSON.stringify(path.resolve(bindingPath))});\n` +
    `module.exports = new Proxy(real, { get: (target, key) => key === "krustDirectAnswerNative" ? () => process.env.KRUST_DIRECT_TEST_RECORD : target[key] });\n`,
);
function runWith(recordJson: string): { status: number | null; answer: any; stderr: string } {
  const ran = spawnSync("bun", ["adapters/krust-direct.mts", "default", "100"], {
    cwd: native,
    input: JSON.stringify({ protocol: "kink-implementation/6", inputs: inputsOf(readDocument(STRICT)) }),
    encoding: "utf8",
    env: { ...process.env, KRUST_DIRECT_BINDING: wrapper, KRUST_DIRECT_TEST_RECORD: recordJson },
  });
  return { status: ran.status, answer: ran.status === 0 ? JSON.parse(ran.stdout) : null, stderr: ran.stderr };
}

// krust's could-not-apply record (the adapter's header, could-not-apply(P)). The binding answers
// so only to named readings, which the adapter never passes, so these tests give the adapter the
// record through the wrapper binding (runWith). One point is named under `parameter`, several under `parameters`, and the
// answer is could-not-apply, backend-refused, naming every point; a record with both keys, with
// neither, or with a `parameters` of fewer than two names is refused (exit 1).
describe("krust's could-not-apply record names its points under exactly one key", () => {
  const [P, Q] = ["rule-blocks-with-undefined-result", "constructor-attribute-meaning"];
  const record = (members: Record<string, unknown>) =>
    JSON.stringify({ answer: "could-not-apply", cause: "krust cannot apply the hypothesis", readings: [], picks: [], ...members });
  const expectBackendRefused = (answer: any, at: string) => {
    expect(answer.end).toBe("could-not-apply");
    expect(answer.class).toBe("backend-refused");
    expect(answer.reason).toBe(`backend-refused: at ${at}: krust cannot apply the hypothesis`);
    expect(answer.readings).toEqual([]);
    expect(answer.picks).toBeUndefined();
    expect(answer.cells).toBeUndefined();
  };

  test("one point, under `parameter`", () => {
    const { status, answer, stderr } = runWith(record({ parameter: P }));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    expectBackendRefused(answer, P);
  });

  test("several points, under `parameters`, all named, together", () => {
    const { status, answer, stderr } = runWith(record({ parameters: [P, Q] }));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    expectBackendRefused(answer, `${P}, ${Q} together`);
  });

  for (const [name, members, says] of [
    ["both keys", { parameter: P, parameters: [P, Q] }, "both"],
    ["neither key", {}, "neither"],
    ["`parameters` of one name", { parameters: [P] }, "at least two"],
    ["`parameters` naming a point twice", { parameters: [P, P] }, "twice"],
  ] as const) {
    test(`${name}: exit 1`, () => {
      const { status, stderr } = runWith(record(members));
      expect(status).toBe(1);
      expect(stderr).toContain(says);
    });
  }
});

// The whole text's answer (crates/k-rust-napi/README.md, `backend.textAnswer`, and its keep rule),
// as it reaches this adapter: krustDirectAnswerNative's record already carries it
// (k_rust::direct_answer::direct_record_under, the whole-text step), so the adapter applies it by
// routing the record, never by a second reading of the text. Its four cases, each given as the
// record krust gives for it:
//   none        the run's answer stands: c75's own run above (its text states no sentence that
//               could leave it no model), whose finals are the document's end;
//   noModel     a record `nomodel` whose reasons are the entries of the sentences decided false
//               (divz and ens of the binding's text_answer test: kk:t190-eq-ens-total), answered
//               nomodel(S) built by the binding over those ids, with the record's `readings` (and
//               `picks`, where it lists any), as every answer of the run states them (the
//               adapter's header, "Readings").
//               A decided no model may rest on a default reading the run took, where strict mode
//               stops open at that point; an answer that dropped the reading would read as decided
//               under no hypothesis, an end strict mode does not reach. So a record with readings
//               is answered with them, and one without (the decided no model rests on none) with
//               `readings: []`;
//   refused     a record `unsupported` with the ticket of the undecided sentence's form, answered
//               answerUnsupported with that reason, the record's cause as `message`;
//   refused, overridden by the run's decided no model (a ground total or equation-tie record
//               among the run's contradicted claims): the record is `nomodel` of the union of the
//               run's entries and the text's, never the refusal, and the adapter answers nomodel of
//               every entry.
// A record's reason `text` is the K String token the binding builds; the adapter passes it through
// unread, so here it is an opaque string compared as such, and each nomodel cell is compared with
// the binding's own nomodel term over the same ids, by the binding.
describe("the whole text's answer, carried by krust's record, is routed as the record states it", () => {
  const TOTAL = "kk:t190-eq-ens-total";
  const OWISE_TIE = "kk:t210-eq-several-owise";
  const reason = (value: string) => ({ value, kast: `opaque-kast-${value}`, text: `opaque-text-${value}` });
  const nomodelCell = (entries: string[]) => binding.printKastNative(binding.krustNomodelTermNative(entries));

  test("noModel resting on no reading: nomodel of the decided-false sentences' entry ids, readings []", () => {
    const { status, answer, stderr } = runWith(JSON.stringify({
      answer: "nomodel", reasons: [reason(TOTAL)], cause: "no model (kk:t190-eq-ens-total)", readings: [], picks: [],
    }));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    expect(answer.end).toBe("final");
    expect(answer.refused).toBeUndefined();
    expect(answer.readings).toEqual([]);
    expect(answer.picks).toBeUndefined();
    expect(same(answer.cells.answer, nomodelCell([TOTAL]))).toBe(true);
  });

  // A record whose no model rests on the default reading the run took, in the shape e1 states for
  // c5101's default record (nomodel of t401 and t836 under kk:t400-ctor-functional#one-value, strict
  // mode stopping open), pending e1's krust-side pin, which this test should read once it lands.
  // It is a stated shape, not one observed: binding a9f8eb9fb8 answers c5101 nomodel of t400, t401
  // and t836 with no readings in both modes (a no model under each of t400's readings).
  test("noModel resting on a default reading: nomodel of the record's entries, with its readings", () => {
    const INJ = "kk:t401-inj-ctor-distinct";
    const NO_DENOTATION = "kk:t836-written-facts-no-denotation";
    const ONE_VALUE = "kk:t400-ctor-functional#one-value";
    const { status, answer, stderr } = runWith(JSON.stringify({
      answer: "nomodel", reasons: [reason(INJ), reason(NO_DENOTATION)], cause: "no model (t401, t836)", readings: [ONE_VALUE], picks: [],
    }));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    expect(answer.end).toBe("final");
    expect(answer.refused).toBeUndefined();
    expect(answer.readings).toEqual([ONE_VALUE]);
    expect(answer.picks).toBeUndefined();
    expect(same(answer.cells.answer, nomodelCell([INJ, NO_DENOTATION]))).toBe(true);
  });

  test("refused: the undecided sentence's ticket, answerUnsupported, the cause as message", () => {
    const cause = "the text states a sentence of its own that could leave it no model and that krust does not decide";
    const ticket = reason("KK-KRUST-L3-UNDECIDED");
    const { status, answer, stderr } = runWith(JSON.stringify({
      answer: "unsupported", reason: ticket, cause, readings: [], picks: [],
    }));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    expect(answer).toEqual({ end: "rejected", message: cause, refused: { end: "answerUnsupported", reason: ticket.text }, readings: [] });
  });

  test("refused, overridden by the run's decided no model: nomodel of the run's and the text's entries", () => {
    const { status, answer, stderr } = runWith(JSON.stringify({
      answer: "nomodel", reasons: [reason(TOTAL), reason(OWISE_TIE)], cause: "run's tie; text's sentence", readings: [], picks: [],
    }));
    expect(stderr).toBe("");
    expect(status).toBe(0);
    expect(answer.end).toBe("final");
    expect(answer.refused).toBeUndefined();
    expect(same(answer.cells.answer, nomodelCell([TOTAL, OWISE_TIE]))).toBe(true);
    // Both entries, not the text's alone: the run's no model joins the decided one.
    expect(same(answer.cells.answer, nomodelCell([TOTAL]))).toBe(false);
  });

  test("a nomodel record with no reasons is refused (exit 1): the answer names its entries", () => {
    const { status, stderr } = runWith(JSON.stringify({ answer: "nomodel", reasons: [], cause: "none named", readings: [], picks: [] }));
    expect(status).toBe(1);
    expect(stderr).toContain("nomodel record names no reasons");
  });
});
