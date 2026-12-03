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

// krust's could-not-apply record (the adapter's header, could-not-apply(P)). The binding answers
// so only to named readings, which the adapter never passes, so these tests give the adapter a
// binding whose krustDirectAnswerNative returns the record under test (KRUST_DIRECT_TEST_RECORD),
// every other export the real binding's: a CommonJS wrapper the adapter loads as
// KRUST_DIRECT_BINDING. The request is c75's strict document (READINGS readings{}()), so no
// hypothesis is asked. One point is named under `parameter`, several under `parameters`, and the
// answer is could-not-apply, backend-refused, naming every point; a record with both keys, with
// neither, or with a `parameters` of fewer than two names is refused (exit 1).
describe("krust's could-not-apply record names its points under exactly one key", () => {
  const wrapperDir = fs.mkdtempSync(path.join(os.tmpdir(), "krust-direct-test-"));
  const wrapper = path.join(wrapperDir, "binding.cjs");
  fs.writeFileSync(
    wrapper,
    `const real = require(${JSON.stringify(path.resolve(bindingPath))});\n` +
      `module.exports = new Proxy(real, { get: (target, key) => key === "krustDirectAnswerNative" ? () => process.env.KRUST_DIRECT_TEST_RECORD : target[key] });\n`,
  );
  const [P, Q] = ["rule-blocks-with-undefined-result", "constructor-attribute-meaning"];
  const record = (members: Record<string, unknown>) =>
    JSON.stringify({ answer: "could-not-apply", cause: "krust cannot apply the hypothesis", readings: [], picks: [], ...members });
  const runWith = (recordJson: string) => {
    const ran = spawnSync("bun", ["adapters/krust-direct.mts", "default", "100"], {
      cwd: native,
      input: JSON.stringify({ protocol: "kink-implementation/6", inputs: inputsOf(readDocument(STRICT)) }),
      encoding: "utf8",
      env: { ...process.env, KRUST_DIRECT_BINDING: wrapper, KRUST_DIRECT_TEST_RECORD: recordJson },
    });
    return { status: ran.status, answer: ran.status === 0 ? JSON.parse(ran.stdout) : null, stderr: ran.stderr };
  };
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
