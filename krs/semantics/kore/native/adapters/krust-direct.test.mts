// bun test adapters/krust-direct.test.mts (in native/; KRUST_DIRECT_BINDING: the binding's .node
// file; KORE_K_KRUST_DEFINITION: krust's kcompile of kore.k, as krust-direct.mts reads them).
//
// Each test runs the adapter itself, `bun adapters/krust-direct.mts default 100` (FLOW.toml's
// mode and DEPTH, without the capped wrapper, which needs a user manager), on a request built from
// a case document: each input of its [inputs] as `{"$text": ..}`, a `$file` read from beside the
// document and passed through unread. The control is c75-dd-t03-applied-blocks: its strict document
// (READINGS readings{}()) is run by krust, and its end compared with the document's by the binding
// (kastFirstDifferenceNative); its two hypothesis documents (kore-k.<entry>.<reading>.toml), which
// name a reading of kk:t03-applied-rule-blocks each, are answered could-not-apply, adapter-refused,
// before krust runs (the adapter's header, "Hypotheses"). No KORE or K is read, composed or
// compared here as text.
import { describe, expect, test } from "bun:test";
import { createRequire } from "node:module";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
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
const HYPOTHESES = [
  ["kore-k.t03-applied-rule-blocks.applied-blocks.toml", "kk:t03-applied-rule-blocks#applied-blocks"],
  ["kore-k.t03-applied-rule-blocks.undefined-rhs-does-not-block.toml", "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"],
] as const;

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

function run(inputs: Record<string, { $text: string }>): { status: number | null; answer: any; stderr: string } {
  const ran = spawnSync("bun", ["adapters/krust-direct.mts", "default", "100"], {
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

describe("c75: a hypothesis document is refused, never given the default answer", () => {
  for (const [name, id] of HYPOTHESES) {
    test(name, () => {
      const { status, answer, stderr } = run(inputsOf(readDocument(name)));
      expect(stderr).toBe("");
      expect(status).toBe(0);
      expect(answer.end).toBe("could-not-apply");
      expect(answer.class).toBe("adapter-refused");
      expect(answer.reason.startsWith("adapter-refused:")).toBe(true);
      expect(answer.reason).toContain(id);
      expect(answer.readings).toEqual([]);
      expect(answer.cells).toBeUndefined();
      expect(answer.picks).toBeUndefined();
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
