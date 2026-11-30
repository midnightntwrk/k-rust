// bun test adapters/float-spelling-drift.test.mts (in native/; KORE_K_BINDING: the binding's .node file).
//
// The drift check between kore.k's spelling of a Float and the binding's (a8's ruling (d)): the
// Haskell and LLVM legs now write each Float of an end through the binding's koreKFloatText
// spelling (normalizeEndKoreSpelling, normalizeLlvmEndKoreSpelling), so the binding's spelling must
// stay kore.k's. kore.k's own spelling is what the controls' end.toml finals state: each was
// written as kore.k's answer (README.md, "Controls"). For every control whose text declares a sort
// hooked FLOAT.Float, every Float \dv at such a sort in its strict end's finals is read by the
// binding (parseKoreNative), and its literal is given to koreKFloatText:
//   - a finite value: kore.k's written text must be the binding's spelling of it, and the binding's
//     respelling of the final (normalizeLlvmEndKoreSpelling) must change nothing;
//   - NaN and infinity are NOT checked against kore.k: the binding keeps them as written and kore.k's
//     writer leaves them open (their tickets); the test names each;
//   - a past-range literal (above-range): since KDFLOATCANON kore.k writes it in its one spelling,
//     the rational's exact decimal and pNxM (rule t90-out-of-range-canonical-spelling); until the
//     binding's writer gives that spelling (e1), its refusal is accepted here, never another spelling;
//   - unreadable: a failure.
// c322-floatslice-literal-tie differs by design: at a literal midway between two values the binding
// rounds to even, where kore.k gives no value and answers KK-WAVE0-S2-FLOAT-ROUND (ticket
// krust-float-reader-kore-k-differences); the test asserts that divergence.
// Literals are read from the binding's KORE JSON only; no KORE text is composed or compared here.
import { describe, expect, test } from "bun:test";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const native = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const bindingPath = process.env.KORE_K_BINDING;
if (!bindingPath) throw new Error("set KORE_K_BINDING (see the header)");
const b = createRequire(import.meta.url)(path.resolve(bindingPath)) as {
  parseKoreNative(text: string): { json: string };
  parseKoreDefinitionNative(text: string): { toJson(): string };
  koreKFloatTextNative(literal: string): string;
  normalizeLlvmEndKoreSpellingNative(definitionText: string, endText: string): string;
};

type Json = any;
type FloatText = { text: string } | { refused: "nan" | "infinity" | "above-range" | "unreadable"; reason: string };
const floatText = (literal: string) => JSON.parse(b.koreKFloatTextNative(literal)) as FloatText;

// The sorts a text declares with hook{}("FLOAT.Float"), from the binding's definition JSON.
function floatSorts(def: string): Set<string> {
  const j = JSON.parse(b.parseKoreDefinitionNative(def).toJson());
  const sorts = new Set<string>();
  for (const m of j.definition.modules) for (const s of m.sentences) {
    if (s.tag === "Sort" && (s.attributes ?? []).some((a: Json) => a.tag === "App" && a.name === "hook" && a.args?.[0]?.value === "FLOAT.Float")) sorts.add(s.name);
  }
  return sorts;
}
// Every \dv at one of `sorts` in a KORE JSON term, as `{sort, value}` (value: the literal's string).
function floatDvs(t: Json, sorts: Set<string>, acc: { sort: string; value: string }[] = []) {
  if (Array.isArray(t)) t.forEach((x) => floatDvs(x, sorts, acc));
  else if (t && typeof t === "object") {
    if (t.tag === "DV" && t.sort?.tag === "SortApp" && sorts.has(t.sort.name)) acc.push({ sort: t.sort.name, value: t.value });
    for (const v of Object.values(t)) if (v && typeof v === "object") floatDvs(v, sorts, acc);
  }
  return acc;
}

const controls = fs.readdirSync(path.join(native, "controls")).sort().flatMap((id) => {
  const dir = path.join(native, "controls", id);
  const file = path.join(dir, `${id}.kore`);
  if (!fs.existsSync(file)) return [];
  const def = fs.readFileSync(file, "utf8");
  const sorts = floatSorts(def);
  if (sorts.size === 0) return [];
  const end = Bun.TOML.parse(fs.readFileSync(path.join(dir, "end.toml"), "utf8")) as { end: { finals?: string[]; unsupported?: string }[] };
  return [{ id, def, sorts, end: end.end[0] }];
});

describe("kore.k's Float spelling and the binding's", () => {
  const checked: string[] = [];
  const notChecked: string[] = [];
  const pastRange: string[] = [];
  for (const c of controls) {
    for (const [i, final] of (c.end.finals ?? []).entries()) {
      const dvs = floatDvs(JSON.parse(b.parseKoreNative(final).json), c.sorts);
      if (dvs.length === 0) continue;
      test(`${c.id} final ${i}: each finite Float is written in the binding's spelling of kore.k`, () => {
        let allFinite = true;
        for (const dv of dvs) {
          const r = floatText(dv.value);
          if ("text" in r) {
            expect(r.text).toBe(dv.value);
            checked.push(`${c.id}:${dv.value}`);
            continue;
          }
          allFinite = false;
          expect(r.refused).not.toBe("unreadable");
          if (r.refused === "above-range") pastRange.push(`${c.id}:${dv.value}`);
          else notChecked.push(`${c.id}:${dv.value} (${r.refused})`);
        }
        if (allFinite) expect(JSON.parse(b.normalizeLlvmEndKoreSpellingNative(c.def, final)).floats).toEqual([]);
      });
    }
  }

  test("the corpus has finite Floats to check, and names the ones it does not check", () => {
    expect(checked.length).toBeGreaterThan(20);
    // NaN and infinity: not checked against kore.k (kept as written; kore.k leaves them open).
    expect(notChecked.every((s) => s.endsWith("(nan)") || s.endsWith("(infinity)"))).toBe(true);
    expect(notChecked.length).toBeGreaterThan(0);
    // Past-range literals in an end hold kore.k's one spelling (KDFLOATCANON): the binding either
    // refuses it (above-range) or spells it as itself (checked above). No refusal is required: the
    // test's job is agreement, which a binding that spells them meets or fails.
    console.log(`float drift: ${checked.length} finite checked; not checked against kore.k (NaN, infinity): ${notChecked.join(", ")}; past-range kept as written: ${pastRange.join(", ")}`);
  });

  // Past-range source literals and kore.k's spelling of each (KDFLOATCANON, rule
  // t90-out-of-range-canonical-spelling): where the binding spells the source literal, its spelling
  // must be kore.k's; where it refuses, the refusal must be above-range. A control's pin reads kore.k's
  // string from that control's end (the `at`-th Float \dv of the first final of `block`) and checks
  // that the source is a Float \dv of its text; the literal reading has no control and pins kore.k's
  // string as measured (krust krun of kore.k on a copy of c836's text with the literal changed).
  const PAST_RANGE: ({ id: string; block: "end" | "default_end"; at: number; source: string } | { source: string; kore: string })[] = [
    { id: "c831-kdfloat8-range-one-value", block: "end", at: 0, source: "1.0e39f" },
    { id: "c831-kdfloat8-range-one-value", block: "end", at: 1, source: "-1.0e309" },
    { id: "c833-kdfloat8-range-match-number", block: "default_end", at: 0, source: "1.0e39f" },
    { id: "c836-kdfloat10-threshold-one-value", block: "end", at: 0, source: "340282356779733661637539395458142568448.0f" },
    { id: "c1991-kdfloatcanon-t90-range-fraction", block: "end", at: 0, source: "340282356779733661637539395458142568448.5f" },
    { id: "c1992-kdfloatcanon-t90-range-cancel-sign", block: "end", at: 0, source: "-3402823567797336616375393954581425684485.0e-1f" },
    { source: "340282356779733661637539395458142568448.00f", kore: "340282356779733661637539395458142568448.0p24x8" },
  ];
  for (const p of PAST_RANGE) {
    const label = "id" in p ? `${p.id} ${p.block}[${p.at}]` : "literal reading";
    test(`past-range ${p.source} (${label}): the binding refuses it or spells it as kore.k`, () => {
      let kore: string;
      if ("id" in p) {
        const c = controls.find((x) => x.id === p.id)!;
        expect(c).toBeDefined();
        expect(floatDvs(JSON.parse(b.parseKoreDefinitionNative(c.def).toJson()), c.sorts).map((d) => d.value)).toContain(p.source);
        const e = Bun.TOML.parse(fs.readFileSync(path.join(native, "controls", p.id, "end.toml"), "utf8")) as any;
        const blk = p.block === "end" ? e.end[0] : e.default_end;
        kore = floatDvs(JSON.parse(b.parseKoreNative(blk.finals[0]).json), c.sorts)[p.at].value;
      } else kore = p.kore;
      const r = floatText(p.source);
      if ("text" in r) expect(r.text).toBe(kore);
      else expect(r.refused).toBe("above-range");
    });
  }

  test("c322: at the tie literal the binding rounds to even where kore.k gives no value (krust-float-reader-kore-k-differences)", () => {
    const c = controls.find((x) => x.id === "c322-floatslice-literal-tie")!;
    expect(c.end.unsupported).toBe("KK-WAVE0-S2-FLOAT-ROUND");
    const literals = floatDvs(JSON.parse(b.parseKoreDefinitionNative(c.def).toJson()), c.sorts);
    expect(literals.length).toBe(1);
    const r = floatText(literals[0].value);
    // The divergence by design: a value from the binding, none from kore.k.
    expect("text" in r).toBe(true);
  });
});
