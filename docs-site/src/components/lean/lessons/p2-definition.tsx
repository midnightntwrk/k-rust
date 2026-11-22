'use client'

// Lesson 2: the running example from KRS to KORE to the Lean value c, one sentence of each kind.
// The KORE and Lean panes are generated (data.ts, "the running example, native"); a slide uses
// only what lesson 1 and the overview introduced, or introduces it with a note where it appears.

import { fmt, fold, lineOf, native, nativeKore, nativeLean, nativeOrigins, peanoKrs, span } from '../data'
import { type Lesson, note } from '../lesson'
import { A, Arrow, Box, Label, Svg } from '../viz'

const k = peanoKrs

const sortNat = nativeKore('sortNat')
const symS = nativeKore('symS')
const symPred = nativeKore('symPred')
const predS = nativeKore('predS')
const predOther = nativeKore('predOther')

// The axiom of pred_s, folded: the scene unfolds one part at a time. Each range is found in the
// generated text, so a regeneration that moves or changes a line breaks the lesson check, not the slide.
const predLn = {
  cond: lineOf(predS, '\\and{R}('),
  req: lineOf(predS, '\\top{R}(),'),
  args: lineOf(predS, '\\in{SortNat{}, R}'),
  concl: lineOf(predS, '\\equals{SortNat{}, R}('),
  rhs: lineOf(predS, '\\and{SortNat{}}(VarN'),
  attrs: lineOf(predS, '['),
}
const predFold = {
  cond: [predLn.cond, predLn.concl - 1, 'the argument matches s(N)'] as const,
  req: [predLn.req, predLn.req, 'no requires'] as const,
  args: [predLn.args, predLn.args, 'the argument matches s(N)'] as const,
  concl: [predLn.concl, lineOf(predS, ')', predLn.rhs), 'pred of it equals N'] as const,
  rhs: [predLn.rhs, predLn.rhs, 'N'] as const,
  attrs: [predLn.attrs, predS.end, 'its attributes'] as const,
}
const predOutline = fold(predS, [predFold.cond, predFold.concl, predFold.attrs])
const predCond = fold(predS, [predFold.req, predFold.args, predFold.concl, predFold.attrs])
const predReq = fold(predS, [predFold.args, predFold.concl, predFold.attrs])
const predArgs = fold(predS, [predFold.concl, predFold.attrs])
const predConcl = fold(predS, [predFold.cond, predFold.rhs, predFold.attrs])
const predRhs = fold(predS, [predFold.cond, predFold.attrs])
const predAttrs = fold(predS, [predFold.cond, predFold.concl])
const predK = lineOf(k, 'pred_s:')
const countDown = nativeKore('countDown')

const core = nativeLean('core')
const srtNames = nativeLean('srtNames')
const ctorS = nativeLean('ctorS')
const fn0 = nativeLean('fn0')
const fn1 = nativeLean('fn1')
const rule0 = nativeLean('rule0')

// The scene "Three texts of one definition": KRS, compiled to KORE, read into c.
const pipeline = (f: number) => (
  <Svg viewBox="0 0 460 380" label="The KRS text is compiled to a KORE text by krs build; Lean reads the KORE text and builds the value c">
    <Box x={200} y={60} w={280} text="src/lib.rs" sub="KRS: what you write" tone={f === 0 ? 'on' : 'plain'} />
    <Arrow x1={200} y1={86} x2={200} y2={152} label="krs build" on={f === 1} />
    <Box x={200} y={180} w={280} text="definition.kore" sub="KORE: what it compiles to" tone={f === 1 ? 'on' : 'plain'} />
    <A show={f >= 1}>
      <Label x={350} y={176} text={`${fmt(native.koreLines)} lines`} tone="var(--muted)" size={12} />
      <Label x={350} y={192} text="for peano" tone="var(--muted)" size={12} />
    </A>
    <Arrow x1={200} y1={206} x2={200} y2={272} label="Lean reads it" on={f === 2} />
    <Box x={200} y={300} w={280} text="c : Semantics" sub="Lean: the value the theorems are about" tone={f === 2 ? 'on' : 'plain'} />
  </Svg>
)

export const definition2: Lesson = {
  id: 'definition',
  title: 'One definition, end to end',
  number: 2,
  // the commit its generated panes were read at
  against: native.provenance.kcoreCommit.slice(0, 9),
  scenes: [
    {
      id: 'texts',
      title: 'Three texts of one definition',
      visual: pipeline,
      frames: [
        { say: 'Lesson 1 followed a definition from KRS to KORE to a Lean value `c`. This lesson does it for the running example, peano, one sentence at a time.' },
        { say: '`krs build` compiles the KRS text to a KORE file, `definition.kore`.' },
        { say: 'Lean reads that file and builds `c` from it.' },
      ],
    },
    {
      id: 'kore',
      title: 'From KRS to KORE',
      panes: [
        { id: 'k', label: 'The running example', source: k, lang: 'krs' },
        { id: 'o', label: 'Its KORE', source: sortNat, lang: 'kore' },
      ],
      frames: [
        {
          say: 'A ==sort==, a type of the definition, becomes a `sort` sentence.',
          hl: { k: [lineOf(k, 'Nat;')], o: span(sortNat, 'sort SortNat{}', 'Source(') },
          notes: [
            note('o', lineOf(sortNat, 'sort SortNat{}'), 'KORE names a sort with the prefix `Sort`', 'SortNat'),
            note('o', lineOf(sortNat, 'Source('), 'the attribute `org.kframework.attributes.Source`: uses `\'Stop\'` in place of `.` (KORE names cannot contain `.`)', "org'Stop'kframework'Stop'attributes'Stop'Source"),
            note('o', lineOf(sortNat, 'Source('), 'where it was written: the package’s `src/lib.rs`', 'Source(lean-course-peano/src/lib.rs)'),
          ],
        },
        {
          text: { o: symS },
          say: 'A constructor becomes a ==symbol==: a name, the sorts of its arguments, and the sort of its result.',
          hl: { k: [lineOf(k, '#[k::constructors(sort = Nat'), ...span(k, '#[k::syntax("s({n})")]', 'S { n: Nat },')], o: [lineOf(symS, 'symbol LblnatSyntaxS')] },
          notes: [
            note('o', lineOf(symS, 'symbol LblnatSyntaxS'), 'KORE names a symbol with `Lbl` (short for `Label`), then the enum `NatSyntax` and the variant `S`', 'LblnatSyntaxS'),
            note('o', lineOf(symS, 'symbol LblnatSyntaxS'), 'the sort of its one argument, `n: Nat`', '(SortNat{})'),
            note('o', lineOf(symS, 'symbol LblnatSyntaxS'), 'the sort of its result, `sort = Nat`', ': SortNat{}'),
          ],
        },
        {
          say: 'Its attributes say what kind of symbol it is.',
          hl: { k: [lineOf(k, '#[k::constructors(sort = Nat')], o: span(symS, 'constructor{}()', 'injective{}()') },
          notes: [
            note('o', lineOf(symS, 'constructor{}()'), 'a constructor: every `Nat` is built by `Z` or `S`', 'constructor{}()'),
            note('o', lineOf(symS, 'functional{}()'), 'for any argument, it gives exactly one value', 'functional{}()'),
            note('o', lineOf(symS, 'injective{}()'), 'different arguments give different values', 'injective{}()'),
          ],
        },
        {
          text: { o: symPred },
          say: 'A function is a symbol too.',
          hl: { k: span(k, '#[k::function', 'pub fn Pred'), o: span(symPred, 'symbol Lblpred', 'function{}()') },
          notes: [note('o', lineOf(symPred, 'function{}()'), 'a function: its value is given by equations', 'function{}()')],
        },
        {
          text: { o: predOutline },
          say: 'An equation becomes an ==axiom==, a formula of matching logic. Folded, this one reads: if the argument matches `s(N)`, then `pred` of it equals `N`.',
          hl: { k: [predK], o: span(predOutline, '\\implies{R}(', 'pred of it equals N') },
          notes: [
            note('o', lineOf(predOutline, '\\implies{R}('), 'if …, then …', '\\implies'),
          ],
        },
        {
          say: 'In matching logic every formula has a sort, as every value has a type. This one is only true or false, which reads the same at every sort, so KORE states it once for a sort `R` that can be any sort. KRS never writes `R`: the compiler adds it, and every `{R}` inside the axiom is that same `R`.',
          hl: { k: [predK], o: [lineOf(predOutline, 'axiom{R}'), lineOf(predOutline, '\\implies{R}(')] },
          notes: [
            note('o', lineOf(predOutline, 'axiom{R}'), 'for every sort `R`', 'axiom{R}'),
            note('o', lineOf(predOutline, '\\implies{R}('), 'this if-then is at sort `R`', '{R}'),
          ],
        },
        {
          text: { o: predCond },
          say: 'Unfold the condition: two parts, joined by `\\and`, which holds when both do.',
          hl: { k: [predK], o: span(predCond, '\\and{R}(', '),') },
          notes: [
            note('k', predK, 'the condition', '(S(n))'),
            note('o', lineOf(predCond, '\\and{R}('), 'both', '\\and{R}('),
          ],
        },
        {
          text: { o: predReq },
          say: 'The first part is where a `requires` would go. This equation has none, so it holds `\\top`, which is always true.',
          hl: { k: [predK], o: [lineOf(predReq, '\\top{R}(),')] },
          notes: [note('o', lineOf(predReq, '\\top{R}(),'), 'no `requires`', '\\top{R}()')],
        },
        {
          text: { o: predArgs },
          say: 'The second part: the argument `X0` matches `s(N)`, written with `\\in`. The `\\top` after it ends the list of matches, one per argument.',
          hl: { k: [predK], o: [lineOf(predArgs, '\\in{SortNat{}, R}')] },
          notes: [
            note('o', lineOf(predArgs, '\\in{SortNat{}, R}'), 'a variable: its name `X0`, then its sort', 'X0:SortNat{}'),
            note('o', lineOf(predArgs, '\\in{SortNat{}, R}'), '`s(N)`: KRS writes the variable `n` as `VarN`', 'LblnatSyntaxS{}(VarN:SortNat{})'),
          ],
        },
        {
          say: '`\\in` takes two sorts: the sort of what it compares, `Nat`, and the sort of its answer, `R`. A name with no sort to fill in writes an empty `{}`.',
          hl: { k: [predK], o: [lineOf(predArgs, '\\in{SortNat{}, R}')] },
          notes: [
            note('o', lineOf(predArgs, '\\in{SortNat{}, R}'), 'compares two `Nat`s; its answer is at sort `R`', '{SortNat{}, R}'),
            note('o', lineOf(predArgs, '\\in{SortNat{}, R}'), 'no sort to fill in', 'LblnatSyntaxS{}'),
          ],
        },
        {
          text: { o: predConcl },
          say: 'Fold the condition back, and unfold the conclusion: `pred(X0)` equals `N`.',
          hl: { k: [predK], o: span(predConcl, '\\equals{SortNat{}, R}(', '/* N */') },
          notes: [
            note('k', predK, 'the conclusion', '=> n'),
            note('o', lineOf(predConcl, '\\equals{SortNat{}, R}('), 'its two sides are equal', '\\equals'),
          ],
        },
        {
          text: { o: predRhs },
          say: 'Unfold `N`: `VarN`, and `\\top` where an `ensures` would go. This equation has none.',
          hl: { k: [predK], o: [lineOf(predRhs, '\\and{SortNat{}}(VarN')] },
          notes: [note('o', lineOf(predRhs, '\\and{SortNat{}}(VarN'), 'no `ensures`', '\\top{SortNat{}}()')],
        },
        {
          text: { o: predAttrs },
          say: 'These attributes only name it: they do not change what it says.',
          hl: { k: [predK], o: span(predAttrs, "UNIQUE'Unds'ID", 'label{}(') },
          notes: [
            note('o', lineOf(predAttrs, "UNIQUE'Unds'ID"), 'a fingerprint of its content', "UNIQUE'Unds'ID"),
            note('o', lineOf(predAttrs, 'label{}('), 'the equation’s name, `pred_s`', 'label{}("peano--pred_s")'),
          ],
        },
        {
          text: { o: predS },
          say: 'Unfolded, the whole axiom: for every `X0` and `N`, if `X0` matches `s(N)`, then `pred(X0)` equals `N`.',
          hl: { k: [predK], o: span(predS, '\\implies{R}(', '\\and{SortNat{}}(VarN') },
        },
        {
          text: { o: countDown },
          say: 'A rule becomes an axiom too, built with `\\rewrites`.',
          hl: { k: span(k, 'count_down: {', '};') },
          notes: [note('o', lineOf(countDown, '\\rewrites{'), 'the left side, then the right side it steps to', '\\rewrites')],
        },
        {
          say: 'KRS wrote only the `k` cell. KORE writes the whole configuration around it.',
          hl: { k: span(k, 'count_down: {', '};'), o: span(countDown, "Lbl'-LT-'generatedTop'-GT-'{}(", "Var'Unds'DotVar0") },
          notes: [
            note('o', lineOf(countDown, "Lbl'-LT-'generatedTop'-GT-'{}("), 'the top cell `<generatedTop>`, which holds every cell. KORE writes `<`, `>` and `_` in names as `\'-LT-\'`, `\'-GT-\'` and `\'Unds\'`', "Lbl'-LT-'generatedTop'-GT-'"),
            note('o', lineOf(countDown, 'inj{SortState{}, SortKItem{}}('), 'the `k` cell holds a sequence (`kseq`) of one item; `inj` lets a `State` be that item', 'inj{SortState{}, SortKItem{}}'),
            note('o', lineOf(countDown, "Var'Unds'DotVar0"), 'a counter cell the compiler adds; the rule leaves it as it is', "Var'Unds'DotVar0"),
          ],
        },
        {
          say: 'The rule’s own content is in the middle.',
          hl: { k: span(k, 'count_down: {', '};'), o: [lineOf(countDown, "\\and{SortNat{}}(LblnatSyntaxS"), lineOf(countDown, 'Lblpred{}(')] },
          notes: [
            note('o', lineOf(countDown, "\\and{SortNat{}}(LblnatSyntaxS"), 'left: `run(s(N))`, its `s(N)` also named `Gen4`', "\\and{SortNat{}}(LblnatSyntaxS{}(VarN:SortNat{}), Var'Unds'Gen4:SortNat{})"),
            note('o', lineOf(countDown, 'Lblpred{}('), 'right: `run(pred(Gen4))`', "LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{}))"),
          ],
        },
        { say: `The KORE module has ${fmt(nativeOrigins.all)} sentences. ${nativeOrigins.user} come from the KRS text; the others come from KRS’s built-in modules, or are generated from the declarations.` },
      ],
    },
    {
      id: 'lean',
      title: 'From KORE to c',
      panes: [
        { id: 'o', label: 'The KORE', source: sortNat, lang: 'kore' },
        { id: 'l', label: 'In Lean', source: core, lang: 'lean' },
      ],
      frames: [
        {
          say: 'Lean reads the KORE file with KCore’s reader, and `c` is the semantics it builds.',
          notes: [
            note('l', lineOf(core, 'definition_of'), 'Lean reads the KORE file itself', 'definition_of defn from "Peano/definition.kore"'),
            note('l', lineOf(core, 'abbrev c'), '`c`, the value lesson 1’s theorems are about', 'c : Semantics'),
          ],
        },
        {
          text: { l: srtNames },
          say: 'In `c`, a sort is a number. Lean gives each a readable name.',
          hl: { o: [lineOf(sortNat, 'sort SortNat{}')], l: [lineOf(srtNames, '«Nat»')] },
          notes: [note('l', lineOf(srtNames, '«Nat»'), '`Nat` is sort 32 of `c`', '«Nat» : KCore.Srt := 32')],
        },
        {
          text: { o: symS, l: ctorS },
          say: 'A constructor builds a term: a tree with a symbol at the top and the arguments below it.',
          hl: { o: [lineOf(symS, 'symbol LblnatSyntaxS')], l: [lineOf(ctorS, 'def «natSyntaxS»')] },
          notes: [note('l', lineOf(ctorS, 'def «natSyntaxS»'), 'the symbol `natSyntaxS`, then its one argument', '.ctor Peano.Sym.«natSyntaxS» [x0.val]')],
        },
        {
          text: { o: predS, l: fn0 },
          say: 'An equation becomes a ==clause== of its function: the patterns its arguments must match, and its result. This one has no conditions (`req` and `ens` are `none`).',
          hl: { o: span(predS, '\\in{SortNat{}, R}', 'VarN:SortNat{}, \\top'), l: span(fn0, 'pats :=', 'rhs :=') },
          notes: [
            note('l', lineOf(fn0, 'pats :='), 'the argument matches `s(N)`; `N` is variable 0', '(.app Peano.Sym.«natSyntaxS» [(.var 0)])'),
            note('l', lineOf(fn0, 'rhs :='), 'the result: `N`', '(.var 0)'),
          ],
        },
        {
          say: 'This form is a statement Lean proves: `fn_pred_0` says that the first clause of `pred` in `c` is exactly this one. So the readable form is checked against `c`, not copied beside it.',
          hl: { l: [lineOf(fn0, 'kernel_rfl')] },
          notes: [note('l', lineOf(fn0, 'kernel_rfl'), 'Lean checks it by computing `c`', '= some')],
        },
        {
          text: { o: predOther, l: fn1 },
          say: 'The `owise` equation becomes a clause with a larger priority number. A clause applies only where no clause with a smaller number does.',
          hl: { o: [lineOf(predOther, '\\not{R}('), lineOf(predOther, 'owise{}()')], l: [lineOf(fn1, 'prio :=')] },
          notes: [
            note('o', lineOf(predOther, '\\not{R}('), 'KORE spells “otherwise” out: where the first case does not apply', '\\not'),
            note('l', lineOf(fn1, 'prio :='), 'tried after the clause of priority 50', 'prio := 200'),
          ],
        },
        {
          text: { o: countDown, l: rule0 },
          say: 'A rule becomes an entry of `c.rules`: its variables, its left side, its right side, and a priority.',
          hl: { l: span(rule0, 'vars :=', 'rhs :=') },
          notes: [
            note('l', lineOf(rule0, 'vars :='), 'three variables: `N`, `Gen4` and the counter cell', 'vars'),
            note('l', lineOf(rule0, 'lhs :='), 'left: `s(N)`, also named variable 1', '.as'),
            note('l', lineOf(rule0, 'rhs :='), 'right: `pred` of variable 1', 'Peano.Sym.«pred»'),
          ],
        },
      ],
    },
  ],
  quiz: [
    {
      q: 'In the KORE text, what does the KRS constructor `S { n: Nat }` become?',
      options: ['a symbol, LblnatSyntaxS', 'an axiom built with \\rewrites', 'a sort, SortNat'],
      answer: 0,
      why: 'A constructor becomes a symbol: its name, the sorts of its arguments and the sort of its result. Axioms are for equations and rules.',
    },
    {
      q: '`pred_other` is marked `owise` in KRS. How does `c` keep that?',
      options: ['as a clause of priority 200, tried after the clause of priority 50', 'as a rule of c.rules', 'it is left out of c'],
      answer: 0,
      why: 'A clause applies only where no clause with a smaller priority number does, so the clause of priority 200 is the “otherwise”.',
    },
    {
      q: 'What is `fn_pred_0` in the Lean package?',
      options: ['a statement Lean proves: the first clause of pred in c is this one', 'a copy of the clause written by hand', 'the KRS equation, unchanged'],
      answer: 0,
      why: 'Each readable form is a statement about `c` that Lean checks by computing `c`.',
    },
  ],
  checked: [
    `The KORE and Lean panes are generated, not written by hand: \`krs build\` on lean-examples/peano (KRS at ${native.provenance.krsCommit.slice(0, 12)}), then \`kcore gen\` on its KORE (KCore at ${native.provenance.kcoreCommit.slice(0, 12)}).${native.provenance.leanBuilt ? ' The generated package was built, so Lean checked every statement shown.' : ''}`,
  ],
}
