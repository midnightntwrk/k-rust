'use client'

// Part 1: what is claimed, in words. It uses only what its first scene introduces (c, Step, the
// theory Γ_c, KORE, the tie); the exact Lean text of each statement is lesson 5's (statements).
// Its sentences paraphrase kcore-spec's test/Pins.lean (SoundC, CompleteC, ExactC, coreOK, FnHyp);
// keep each one true of that text, in particular for rules that leave part of their result open.

import { coreCommit } from '../data'
import type { Lesson } from '../lesson'
import { A, Arrow, Board, Box, Label, Svg } from '../viz'

// The scene "Two readings of one definition".
const readings = (f: number) => (
  <Svg viewBox="0 0 520 470" label="A definition is written in KRS and compiled to a KORE text; a reader produces c, a Lean value, from the KORE text, and an account ties c back to it. c has two readings: the relation Step c, and the theory Γ_c. The theorems relate them">
    <A show={f >= 4}>
      <Box x={260} y={24} text="KRS" tone={f === 4 ? 'on' : 'ghost'} dash={f !== 4} w={110} />
    </A>
    <A show={f >= 5}>
      <Arrow x1={260} y1={40} x2={260} y2={98} label="compiles to" dash />
      <Box x={260} y={116} text="a KORE text" tone={f === 5 ? 'on' : 'ghost'} dash={f !== 5} />
    </A>
    <A show={f >= 6}>
      <Arrow x1={260} y1={132} x2={260} y2={186} label={f >= 7 ? 'reader, then the tie' : 'reader'} on={f === 6 || f === 7} />
    </A>
    <Box x={260} y={204} text="c : Semantics" aside="a Lean value" tone={f === 0 || f === 6 ? 'on' : 'plain'} />
    <A show={f >= 1}>
      <Arrow x1={220} y1={221} x2={130} y2={294} />
      <Box x={120} y={314} text="Step c x y" tone={f === 1 ? 'on' : 'plain'} />
      <Label x={120} y={350} anchor="middle" text="what a run does" tone="var(--muted)" />
    </A>
    <A show={f >= 2}>
      <Arrow x1={300} y1={221} x2={390} y2={294} />
      <Box x={400} y={314} text="Γ_c" tone={f === 2 ? 'on' : 'plain'} />
      <Label x={400} y={350} anchor="middle" text="what the definition says" tone="var(--muted)" />
    </A>
    <A show={f >= 3}>
      <path d="M120 374 Q260 454 400 374" fill="none" stroke="var(--gold)" strokeWidth={2} />
      <Label x={260} y={444} anchor="middle" text="SoundC, CompleteC, ExactC" weight={600} />
    </A>
  </Svg>
)

// The scene "What the theorems are for": what is proved once, and what is done for each definition.
const split = [
  { key: 'thm', col: 0, text: 'Soundness, completeness and exactness: the two readings agree.' },
  { key: 'all', col: 0, text: 'For every definition c that meets two conditions, not for one language.' },
  { key: 'read', col: 1, text: 'Read its KORE text into c, and tie c back to the text.' },
  { key: 'cond', col: 1, text: 'Show that c meets the two conditions.' },
] as const

const splitLit: Record<number, readonly string[]> = { 1: ['thm', 'all'], 2: ['read', 'cond'], 3: ['thm', 'all', 'read', 'cond'] }

const splitBoard = (f: number) => (
  <Board
    big
    cols={2}
    columns={[0, 1].map((col) => ({
      title: col === 0 ? 'Proved once, in Lean' : 'Done for each definition',
      items: split.filter((i) => i.col === col).map((i) => ({ key: i.key, text: i.text })),
    }))}
    lit={splitLit[f] ?? []}
  />
)

// The scene "Soundness": a step from x to y, and, for a rule that leaves part of its result open,
// the results it allows.
const sound = (f: number) => (
  <Svg viewBox="0 0 460 300" label="Step takes x to y. The theory proves that x has a successor among the results the rule allows, and that y is one of them; for a rule that fixes its whole result, that x can step to y">
    <Box x={80} y={150} text="x" w={60} />
    <Arrow x1={112} y1={150} x2={240} y2={150} on={f === 0} />
    <Label x={176} y={176} anchor="middle" text="a step" size={11} tone="var(--muted)" />
    <A show={f === 1}>
      <Label x={176} y={124} anchor="middle" text="Γ_c proves it" weight={600} />
    </A>
    <A show={f >= 2}>
      <ellipse cx={340} cy={150} rx={95} ry={95} fill="var(--accent-tint)" stroke="var(--accent)" strokeDasharray="5 4" />
      <Label x={340} y={268} anchor="middle" text="the results the rule allows" tone="var(--muted)" size={11} />
    </A>
    <Box x={340} y={150} text="y" w={60} tone={f === 1 || f === 2 ? 'on' : 'plain'} />
  </Svg>
)

// The scene "Completeness": a list of the results at x, and no other successor.
const complete = (f: number) => (
  <Svg viewBox="0 0 460 320" label="A correct list of the results at x. The theory, with the closure axiom, proves that x has no successor outside the list">
    <Box x={70} y={160} text="x" w={60} />
    <Arrow x1={102} y1={150} x2={300} y2={70} on={f === 0} />
    <Arrow x1={102} y1={165} x2={300} y2={160} on={f === 0} />
    <Box x={330} y={70} text="y₁" w={50} tone={f === 0 ? 'on' : 'plain'} />
    <Box x={330} y={160} text="y₂" w={50} tone={f === 0 ? 'on' : 'plain'} />
    <Label x={330} y={30} anchor="middle" text="the list at x" tone="var(--muted)" />
    <A show={f >= 1}>
      <path d="M102 185 L190 280" fill="none" stroke="var(--bad)" strokeWidth={1.6} strokeDasharray="5 4" />
      <Label x={200} y={296} text="any other successor: none" tone="var(--bad)" size={11} />
    </A>
  </Svg>
)

// The scene "Exactness": Step on one side, the models on the other.
const exact = (f: number) => (
  <Svg viewBox="0 0 520 220" label="Step takes x to y exactly when some model of the theory, with the closure axiom, allows x to step to y">
    <Box x={120} y={90} text="Step c x y" tone={f === 0 ? 'on' : 'plain'} />
    <Label x={120} y={130} anchor="middle" text="what a run does" tone="var(--muted)" />
    <Label x={260} y={96} anchor="middle" text="⟺" size={22} weight={600} />
    <Box x={400} y={90} text="some model allows x → y" sans tone={f === 0 ? 'on' : 'plain'} />
    <Label x={400} y={130} anchor="middle" text="what the definition says" tone="var(--muted)" />
    <A show={f >= 1}>
      <Label x={400} y={180} anchor="middle" text="some model, not every model" weight={600} />
    </A>
  </Svg>
)

// The scene "What they assume".
const assumptions = [
  { key: 'core', text: 'coreOK: a check Lean computes on c. Sorts and shapes fit, names and numbering are consistent, overloads agree, and conditions hold that keep the theory satisfiable.' },
  { key: 'fn', text: 'FnHyp: a statement about the functions of c. Every call has a result, which may be "undefined"; a function declared total has a value; cases that both apply give one answer. Two more conditions are read in lesson 5.' },
] as const

const assumptionsBoard = (f: number) => (
  <Board big cols={1} columns={[{ title: 'Two conditions on c', items: assumptions.map((a) => ({ key: a.key, text: a.text })) }]} lit={f >= 1 && f <= assumptions.length ? [assumptions[f - 1].key] : []} />
)

// The scene "What they do not say".
const limits = [
  { key: 'text', text: 'They are about c and the theory built from it. That c matches the KORE text is the job of the tie.' },
  { key: 'exact', text: 'A step is possible in some model, not forced in every model.' },
  { key: 'list', text: 'Completeness checks a list of results; it does not compute one, and says nothing of whether a run ends.' },
  { key: 'hyp', text: 'Where c fails the two conditions, the theorems say nothing about it.' },
] as const

const limitsBoard = (f: number) => (
  <Board big cols={1} columns={[{ title: 'What they do not say', items: limits.map((l) => ({ key: l.key, text: l.text })) }]} lit={f >= 0 && f < limits.length ? [limits[f].key] : []} />
)

export const claims1: Lesson = {
  id: 'claims',
  title: 'What is claimed',
  number: 1,
  against: coreCommit,
  scenes: [
    {
      id: 'two',
      title: 'Two readings of one definition',
      visual: readings,
      // KRS: link to the KRS part of the docs once it exists (the current KRS pages are deprecated).
      frames: [
        { say: 'The overview ended on a question: how do we know something of ==every== run? KCore answers with theorems about every definition at once. Each names a Lean value `c` of type `Semantics`: the sorts, constructors, functions and rules of one definition.' },
        { say: 'From `c`, Lean defines one step, a relation `Step c x y` between two states `x` and `y` of the machine. Lean calls a state `Config c`: any value of the top cell sort, not only the one a run starts from. This is the operational reading: what a run does.' },
        { say: 'From the same `c`, Lean builds a theory Γ_c in matching logic (written `Γc c` in Lean): axioms for its constructors, functions, rules and more. This is the logical reading: what the definition says.' },
        { say: 'The headline theorems say that the two readings agree.' },
        { say: 'Where does `c` come from? A definition is first written in a higher-level language, such as KRS.' },
        { say: 'It compiles to ==KORE==, an intermediate representation for language definitions: a plain-text file of sorts, symbols and axioms, written in the syntax of matching logic.' },
        { say: 'A reader produces `c` from the KORE text.' },
        { say: 'Lean then compares `c` with the KORE text, sentence by sentence, in a proof it checks. This comparison is called the ==tie== (covered in more detail in [its own lesson](/lean/tie)).' },
      ],
    },
    {
      id: 'why',
      title: 'What the theorems are for',
      visual: splitBoard,
      frames: [
        { say: 'Why prove that the readings agree? A KORE text is, by definition, a theory: its meaning is what its axioms say. Tools that run a definition use the other reading: they apply its rules, one step at a time. The theorems show that, for `c`, the two readings agree step by step.' },
        { say: 'They are proved once, in Lean, for every definition `c` that meets two conditions. They are not about one language, and not about matching logic in general: they are about `Step` and Γ_c, for any `c`.' },
        { say: 'What is left for each definition: read its KORE text into `c`, tie `c` back to the text, and show that `c` meets the two conditions.' },
        { say: 'Then the three theorems hold for that definition, with no further proof. The rest of this lesson reads the theorems one by one, then the two conditions.' },
      ],
    },
    {
      id: 'sound',
      title: 'Soundness: every step is proved',
      visual: sound,
      frames: [
        { say: 'Our first theorem is ==soundness== (`SoundC` in Lean). Take any step that `Step` allows, from a state `x` to a state `y`.' },
        { say: 'For a rule that fixes its whole result, soundness says that the theory Γ_c proves that `x` can step to `y`.' },
        { say: 'Some rules leave part of their result open: any value of the right shape is a correct result. For those, the theory proves that `x` steps to one of the results the rule allows, and that `y` is one of them.' },
        { say: 'Soundness also says that the theory has a ==model==: a mathematical structure in which every axiom of the theory is true. So the theory is not contradictory, and what it proves means something.' },
      ],
    },
    {
      id: 'complete',
      title: 'Completeness: no other steps',
      visual: complete,
      frames: [
        { say: 'The second theorem, ==completeness== (`CompleteC`), goes the other way. Suppose we have a correct list of the results at `x`: every state `Step` allows from `x`. For a rule that leaves part of its result open, one entry stands for all the results it allows.' },
        { say: 'Then the theory proves that `x` has no successor outside the list.' },
        { say: 'For this, Γ_c needs one more axiom: a state has no steps except those the rules give. Without it, the theory says which steps exist, but not that there are no others.' },
        { say: 'If the list is empty, completeness says that `x` has no successor at all: `x` is stuck.' },
      ],
    },
    {
      id: 'exact',
      title: 'Exactness: Step is what the models allow',
      visual: exact,
      frames: [
        { say: 'The third theorem, ==exactness== (`ExactC`), puts the two readings side by side: `Step` takes `x` to `y` exactly when some model of the theory, with the extra axiom of completeness, allows `x` to step to `y`.' },
        { say: '==Some== model, not every model: where a rule leaves part of its result open, each model may pick its own result. Exactness is about the steps that are possible.' },
      ],
    },
    {
      id: 'hyp',
      title: 'What they assume',
      visual: assumptionsBoard,
      frames: [
        { say: 'The three theorems hold for every definition `c` that meets two conditions.' },
        { say: 'The first, `coreOK`, Lean checks by computing it on `c`.' },
        { say: 'The second, `FnHyp`, is a statement about the functions of `c`, which Lean does not compute. [Lesson 5](/lean/statements) reads both in full.' },
      ],
    },
    {
      id: 'not',
      title: 'What they do not say',
      visual: limitsBoard,
      frames: [
        { say: 'The theorems are about `c` and the theory built from it. That `c` says what the KORE text says is the job of the [tie](/lean/tie).' },
        { say: 'Exactness speaks of possible steps.' },
        { say: 'Completeness starts from a correct list of results. Finding that list, and asking whether a run ends, are separate questions.' },
        { say: 'Where a definition does not meet the two conditions, the theorems are silent about it.' },
      ],
    },
  ],
  quiz: [
    {
      q: 'A rule fixes its whole result, and `Step` takes `x` to `y` by it. What does soundness give?',
      options: ['the theory proves that x can step to y', 'every run from x reaches y', 'nothing until the list of results at x is known'],
      answer: 0,
      why: 'Soundness starts from any step `Step` allows. For a rule that fixes its whole result, the theory proves that very step.',
    },
    {
      q: 'A correct list of the results at `x` is empty. What does completeness give?',
      options: ['x has no successor: it is stuck', 'the run from x never ends', 'nothing: the list must be computed first'],
      answer: 0,
      why: 'Completeness says `x` has no successor outside the list. With an empty list, it has none.',
    },
    {
      q: 'Some model of the theory, with the extra axiom, lets `x` step to `y`. What does exactness give?',
      options: ['Step takes x to y', 'every model lets x step to y', 'x is stuck'],
      answer: 0,
      why: 'Exactness says `Step` takes `x` to `y` exactly when some model allows it. It does not say every model does.',
    },
  ],
  checked: [
    'This lesson states the theorems in words. Their exact Lean text is pinned by the library\'s tests, so that any change to a statement fails the build; [lesson 5](/lean/statements) reads it line by line.',
  ],
}
