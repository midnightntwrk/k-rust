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

// The scene "Three levels": matching logic itself, one definition's theory and its models, and what
// running the definition does. The headline theorems relate the last two.
const level = (y: number, title: string, sub: string, on: boolean, show: boolean) => (
  <A show={show}>
    <rect x={20} y={y - 44} width={400} height={88} rx={10} fill={on ? 'var(--accent-tint)' : 'none'} stroke={on ? 'var(--accent)' : 'var(--faint)'} />
    <Label x={40} y={y - 8} text={title} weight={600} />
    <Label x={40} y={y + 18} text={sub} size={11} tone="var(--muted)" />
  </A>
)

const levels = (f: number) => (
  <Svg viewBox="0 0 600 420" label="Three levels: matching logic itself, with no definition; the theory Γ_c of one definition and its models, what it says without running it; and Step c, what running it does. The headline theorems say the last two agree">
    {level(64, '1. Matching logic', 'patterns, models, Γ ⊧ φ: no definition involved', f === 0, true)}
    {level(214, '2. The theory Γ_c and its models', 'what the definition says, without running it', f === 1, f >= 1)}
    {level(354, '3. Step c', 'what running the definition does, one step at a time', f === 2, f >= 2)}
    <A show={f >= 1}>
      <Arrow x1={220} y1={168} x2={220} y2={110} label="written in" />
    </A>
    <A show={f >= 3}>
      <path d="M432 214 H452 V354 H432" fill="none" stroke="var(--gold)" strokeWidth={2.2} />
      <Label x={464} y={278} text="the theorems:" weight={600} />
      <Label x={464} y={298} text="2 and 3 agree" weight={600} />
    </A>
  </Svg>
)

// The scene "Two conditions": the panels hold the concrete content (what each condition checks, the
// bad example); the captions give the intuition and how each is established, without repeating them.
// The bad function f is made up; it is not part of the running example.
const conditions = (f: number) => {
  const panel = (x: number, on: boolean) => (
    <rect x={x} y={10} width={285} height={256} rx={10} fill={on ? 'var(--accent-tint)' : 'none'} stroke={on ? 'var(--accent)' : 'var(--faint)'} />
  )
  const line = (x: number, y: number, text: string, show: boolean, tone = 'var(--ink)', mono = false) => (
    <A show={show}><Label x={x} y={y} text={text} size={12} tone={tone} isMono={mono} /></A>
  )
  // An inline annotation: how the condition is established, lit on its own frame.
  const tag = (x: number, y: number, text: string, show: boolean, on: boolean) => (
    <A show={show}>
      <rect x={x} y={y - 14} width={text.length * 6.7 + 20} height={24} rx={12} fill={on ? 'var(--gold-tint)' : 'none'} stroke={on ? 'var(--gold)' : 'var(--faint)'} />
      <Label x={x + 10} y={y + 2} text={text} size={12} weight={on ? 600 : 400} />
    </A>
  )
  return (
    <Svg viewBox="0 0 600 276" label="coreOK, is the definition c OK: c is well formed, like a type check; for example, every rule respects the sorts, no two symbols share a name, overloads agree; Lean computes it. FnHyp, the hypothesis on functions: every call gives one answer. A function with cases f(n) = 1 for every number n and f(0) = 2 for zero breaks it: at zero, f(0) = 1 and f(0) = 2, so 1 = 2. For example, it asks that every call has a result, a total function has a value, and cases that both apply agree; it needs a proof, like termination">
      {panel(10, f === 1)}
      <Label x={28} y={40} text="coreOK" weight={600} isMono />
      <Label x={92} y={40} text="“is c OK?”" tone="var(--muted)" />
      <Label x={28} y={66} text="c is well formed, like a type check" size={12} weight={600} />
      {line(28, 98, 'for example:', f >= 1, 'var(--muted)')}
      {line(36, 124, '• every rule respects the sorts', f >= 1)}
      {line(36, 150, '• no two symbols share a name', f >= 1)}
      {line(36, 176, '• overloads agree', f >= 1)}
      {line(36, 202, '…', f >= 1, 'var(--muted)')}
      {tag(28, 236, 'Lean computes it: true or false', f >= 1, f === 1)}
      {panel(305, f >= 2)}
      <Label x={323} y={40} text="FnHyp" weight={600} isMono />
      <Label x={378} y={40} text="“function hypothesis”" tone="var(--muted)" />
      <Label x={323} y={66} text="every function call gives one answer" size={12} weight={600} />
      {line(323, 98, 'a function that breaks it:', f === 2 || f === 3, 'var(--muted)')}
      {line(331, 124, 'f(n) = 1', f === 2 || f === 3, 'var(--ink)', true)}
      {line(410, 124, 'for every number n', f === 2 || f === 3, 'var(--muted)')}
      {line(331, 150, 'f(0) = 2', f === 2 || f === 3, 'var(--ink)', true)}
      {line(410, 150, 'for zero', f === 2 || f === 3, 'var(--muted)')}
      {line(331, 184, 'at zero:', f === 3, 'var(--muted)')}
      {line(386, 184, 'f(0) = 1 and f(0) = 2', f === 3, 'var(--ink)', true)}
      {line(331, 210, '⇒ 1 = 2', f === 3, 'var(--bad)', true)}
      {line(323, 98, 'for example:', f >= 4, 'var(--muted)')}
      {line(331, 124, '• every call has a result', f >= 4)}
      {line(331, 150, '• a total function has a value', f >= 4)}
      {line(331, 176, '• cases that both apply agree', f >= 4)}
      {line(331, 202, '…', f >= 4, 'var(--muted)')}
      {tag(323, 236, 'needs a proof, like termination', f >= 4, f === 4)}
    </Svg>
  )
}

// The scene "What the theorems are for": on top, what is proved once for every definition; below,
// the three things done for each definition, which together let the theorems apply to it.
const split = (f: number) => (
  <Svg viewBox="0 0 580 500" label="Proved once, in Lean, for every definition c: if coreOK c and FnHyp c, then Step c and Γ_c agree. Done for each definition: the reader produces c from the KORE text and Lean checks the tie; Lean computes coreOK c; FnHyp c needs a proof. Together they make the theorems apply to that c">
    <rect x={10} y={10} width={560} height={150} rx={10} fill="none" stroke="var(--faint)" />
    <Label x={26} y={34} text="Proved once, in Lean, for every definition c" weight={600} />
    <Box x={290} y={86} text="Step c  ⟺  Γ_c" tone={f === 0 || f === 4 ? 'on' : 'plain'} />
    <Label x={290} y={130} anchor="middle" text="if coreOK c and FnHyp c" tone={f === 0 ? 'var(--ink)' : 'var(--muted)'} weight={f === 0 ? 600 : 400} />
    <A show={f >= 1}>
      <rect x={10} y={200} width={560} height={290} rx={10} fill="none" stroke="var(--faint)" />
      <Label x={26} y={224} text="Done for each definition" weight={600} />
      <Box x={100} y={270} text="KORE text" w={120} tone={f === 1 ? 'on' : 'plain'} />
      <Arrow x1={100} y1={286} x2={100} y2={334} label="reader" on={f === 1} />
      <Box x={100} y={352} text="c" w={60} tone={f === 1 ? 'on' : 'plain'} />
      <Label x={100} y={400} anchor="middle" text="the tie: Lean checks" size={11} tone="var(--muted)" />
      <Label x={100} y={416} anchor="middle" text="c against the text" size={11} tone="var(--muted)" />
    </A>
    <A show={f >= 2}>
      <Box x={290} y={352} text="coreOK c" tone={f === 2 ? 'on' : 'plain'} />
      <Label x={290} y={400} anchor="middle" text="Lean computes it:" size={11} tone="var(--muted)" />
      <Label x={290} y={416} anchor="middle" text="true or false" size={11} tone="var(--muted)" />
    </A>
    <A show={f >= 3}>
      <Box x={480} y={352} text="FnHyp c" tone={f === 3 ? 'on' : 'plain'} />
      <Label x={480} y={400} anchor="middle" text="about its functions:" size={11} tone="var(--muted)" />
      <Label x={480} y={416} anchor="middle" text="needs a proof" size={11} tone="var(--muted)" />
    </A>
    <A show={f >= 4}>
      <Arrow x1={290} y1={198} x2={290} y2={163} on />
      <Label x={302} y={186} text="the theorems apply to this c" weight={600} />
    </A>
  </Svg>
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

// The scene "What they do not say".
const limits = [
  { key: 'text', text: 'They are about c and the theory built from it. That c matches the KORE text is the job of the tie.' },
  { key: 'exact', text: 'A step is possible in some model, not forced in every model.' },
  { key: 'list', text: 'Completeness checks a list of results; it does not compute one, and says nothing of whether a run ends.' },
  { key: 'hyp', text: 'Where c fails coreOK or FnHyp, the theorems say nothing about it.' },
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
      id: 'levels',
      title: 'Three levels',
      visual: levels,
      frames: [
        { say: 'Three different things are in play. The first is matching logic itself: patterns, models, and what it means for a theory to entail a pattern (Γ ⊧ φ). It involves no definition at all. Lean has it once, as a library.' },
        { say: 'The second is what one definition says, read without running it: the theory Γ_c, written in matching logic, and its models. What Γ_c entails holds in every one of them.' },
        { say: 'The third is what happens when the definition runs: `Step c`, the steps an interpreter takes, one at a time.' },
        { say: 'The headline theorems connect the second and the third: running the definition and its models agree. Matching logic is the language they are stated in, not what they are about.' },
      ],
    },
    {
      id: 'conditions',
      title: 'Two conditions',
      visual: conditions,
      frames: [
        { say: 'We need to constrain the semantics the theorems cover to a set where it is possible to prove the connection between the model and the step interpreter.\nNote: this is a subset of the specifications that can be written, and, because of the halting problem, we cannot generically know whether a specification is in it.' },
        {},
        { say: 'The second, `FnHyp`, is about functions. Running a definition computes a function call by its cases; Γ_c states each case as an equation. Take a function with these two cases. The first applies to every number, including zero, so at zero both apply.' },
        { say: 'Read as equations, both cases hold at zero, and Γ_c becomes contradictory. A contradictory theory has no model and entails everything, so it no longer describes what running the definition does.' },
        { say: '[Lesson 5](/lean/statements) reads both conditions in full.' },
      ],
    },
    {
      id: 'why',
      title: 'What is proved once, and what for each definition',
      visual: split,
      frames: [
        { say: 'The theorems are proved once, in Lean, for every definition `c`, whatever language it describes. Each has the same form: ==if== `c` meets `coreOK` and `FnHyp`, then levels 2 and 3 agree.' },
        { say: 'The rest is done for each definition. First, a reader produces `c` from its KORE text, and the tie compares `c` with the text. Lean checks that comparison for each text.' },
        { say: 'Second, check `coreOK`: Lean computes it on `c`.' },
        { say: 'Third, prove `FnHyp` for the functions of `c`.' },
        { say: 'With these three done, the theorems hold for that definition, with no further proof. The rest of this lesson reads the three theorems one by one.' },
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
      id: 'not',
      title: 'What they do not say',
      visual: limitsBoard,
      frames: [
        { say: 'The theorems are about `c` and the theory built from it. That `c` says what the KORE text says is the job of the [tie](/lean/tie).' },
        { say: 'Exactness speaks of possible steps.' },
        { say: 'Completeness starts from a correct list of results. Finding that list, and asking whether a run ends, are separate questions.' },
        { say: 'Where a definition fails `coreOK` or `FnHyp`, the theorems are silent about it.' },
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
