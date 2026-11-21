'use client'

// Part 1: what is claimed. Every pane quotes kcore-spec's test/Pins.lean, which restates each
// headline statement and fails to compile when the library's differs.

import { coreCommit, coreFile, coreFrozenAt, lineOf, slice, span } from '../data'
import { type Lesson, note } from '../lesson'
import { A, Arrow, Board, Box, Label, Rows, Svg } from '../viz'

const pins = coreFile('test/Pins.lean')

const theorems = slice(pins, 'example : ∀ (c : Semantics), c.coreOK = true → FnHyp c → SoundC c', 'c.coreOK = true → FnHyp c → ExactC c')
const soundC = slice(pins, 'example (c : Semantics) : SoundC c =', '(Γc c ⊧ (den c y.val ⇒ famEx c r σ)))')
const completeC = slice(pins, 'example (c : Semantics) (ref : OutFn) : CompleteC c ref =', '.fam r σ\' ∈ ref x.val)) := rfl')
const exactC = slice(pins, 'example (c : Semantics) : ExactC c =', 'KoreAML.sNext (den c y.val))))')
const coreOK = slice(pins, 'example (c : Semantics) : c.coreOK =', '(c.sortedOK &&')
const fnHyp = slice(pins, 'example (c : Semantics) : FnHyp c =', 'OpenDecided c ∧ OpenLaws c) := rfl')

const at = (src: typeof pins, needle: string) => lineOf(src, needle)

// Whether the statements below are the frozen ones, from core-manifest.toml's [tree].frozen_at.
const freeze = coreFrozenAt.length === 0
  ? `These are the statements at ${coreCommit}, before the release freeze: \`kcore/core-manifest.toml\` lists no frozen tree yet, so they may still change.`
  : `These are the statements at ${coreCommit}; the review cone was last frozen at ${coreFrozenAt[coreFrozenAt.length - 1]}.`

// The scene "Two readings of one definition".
const readings = (f: number) => (
  <Svg viewBox="0 0 520 470" label="A definition is written in KRS and compiled to a KORE text; a reader produces c, a Lean value, from the KORE text, and an account ties c back to it. c has two readings: the relation Step c, and the theory Γc c. The theorems relate them">
    <A show={f >= 4}>
      <Box x={260} y={24} text="KRS" tone={f === 4 ? 'on' : 'ghost'} dash={f !== 4} w={110} />
    </A>
    <A show={f >= 5}>
      <Arrow x1={260} y1={40} x2={260} y2={98} label="compiles to" dash />
      <Box x={260} y={116} text="a KORE text" tone={f === 5 ? 'on' : 'ghost'} dash={f !== 5} />
    </A>
    <A show={f >= 6}>
      <Arrow x1={260} y1={132} x2={260} y2={186} label={f >= 7 ? 'reader, tied sentence by sentence' : 'reader'} on={f === 6 || f === 7} />
    </A>
    <Box x={260} y={204} text="c : Semantics" aside="a Lean value" tone={f === 0 || f === 6 ? 'on' : 'plain'} />
    <A show={f >= 1}>
      <Arrow x1={220} y1={221} x2={130} y2={294} />
      <Box x={120} y={314} text="Step c x y" tone={f === 1 ? 'on' : 'plain'} />
      <Label x={120} y={350} anchor="middle" text="what a run does" tone="var(--muted)" />
    </A>
    <A show={f >= 2}>
      <Arrow x1={300} y1={221} x2={390} y2={294} />
      <Box x={400} y={314} text="Γc c" tone={f === 2 ? 'on' : 'plain'} />
      <Label x={400} y={350} anchor="middle" text="what the definition says" tone="var(--muted)" />
    </A>
    <A show={f >= 3}>
      <path d="M120 374 Q260 454 400 374" fill="none" stroke="var(--gold)" strokeWidth={2} />
      <Label x={260} y={444} anchor="middle" text="SoundC, CompleteC, ExactC" weight={600} />
    </A>
  </Svg>
)

// The scene "SoundC": a step from x to y, and the family of instances it lands in.
const sound = (f: number) => (
  <Svg viewBox="0 0 460 300" label="x steps to y by rule r under σ. Γc entails that x has a successor among the instances famEx r σ, and that y is one of them">
    <Box x={80} y={150} text="x" tone={f === 2 ? 'on' : 'plain'} w={60} />
    <A show={f >= 1}>
      <Arrow x1={112} y1={150} x2={240} y2={150} on={f === 1} />
      <Label x={176} y={176} anchor="middle" text="StepBy c r σ x y" size={10} isMono tone="var(--muted)" />
    </A>
    <A show={f >= 2}>
      <ellipse cx={340} cy={150} rx={95} ry={95} fill="var(--accent-tint)" stroke="var(--accent)" strokeDasharray="5 4" />
      <Label x={340} y={44} anchor="middle" text="famEx c r σ" isMono />
      <Label x={340} y={268} anchor="middle" text="instances of r's right side under σ" tone="var(--muted)" size={11} />
    </A>
    <Box x={340} y={150} text="y" tone={f === 3 ? 'on' : 'plain'} w={60} />
    <A show={f >= 4}>
      <Label x={340} y={196} anchor="middle" text="no ∃ on the right: the family is {y}" tone="var(--ink)" size={11} />
    </A>
  </Svg>
)

// The scene "CompleteC": every successor is in one of the outcomes ref lists.
const complete = (f: number) => (
  <Svg viewBox="0 0 460 320" label="ref lists outcomes at x: values and families. Γc with Γstep entails that every successor of x is in one of them; nothing else is a successor">
    <Box x={70} y={160} text="x" w={60} tone={f === 1 ? 'on' : 'plain'} />
    <A show={f >= 1}>
      <Arrow x1={102} y1={150} x2={300} y2={60} />
      <Arrow x1={102} y1={160} x2={300} y2={140} />
      <Arrow x1={102} y1={170} x2={290} y2={230} />
      <Box x={330} y={60} text="y₁" w={50} tone={f === 3 ? 'on' : 'plain'} />
      <Box x={330} y={140} text="y₂" w={50} tone={f === 3 ? 'on' : 'plain'} />
      <ellipse cx={340} cy={240} rx={55} ry={32} fill="var(--accent-tint)" stroke="var(--accent)" strokeDasharray="5 4" />
      <Label x={340} y={244} anchor="middle" text="fam r σ" isMono />
      <Label x={420} y={20} anchor="end" text="ref x" tone="var(--muted)" isMono />
    </A>
    <A show={f >= 2}>
      <path d="M102 185 L190 290" fill="none" stroke="var(--bad)" strokeWidth={1.6} strokeDasharray="5 4" />
      <Label x={200} y={302} text="any other successor: none, in every model" tone="var(--bad)" size={11} />
    </A>
  </Svg>
)

// The scene "Beside the headline": the other pinned statements.
const others = [
  { key: 'local', name: '`sound_at`, `complete_at`', says: 'the same entailments at one step, or at one state, without `FnHyp`: `sound_at` asks the open conditions of the clauses, and of the rules of a smaller priority that match, to be decided; `complete_at` asks that the evaluations the step at that state reads have results (`StepDecided`), and the clauses\' open conditions decided' },
  { key: 'cons', name: '`consistent_of`', says: '`Γc ∪ Γstep` has a model, from `coreOK` and five other hypotheses (`FnDet`, `FnSolves`, `ClausePreDecided`, `ClausePostDecided`, `OpenLaws`), not `FnHyp`' },
  { key: 'choice', name: '`has_model_choice`', says: 'any choice of edges that keeps every step by a rule without `∃` and one instance of each other application is exactly the edges of some model' },
  { key: 'closed', name: '`famEx_closed`, `completeC_closed`', says: 'for a rule without `∃`, the family is the successor itself; for rules that bind every variable, `CompleteC` lists values only' },
  { key: 'exec', name: '`CExec.run_exact`, `CExec.step_iff_at`', says: 'for a definition the executor accepts (`execReady`: among others, every rule\'s left side binds every variable) and whose functions are deterministic (`FnDet`): at a fuel where nothing ran out, its list is exactly `Step`\'s successors, and the soundness and completeness entailments hold for it, over `Γ`' },
  { key: 'reg', name: '`registry_conservative`, `exact_own`', says: 'drop the axioms that name the library sorts and hooks a decided check passes: each model of what is left extends to a model of the whole theory, and `Step` is still exactly its possible edges; from `coreOK` and `FnHyp`, and only where every clause\'s premise predicate is `⊤` (`clausesPreTop`)' },
  { key: 'imp', name: 'row imp (PinsKimp.lean)', says: 'IMP, for every interpretation of its hooks: a model exists, `sound_at`, `complete_at`, `run_exact`, and the claim `sum-spec` as an all-path statement, proved' },
  { key: 'kk', name: 'row KORE in K (PinsKk.lean)', says: 'kore.k\'s `succs` function against `Step`: `succs_sound`, `succs_stuck`, `succs_complete`' },
] as const

const othersTable = (f: number) => (
  <Rows
    head={['Statement', 'What it says']}
    rows={others.map((o, i) => ({ key: o.key, cells: [<code key="n">{o.name.replace(/`/g, '')}</code>, o.says.replace(/`/g, '')], state: i === f ? 'cur' : f >= 0 && i > f ? 'faded' : undefined }))}
  />
)

// The scene "What the theorems do not say".
const limits = [
  { key: 'text', text: 'They are about Γc, built from c, not about the KORE text. The text meets c through the tie, sentence by sentence, in a stated direction.' },
  { key: 'exact', text: 'ExactC: an edge is possible in some model, not present in every model.' },
  { key: 'algo', text: 'CompleteC: whatever ref meets OutIs is complete. It does not compute ref, and says nothing of termination.' },
  { key: 'undef', text: 'An undefined result, a stuck state, and a run that never ends are three different things.' },
  { key: 'paths', text: 'An all-path claim speaks of complete paths: finite, ending where no step applies. A run that goes on forever is no such path, and the claim says nothing of it.' },
  { key: 'hyp', text: 'FnHyp is sufficient, not necessary. A definition that fails it is not shown wrong; the theorems say nothing of it.' },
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
        { say: 'From the same `c`, Lean builds a theory `Γc c` in matching logic: axioms for its constructors, functions, rules and more. This is the logical reading: what the definition says.' },
        { say: 'The headline theorems say that the two readings agree.' },
        { say: 'Where does `c` come from? A definition is first written in a higher-level language, such as KRS.' },
        { say: 'It compiles to ==KORE==, an intermediate representation for language definitions: a plain-text file of sorts, symbols and axioms, written in the syntax of matching logic.' },
        { say: 'A reader produces `c` from the KORE text.' },
        { say: 'A separate account ties `c` back to the KORE text, sentence by sentence (a later lesson). The compiler from KRS to KORE is not part of what is proved: the claims start from the KORE text.' },
      ],
    },
    {
      id: 'three',
      title: 'Three theorems, two hypotheses',
      panes: [{ id: 'p', label: 'test/Pins.lean', source: theorems, lang: 'lean' }],
      frames: [
        { say: `This is the file to audit: \`test/Pins.lean\` writes out each statement in full. \`example : T := @name\` compiles only if the library's theorem \`name\` has exactly the type \`T\`, so a change to what a theorem says breaks this file. ${freeze}`, hl: { p: span(theorems, 'SoundC c := @sound_hyp', 'ExactC c := @exact_hyp') } },
        { hl: { p: [at(theorems, 'SoundC c := @sound_hyp')] }, notes: [note('p', at(theorems, 'SoundC c := @sound_hyp'), 'for every semantics `c`', '∀ (c : Semantics)')] },
        { hl: { p: [at(theorems, 'SoundC c := @sound_hyp')] }, notes: [note('p', at(theorems, 'SoundC c := @sound_hyp'), 'a check Lean computes on `c`: five decidable conditions', 'c.coreOK = true')] },
        { hl: { p: [at(theorems, 'SoundC c := @sound_hyp')] }, notes: [note('p', at(theorems, 'SoundC c := @sound_hyp'), 'a statement about the functions of `c`: a proposition, which Lean does not compute', 'FnHyp c')] },
        { hl: { p: [at(theorems, 'SoundC c := @sound_hyp')] }, notes: [note('p', at(theorems, 'SoundC c := @sound_hyp'), 'what `Step` does, `Γc` entails', 'SoundC c')] },
        { hl: { p: [at(theorems, 'CompleteC c ref := @complete_hyp')] }, notes: [note('p', at(theorems, 'CompleteC c ref := @complete_hyp'), 'for every `ref`: a list of outcomes at each state', '(ref : OutFn)'), note('p', at(theorems, 'CompleteC c ref := @complete_hyp'), 'if `ref` lists the outcomes, nothing else is a successor', 'CompleteC c ref')] },
        { hl: { p: [at(theorems, 'ExactC c := @exact_hyp')] }, notes: [note('p', at(theorems, 'ExactC c := @exact_hyp'), 'a step exists exactly where some model allows it', 'ExactC c')] },
      ],
    },
    {
      id: 'sound',
      title: 'SoundC',
      panes: [{ id: 'p', label: 'test/Pins.lean', source: soundC, lang: 'lean' }],
      visual: sound,
      frames: [
        { hl: { p: [at(soundC, '∃ (M : Type)')] }, notes: [note('p', at(soundC, '∃ (M : Type)'), '`Γc` with the step\'s closure `Γstep` has a model, so the theory is not contradictory and what it entails is not vacuous', '∃ (M : Type)')] },
        { hl: { p: [at(soundC, 'StepBy c r σ x y')] }, notes: [note('p', at(soundC, 'StepBy c r σ x y'), 'every step from `x` to `y`, by rule `r` under substitution `σ`', 'StepBy c r σ x y')] },
        { hl: { p: [at(soundC, 'KoreAML.sNext (famEx c r σ)')] }, notes: [note('p', at(soundC, 'KoreAML.sNext (famEx c r σ)'), '`•φ`: has a successor in `φ`', 'KoreAML.sNext'), note('p', at(soundC, 'KoreAML.sNext (famEx c r σ)'), 'the instances of `r`\'s right side, each variable fixed to its value under `σ` except those the right side binds by `∃`', 'famEx c r σ')] },
        { hl: { p: [at(soundC, '(den c y.val ⇒ famEx c r σ)')] }, notes: [note('p', at(soundC, '(den c y.val ⇒ famEx c r σ)'), 'and `y` is one of those instances', 'den c y.val ⇒ famEx c r σ')] },
        { say: 'Why a family and not `y` itself? A rule may bind a variable of its right side by an existential (`?X` in K), and then any value of the family is a correct result. For a rule without one, `famEx_closed` (also pinned) proves the family is `y` alone, so the claim reads `Γc ⊧ x ⇒ •y`. It needs a side condition on clauses that `FnHyp` provides.' },
        { say: 'Note the theory: both entailments are from `Γc` alone. Soundness does not need `Γstep`, the axiom that a state has no successors beyond those the rules give.' },
      ],
    },
    {
      id: 'complete',
      title: 'CompleteC',
      panes: [{ id: 'p', label: 'test/Pins.lean', source: completeC, lang: 'lean' }],
      visual: complete,
      frames: [
        { hl: { p: span(completeC, 'CompleteC c ref =', 'KoreAML.allNext') }, notes: [note('p', at(completeC, 'OutIs c ref →'), 'a conditional: only for a `ref` that lists exactly the right outcomes', 'OutIs c ref →')] },
        { hl: { p: [at(completeC, 'KoreAML.allNext')] }, notes: [note('p', at(completeC, 'KoreAML.allNext'), '`◦φ`: every successor is in `φ`', 'KoreAML.allNext'), note('p', at(completeC, 'KoreAML.allNext'), 'the disjunction of the outcomes `ref` lists at `x`', 'KoreAML.disjList')] },
        { say: 'Here the theory is `Γc ∪ Γstep`. Without the closure axiom, `Γc` says which successors `x` has, but not that it has no others. With an empty list the disjunction is `⊥`: `x` has no successor in any model. That is how `CompleteC` says a state is stuck.' },
        { hl: { p: span(completeC, '(∀ y, .val y ∈ ref x.val', 'r.opens = [] ∧ StepBy c r σ x ⟨y, hy⟩) ∧') }, notes: [note('p', at(completeC, '(∀ y, .val y ∈ ref x.val'), 'the values in the list: exactly `Step`\'s successors by the rules whose left side binds every variable', '.val y ∈ ref x.val')] },
        { hl: { p: span(completeC, '(∀ r σ, .fam r σ ∈ ref x.val', '.fam r σ\' ∈ ref x.val)) := rfl') }, notes: [note('p', at(completeC, '(∀ r ∈ c.rules, r.opens ≠ []'), 'a rule whose left side leaves a variable open may have infinitely many successors: the list holds one family per match that no rule of a smaller priority blocks', 'r.opens ≠ []')] },
        { say: '`CompleteC` is not an algorithm. It does not say that such a `ref` can be computed, or that a run ends. It says that a `ref` meeting `OutIs` is complete. For definitions whose rules bind every variable there are no families, and the executor below computes the list wherever its fuel does not run out.' },
      ],
    },
    {
      id: 'exact',
      title: 'ExactC',
      panes: [{ id: 'p', label: 'test/Pins.lean', source: exactC, lang: 'lean' }],
      frames: [
        { hl: { p: span(exactC, 'ExactC c', 'KoreAML.sNext (den c y.val))))') }, notes: [note('p', at(exactC, 'Step c x y ↔'), 'a step from `x` to `y` exactly when', 'Step c x y ↔'), note('p', at(exactC, '(I ⊧ᴵP (Γc c ∪ Γstep c))'), 'some model `I` of `Γc ∪ Γstep` where `x ⇒ ¬•y` fails: in `I`, `x` can step to `y`', '¬ (I ⊧ᴵ')] },
        { say: 'This is exactness of ==possible== edges. For a rule with an existential, each model may pick its own instance, so no single model need have every edge `Step` has. `has_model_choice` makes this precise: any choice of edges that keeps one instance of each application is the edge set of some model.' },
      ],
    },
    {
      id: 'hyp',
      title: 'What the theorems assume',
      panes: [
        { id: 'k', label: 'coreOK', source: coreOK, lang: 'lean' },
        { id: 'h', label: 'FnHyp', source: fnHyp, lang: 'lean' },
      ],
      frames: [
        { hl: { k: span(coreOK, 'c.coreOK =', '(c.sortedOK &&') }, notes: [note('k', at(coreOK, '(c.sortedOK &&'), 'five conjuncts: sorts and shapes, conditions that keep the theory satisfiable, names and numbering, overloads. Lean computes the answer for a given `c`')] },
        { hl: { h: [at(fnHyp, '∃ r, Eval c fn.label vs r')] }, notes: [note('h', at(fnHyp, '∃ r, Eval c fn.label vs r'), 'every function has a result at every argument list of its sorts: a value, or undefined', '∃ r, Eval c fn.label vs r')] },
        { hl: { h: [at(fnHyp, 'fn.total = true')] }, notes: [note('h', at(fnHyp, 'fn.total = true'), 'a function declared `[total]` has a value', '(some v)')] },
        { hl: { h: span(fnHyp, 'ClausesAgree c fn', 'MatchIndependent c cl') }, notes: [note('h', at(fnHyp, 'ClausesAgree c fn'), 'two competing clauses that both decide give one result', 'ClausesAgree'), note('h', at(fnHyp, 'MatchIndependent c cl'), 'two matches of one clause give one result', 'MatchIndependent')] },
        { hl: { h: [at(fnHyp, 'OpenDecided c ∧ OpenLaws c')] }, notes: [note('h', at(fnHyp, 'OpenDecided c ∧ OpenLaws c'), 'a condition over variables the patterns leave open is met by some values or refuted by `Γc`; the interpretation obeys the laws the text writes for its open generators', 'OpenDecided c ∧ OpenLaws c')] },
        { say: '`FnHyp` is a proposition, not a check Lean computes. A row may leave it as the hypothesis it is: row imp keeps `sound_hyp` and `complete_hyp` stated with `FnHyp`, and proves the local forms (`sound_at`, `complete_at`) outright, which ask less. `FnHyp` is a sufficient condition, not a necessary one: a definition that fails it is not shown wrong.' },
      ],
    },
    {
      id: 'beside',
      title: 'Beside the headline',
      visual: othersTable,
      frames: [
        { say: 'Pins.lean holds more than the three. The local forms ask less of the definition than `FnHyp`.' },
        { say: '`consistent_of` gives the model on its own, from different hypotheses.' },
        { say: '`has_model_choice` says how much freedom the models have.' },
        { say: 'Two more show where the families are not needed: for a rule without an existential, and for definitions whose rules bind every variable.' },
        { say: 'The executor\'s theorem connects a program to `Step`: where its fuel did not run out, its successor list is exact. Note its theory is `Γ`, not `Γc`.' },
        { say: 'The registry family: some axioms of `Γc ∪ Γstep` name library sorts and hooks. Removing those that pass a decided check loses nothing. This is proved only where every clause\'s premise predicate is `⊤`.' },
        { say: 'Two rows apply all this to real definitions. Row imp is a small imperative language, IMP, read from its KORE text, with a proved all-path claim.' },
        { say: 'Row KORE in K is a semantics of KORE itself, written as a definition, whose step function is proved against `Step`.' },
        { say: 'Not in the set: the declarations named with `₀` in Pins.lean. These are the forms for plain definitions; no root of the review cone reaches them.' },
      ],
    },
    {
      id: 'not',
      title: 'What they do not say',
      visual: limitsBoard,
      frames: [
        { say: 'The theorems are about `Γc`, which Lean builds from `c`. Whether `Γc` says what the KORE text says is the job of the tie, a later lesson. The tie assigns each class of sentence a direction, and some are only entailed or read more weakly.' },
        { say: 'Possible edges, not forced ones.' },
        { say: 'A specification of a list, not a program that computes it.' },
        { say: 'A function call can be undefined. A state where no rule applies is stuck: it has no successor. A run can go on forever. Each theorem is precise about which of these it speaks of.' },
        { say: 'Row imp\'s claim (`AllPath`) says that every complete path from the left side passes through the right side. A complete path (`CPath`) is a finite list of states that ends at one with no successor. A run that never ends gives no complete path, so the claim does not constrain it.' },
        { say: 'And everything rests on the hypotheses. Where they fail, the theorems are silent, not refuted.' },
      ],
    },
  ],
  quiz: [
    {
      q: 'A rule whose right side binds `?Y` by an existential steps `x` to `y`. What does `SoundC` give?',
      options: ['Γc ⊧ x ⇒ •y', 'Γc ⊧ x has a successor among the instances, and Γc ⊧ y is one of them', 'every model of Γc has the edge x → y'],
      answer: 1,
      why: 'For such a rule the result is any member of a family; `famEx` is that family. Only for a rule without an existential does it collapse to `y` (`famEx_closed`).',
    },
    {
      q: '`OutIs c ref` holds and `ref x = []`. What follows?',
      options: ['the run from x never ends', 'x has no successor in any model of Γc ∪ Γstep', 'nothing: ref is a guess'],
      answer: 1,
      why: 'The disjunction of no outcomes is ⊥, and `◦⊥` says every successor is in the empty set: there is none.',
    },
    {
      q: 'Which statement needs `Γstep` beside `Γc` for its entailment?',
      options: ['SoundC', 'CompleteC', 'both'],
      answer: 1,
      why: 'Saying there are no other successors needs the closure axiom. Soundness only says some successor exists.',
    },
  ],
  checked: [
    'Every pane is quoted from kcore-spec\'s `test/Pins.lean` at the commit above. That file restates each statement in full and fails to compile if the library\'s statement differs. It also checks that each theorem uses exactly the axioms `propext`, `Classical.choice` and `Quot.sound`. The course quotes the file; it did not build it.',
  ],
}
