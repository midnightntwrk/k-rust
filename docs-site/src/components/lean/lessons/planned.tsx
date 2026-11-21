'use client'

// The lessons not written yet: each a real page with one scene that lists what it will cover, so a
// lesson that refers to one links to its page instead of saying "a later lesson".

import { coreCommit } from '../data'
import type { Lesson } from '../lesson'
import { subs } from '../sub'
import { Board } from '../viz'

function planned(id: string, number: number, title: string, covers: readonly string[]): Lesson {
  return {
    id,
    title,
    number,
    against: coreCommit,
    scenes: [
      {
        id: 'planned',
        title: 'Not written yet',
        visual: () => <Board big cols={1} columns={[{ title: 'This lesson will cover', items: covers.map((c, i) => ({ key: String(i), text: subs(c) })) }]} />,
        frames: [{ say: 'This lesson is not written yet. The list shows what it will cover.' }],
      },
    ],
  }
}

export const definition2 = planned('definition', 2, 'One definition, end to end', [
  'The running example as a KORE text: one sentence of each kind (sort, symbol, axiom, rule).',
  'The same definition as a Lean value c : Semantics.',
  'How each part of the KORE text becomes a part of c.',
])

export const step3 = planned('step', 3, 'What a step is', [
  'Matching a pattern against a value.',
  'Evaluating a function: a value, or undefined.',
  'Step and StepBy: a rule applies, and no rule of a smaller priority does (NotApplies).',
  'Outcomes: values, and families for rules that leave a variable open.',
])

export const theory4 = planned('theory', 4, 'The theory Γ', [
  'Matching logic, as far as the statements use it: patterns, models, Γ ⊧ φ.',
  'Every KORE connective and the matching-logic pattern it becomes, with binders, sorts and fixed points.',
  'The seven parts of Γ; Γ_c and the step\'s closure Γ_step.',
])

export const statements5 = planned('statements', 5, 'The headline statements in depth', [
  'Each headline statement in its exact Lean text, as the library\'s tests pin it, read line by line.',
  'SoundC and the results a rule allows (famEx), CompleteC and the list it is given (OutIs), ExactC.',
  'coreOK and FnHyp, each condition in words.',
  'The other pinned statements: the local forms, consistency from other hypotheses, the choice of models, the executor, the registry.',
])

export const tie6 = planned('tie', 6, 'The tie: c and the KORE text', [
  'How Lean compares c with the KORE text, sentence by sentence.',
  'The classes of sentence and the direction each is read in.',
  'Real sentences of the two rows, and the construct table as evidence.',
])

export const rows7 = planned('rows', 7, 'The two rows', [
  'Row imp: a small imperative language, and its proved all-path claim.',
  'Row KORE in K: a semantics of KORE itself, and its step function proved against Step.',
])
