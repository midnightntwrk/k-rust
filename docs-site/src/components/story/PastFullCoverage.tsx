'use client'

// Scene: complementary ways to measure and grow the corpus beyond rule coverage.

import { Stage, usePlayer } from './player'
import styles from './Story.module.css'

const bands: { name: string; what: string; caption: string }[] = [
  {
    name: 'Rule coverage',
    what: 'Every rule fired at least once. The floor, not the goal.',
    caption: 'Coverage is the floor: every rule fired at least once.',
  },
  {
    name: 'Mutation testing',
    what: 'Asks whether the corpus would notice if the specification were wrong: its rules, or its syntax.',
    caption: 'First, propose a meaningful mistake and add a test that catches it.',
  },
  {
    name: 'Pattern coverage',
    what: 'Checks whether the corpus exercises chosen patterns across values, states, or several parts of the specification.',
    caption: 'Next, check for patterns of interest and add tests for the ones missing from the corpus.',
  },
  {
    name: 'Fuzzing',
    what: 'Searches inputs that reach a chosen target of the specification, or that drive an external implementation to an extreme such as peak memory.',
    caption: 'Then, fuzz the specification for a chosen target, or an implementation for an objective, and keep what it finds as a test.',
  },
  {
    name: 'Negative cases',
    what: 'Programs the specification must reject, which catch a grammar that accepts too much and an implementation that accepts malformed input.',
    caption: 'Finally, add the programs that must be rejected, so the corpus also tests what the specification refuses.',
  },
]

const phases = [
  { upto: bands.length - 1, caption: 'Coverage is where measuring a corpus starts. These tools ask different questions about what your tests exercise and what they would catch.' },
  ...bands.map((band, index) => ({ upto: index, caption: band.caption })),
]

export function PastFullCoverage() {
  const player = usePlayer(phases.length, 3400)
  const phase = phases[player.at]
  return (
    <Stage player={player} caption={phase.caption}>
      <div className={styles.bands}>
        {bands.map((band, index) => (
          <div key={band.name} className={`${styles.band} ${index === 0 ? styles.floor : ''} ${index > phase.upto ? styles.dim : ''}`}>
            <span className={styles.name}>{band.name}</span>
            <span className={styles.what}>{band.what}</span>
          </div>
        ))}
      </div>
    </Stage>
  )
}
