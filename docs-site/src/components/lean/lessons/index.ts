// The course, in order. Each page under pages/lean names one of these lessons by its id.

import { type Lesson, sourceAt } from '../lesson'
import { overview } from './overview'
import { claims1 } from './p1-claims'
import { definition2 } from './p2-definition'
import { koreToLean3 } from './p3-kore-to-lean'
import { rows8, statements6, step4, theory5, tie7 } from './planned'

export const course: readonly Lesson[] = [overview, claims1, definition2, koreToLean3, step4, theory5, statements6, tie7, rows8]

// A note names a line and perhaps a token by value. Only a lesson's first frame is rendered when the
// site is built, so they are checked here: a stale annotation fails the build, not one frame of a page.
for (const lesson of course) {
  for (const scene of lesson.scenes) {
    scene.frames.forEach((frame, at) => {
      for (const n of frame.notes ?? []) {
        const where = `lean lessons: ${lesson.id}/${scene.id} frame ${at}`
        const pane = scene.panes?.find((p) => p.id === n.pane)
        if (!pane) throw new Error(`${where}: a note names no pane of the scene: ${n.pane}`)
        const src = sourceAt(scene, pane, at)
        const row = src.text.split('\n')[n.line - src.start]
        if (row === undefined) throw new Error(`${where}: ${src.file} has no line ${n.line}`)
        if (n.token && !row.includes(n.token)) throw new Error(`${where}: line ${n.line} of ${src.file} has no ${JSON.stringify(n.token)}: ${row}`)
      }
    })
  }
}
