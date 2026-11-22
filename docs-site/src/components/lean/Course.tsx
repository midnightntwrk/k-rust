'use client'

// The Lean course: one lesson on one stage. One timeline runs through all of a lesson's scenes:
// Play moves on at once and keeps going, at a pace set by how much there is to read, and stops at a
// question; Space, ← and → work anywhere on the page. A lesson's end section appears once its last
// frame has been reached.

import '@fontsource/ibm-plex-sans/400.css'
import '@fontsource/ibm-plex-sans/500.css'
import '@fontsource/ibm-plex-sans/600.css'
import '@fontsource/ibm-plex-sans-condensed/500.css'
import '@fontsource/ibm-plex-sans-condensed/600.css'
import '@fontsource/ibm-plex-mono/400.css'
import '@fontsource/ibm-plex-mono/500.css'
import '@fontsource/ibm-plex-mono/600.css'

import { type CSSProperties, Fragment, type ReactNode, useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react'
import { Link as WakuLink } from 'waku'

import type { Source } from './data'
import { course } from './lessons'
import { spoken, subs } from './sub'
import { type Ask, type Frame, type Lang, type Lesson, type Note, type Pane, type Scene, sourceAt } from './lesson'
import styles from './Course.module.css'

// The `vocs` entry re-exports every vocs component, among them Cards (which imports the whole
// lucide, simple-icons and vscode-icons sets) and Sandbox (Sandpack, CodeMirror, sucrase); a client
// component that imports from it loads all of them in the browser under the dev server, which does
// not tree-shake. Every link here is an absolute site path, which waku's Link serves directly.
function Link(props: { to: string; className?: string; children: ReactNode; 'aria-current'?: 'page' }): ReactNode {
  return <WakuLink {...props} to={props.to as never} unstable_prefetchOnEnter />
}

// ---- narration markup ------------------------------------------------------------------------

const token = /`[^`]+`|\*\*[^*]+\*\*|==[^=]+==|\[[^\]]+\]\([^)\s]+\)/g

export function Md({ text }: { text: string }): ReactNode {
  const out: ReactNode[] = []
  let at = 0
  for (const match of text.matchAll(token)) {
    const t = match[0]
    if (match.index > at) out.push(<Fragment key={`p${at}`}>{subs(text.slice(at, match.index))}</Fragment>)
    const key = match.index
    if (t.startsWith('`')) out.push(<code key={key}>{t.slice(1, -1)}</code>)
    else if (t.startsWith('**')) out.push(<strong key={key}>{subs(t.slice(2, -2))}</strong>)
    else if (t.startsWith('==')) out.push(<span key={key} className={styles.k}><Md text={t.slice(2, -2)} /></span>)
    else {
      const [, label, href] = /^\[([^\]]+)\]\(([^)]+)\)$/.exec(t)!
      out.push(/^https?:/.test(href) ? <a key={key} href={href} target="_blank" rel="noreferrer">{label}</a> : <Link key={key} to={href}>{label}</Link>)
    }
    at = match.index + t.length
  }
  if (at < text.length) out.push(<Fragment key={`p${at}`}>{subs(text.slice(at))}</Fragment>)
  return out
}

// ---- a small highlighter: K, KRS and KORE have no grammar in the site's highlighter ---------------

const keywords: Partial<Record<Lang, ReadonlySet<string>>> = {
  k: new Set(['module', 'endmodule', 'syntax', 'rule', 'configuration', 'imports', 'requires', 'context', 'owise', 'function', 'symbol']),
  krs: new Set(['pub', 'fn', 'enum', 'struct', 'impl', 'use', 'for', 'self', 'Self', 'let', 'match', 'where']),
  kore: new Set(['module', 'endmodule', 'sort', 'symbol', 'axiom', 'hooked-sort', 'hooked-symbol', 'import']),
  lean: new Set([
    'def', 'theorem', 'inductive', 'structure', 'where', 'abbrev', 'private', 'noncomputable', 'by', 'fun', 'match', 'with', 'if', 'then', 'else', 'let', 'have',
    'obtain', 'exact', 'rcases', 'import', 'open', 'namespace', 'end', 'instance', 'deriving', 'mutual', 'section', 'variable', 'exfalso', 'intro', 'cases', 'simp',
    'termination_by', 'structural', 'decide', 'notation', 'axiom', 'sorry', 'Prop', 'Type', 'at', 'show', 'from',
  ]),
}

function tokens(line: string, lang: Lang, inBlock: boolean): { nodes: ReactNode[]; inBlock: boolean } {
  const nodes: ReactNode[] = []
  if (lang === 'none') return { nodes: [line ? subs(line) : ' '], inBlock: false }
  if (lang === 'goal') {
    const turn = line.indexOf('⊢')
    if (turn < 0) return { nodes: [line || ' '], inBlock: false }
    return { nodes: [line.slice(0, turn), <span key="t" className={styles.tkTurn}>{line.slice(turn)}</span>], inBlock: false }
  }
  const words = keywords[lang]!
  const comment = lang === 'lean' ? '--' : lang === 'k' || lang === 'krs' ? '//' : '\u0000'
  let i = 0
  let plain = ''
  const flush = () => {
    if (plain) nodes.push(plain)
    plain = ''
  }
  while (i < line.length) {
    if (inBlock) {
      const close = line.indexOf('-/', i)
      const stop = close < 0 ? line.length : close + 2
      nodes.push(<span key={i} className={styles.tkCom}>{line.slice(i, stop)}</span>)
      i = stop
      inBlock = close < 0
      continue
    }
    if (lang === 'lean' && line.startsWith('/-', i)) {
      flush()
      inBlock = true
      continue
    }
    if (lang === 'kore' && line.startsWith('/*', i)) {
      const close = line.indexOf('*/', i + 2)
      const stop = close < 0 ? line.length : close + 2
      flush()
      nodes.push(<span key={i} className={styles.tkCom}>{line.slice(i, stop)}</span>)
      i = stop
      continue
    }
    if (line.startsWith(comment, i)) {
      flush()
      nodes.push(<span key={i} className={styles.tkCom}>{line.slice(i)}</span>)
      break
    }
    const c = line[i]
    if (c === '"') {
      let j = i + 1
      while (j < line.length && line[j] !== '"') j += line[j] === '\\' ? 2 : 1
      flush()
      nodes.push(<span key={i} className={styles.tkStr}>{line.slice(i, j + 1)}</span>)
      i = j + 1
      continue
    }
    if (/[0-9]/.test(c) && (i === 0 || /[\s([,=]/.test(line[i - 1]))) {
      let j = i + 1
      while (j < line.length && /[0-9_]/.test(line[j])) j += 1
      if (j >= line.length || !/[A-Za-z]/.test(line[j])) {
        flush()
        nodes.push(<span key={i} className={styles.tkNum}>{line.slice(i, j)}</span>)
        i = j
        continue
      }
    }
    if (/[A-Za-z_]/.test(c)) {
      let j = i + 1
      while (j < line.length && /[A-Za-z0-9_'.-]/.test(line[j])) j += 1
      const word = line.slice(i, j)
      if (words.has(word)) {
        flush()
        nodes.push(<span key={i} className={styles.tkKw}>{word}</span>)
      } else plain += word
      i = j
      continue
    }
    if (lang === 'lean' && /[⇒∀∃↔→←∧∨¬≠≤⊧]/.test(c)) {
      flush()
      nodes.push(<span key={i} className={styles.tkOp}>{c}</span>)
      i += 1
      continue
    }
    plain += c
    i += 1
  }
  flush()
  return { nodes: nodes.length ? nodes : [' '], inBlock }
}

// ---- code panes ------------------------------------------------------------------------------

const reduced = () => typeof window !== 'undefined' && window.matchMedia('(prefers-reduced-motion: reduce)').matches

/** A line of code with the given tokens marked. */
function markedLine(row: string, lang: Lang, inBlock: boolean, marks: readonly string[]): ReactNode {
  if (marks.length === 0) return tokens(row, lang, inBlock).nodes
  const ranges = marks.map((m) => ({ at: row.indexOf(m), end: row.indexOf(m) + m.length })).sort((x, y) => x.at - y.at)
  const out: ReactNode[] = []
  let at = 0
  let state = inBlock
  const piece = (text: string) => {
    const t = tokens(text, lang, state)
    state = t.inBlock
    return t.nodes
  }
  ranges.forEach((r, i) => {
    if (r.at < at) return
    if (r.at > at) out.push(<Fragment key={`b${i}`}>{piece(row.slice(at, r.at))}</Fragment>)
    out.push(<mark key={`m${i}`} className={styles.tokenMark}>{piece(row.slice(r.at, r.end))}</mark>)
    at = r.end
  })
  if (at < row.length) out.push(<Fragment key="rest">{piece(row.slice(at))}</Fragment>)
  return out
}

function NoteRow({ note, row, below, leaving, measure }: { note: Note; row: string; below: boolean; leaving: boolean; measure?: boolean }) {
  // Under its token, or level with the code it captions; a long line wraps, so the offset is capped.
  // In code the offset is counted in characters; in prose, whose font is not monospaced, it is
  // measured from where the token (or the line's first character) is drawn.
  const col = note.token ? row.indexOf(note.token) : row.length - row.trimStart().length
  const pad = useRef<HTMLDivElement>(null)
  const [px, setPx] = useState<number | null>(null)
  useLayoutEffect(() => {
    const el = pad.current
    if (!measure || !el) return
    const text = el.closest(`.${styles.body}`)?.querySelector<HTMLElement>(`[data-line="${note.line}"] > span:last-child`)
    if (!text) return
    let x: number | undefined
    if (note.token) {
      x = [...text.querySelectorAll(`.${styles.tokenMark}`)].find((m) => m.textContent === note.token)?.getBoundingClientRect().left
    } else {
      const walk = document.createTreeWalker(text, NodeFilter.SHOW_TEXT)
      for (let n = walk.nextNode(); n && x === undefined; n = walk.nextNode()) {
        const i = (n.textContent ?? '').search(/\S/)
        if (i < 0) continue
        const r = document.createRange()
        r.setStart(n, i)
        r.setEnd(n, i + 1)
        x = r.getBoundingClientRect().left
      }
    }
    if (x !== undefined) setPx(Math.max(0, x - el.getBoundingClientRect().left + (px ?? 0)))
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [measure, note.line, note.token, row])
  const offset = measure ? `min(${px ?? 0}px, 55%)` : `min(${col}ch, 55%)`
  // The row opens (and closes) its height, so the code around it slides instead of jumping.
  return (
    <div className={`${styles.noteOpen} ${leaving ? styles.noteClose : ''}`} role={leaving ? undefined : 'note'} aria-hidden={leaving || undefined}>
      <div className={styles.noteClip}>
        <div className={styles.noteRow}>
          <span />
          <div ref={pad} style={{ marginLeft: offset }}>
            <div className={`${styles.note} ${below ? styles.noteBelow : styles.noteAbove}`}><Md text={note.text} /></div>
          </div>
        </div>
      </div>
    </div>
  )
}

const noteKey = (n: Note) => `${n.line}|${n.token ?? ''}|${n.text}`
const closeMs = 260

/** The notes a pane just dropped, kept for as long as they take to close. */
function useLeaving(notes: readonly Note[]): readonly Note[] {
  const [leaving, setLeaving] = useState<readonly Note[]>([])
  const before = useRef(notes)
  const sig = notes.map(noteKey).join('\n')
  useLayoutEffect(() => {
    const now = new Set(notes.map(noteKey))
    const gone = before.current.filter((n) => !now.has(noteKey(n)))
    before.current = notes
    setLeaving(reduced() ? [] : gone)
    if (!gone.length) return
    const timer = window.setTimeout(() => setLeaving([]), closeMs)
    return () => window.clearTimeout(timer)
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [sig])
  return leaving
}

function PaneView({ pane, source, lines, notes }: { pane: Pane; source: Source; lines: readonly number[]; notes: readonly Note[] }) {
  const box = useRef<HTMLDivElement>(null)
  // The first and last lines the frame is about, highlighted or annotated: their notes must be in
  // view too (a frame may annotate without highlighting).
  const about = [...lines, ...notes.map((n) => n.line)]
  const first = about.length ? Math.min(...about) : undefined
  const last = about.length ? Math.max(...about) : undefined
  const noteSig = notes.map(noteKey).join('\n')
  useEffect(() => {
    const el = box.current
    if (!el || first === undefined || last === undefined) return
    // From just below the line before the first (so a caption above it counts) to just above the
    // line after the last (so the notes under it count). Notes open their height as they appear,
    // so this is measured again once they have opened.
    const fit = (behavior: ScrollBehavior) => {
      const at = (line: number) => el.querySelector<HTMLElement>(`[data-line="${line}"]`)
      const before = at(first - 1)
      const top = before ? before.offsetTop + before.offsetHeight : 0
      const after = at(last + 1)
      const bottom = after ? after.offsetTop : el.scrollHeight
      let target = top - 80
      if (target + el.clientHeight < bottom + 16) target = Math.min(top - 8, bottom + 16 - el.clientHeight)
      el.scrollTo({ top: Math.max(0, target), behavior })
    }
    fit(reduced() ? 'auto' : 'smooth')
    const timer = window.setTimeout(() => fit(reduced() ? 'auto' : 'smooth'), closeMs + 60)
    return () => window.clearTimeout(timer)
  }, [first, last, source, noteSig])
  const rows = useMemo(() => source.text.split('\n'), [source])
  const states = useMemo(() => {
    let inBlock = false
    return rows.map((row) => {
      const before = inBlock
      inBlock = tokens(row, pane.lang ?? 'lean', inBlock).inBlock
      return before
    })
  }, [rows, pane.lang])
  const set = new Set(lines)
  // A caption goes above the block of highlighted lines its line belongs to.
  const blockStart = (line: number) => {
    let at = line
    while (set.has(at) && set.has(at - 1)) at -= 1
    return at
  }
  const leaving = useLeaving(notes)
  type Shown = { n: Note; leaving: boolean }
  const captions = new Map<number, Shown[]>()
  const pointers = new Map<number, Shown[]>()
  for (const shown of [...notes.map((n) => ({ n, leaving: false })), ...leaving.map((n) => ({ n, leaving: true }))]) {
    const n = shown.n
    const into = n.token ? pointers : captions
    const key = n.token ? n.line : blockStart(n.line)
    into.set(key, [...(into.get(key) ?? []), shown])
  }
  return (
    <figure className={`${styles.pane} ${set.size ? styles.dimming : ''} ${pane.prose ? styles.prose : ''}`}>
      <figcaption className={styles.ph}>
        <span>{subs(pane.label)}</span>
        {!pane.prose && <span>{source.pieces ? `pieces of ${source.file} ${source.start}–${source.end}` : source.file}{source.pieces ? '' : source.start > 1 ? ` ${source.start}–${source.start + rows.length - 1}` : ''}</span>}
      </figcaption>
      {/* The gutter grows with the number of digits of the last line number, so a number never wraps. */}
      <div className={styles.body} ref={box} style={{ '--gutter': pane.prose ? '16px' : `${Math.max(44, String(source.start + rows.length - 1).length * 8 + 14)}px` } as CSSProperties}>
        {rows.map((raw, i) => {
          const line = source.start + i
          // In prose, a line written "# …" is a heading.
          const heading = pane.prose && raw.startsWith('# ')
          const row = heading ? raw.slice(2) : raw
          const marks = (pointers.get(line) ?? []).filter((x) => !x.leaving).map((x) => x.n.token!)
          // A wrapped line continues further in than the code's own indentation.
          const hang = row.length - row.trimStart().length + 4
          return (
            <Fragment key={line}>
              {captions.get(line)?.map((x) => <NoteRow key={noteKey(x.n) + (x.leaving ? '~' : '')} note={x.n} row={row} below={false} leaving={x.leaving} measure={pane.prose} />)}
              <div data-line={line} className={`${styles.ln} ${set.has(line) ? styles.hl : ''} ${heading ? styles.lnHead : ''}`}>
                <span className={styles.no} aria-hidden="true">{pane.prose || source.pieces ? '' : line}</span>
                <span style={{ paddingLeft: `${hang}ch`, textIndent: `-${hang}ch` }}>{pane.prose && marks.length === 0 ? <Md text={row} /> : markedLine(row, pane.lang ?? 'lean', states[i], marks)}</span>
              </div>
              {pointers.get(line)?.map((x) => <NoteRow key={noteKey(x.n) + (x.leaving ? '~' : '')} note={x.n} row={row} below leaving={x.leaving} measure={pane.prose} />)}
            </Fragment>
          )
        })}
      </div>
    </figure>
  )
}

// One element tree for every scene, so a pane that the next scene shows unchanged (same id and
// file) stays mounted instead of being drawn again; only what is new fades in.
const paneKey = (pane: Pane) => `${pane.id}|${pane.source.file}|${pane.source.start}`

/** The visual's column; just after it appears beside code, it opens instead of popping in. */
function VizColumn({ className, children }: { className: string; children: ReactNode }) {
  const [fresh, setFresh] = useState(true)
  useEffect(() => {
    const timer = window.setTimeout(() => setFresh(false), 400)
    return () => window.clearTimeout(timer)
  }, [])
  return <div className={`${className} ${fresh ? styles.vizOpening : ''}`}>{children}</div>
}

function SceneView({ scene, at }: { scene: Scene; at: number }) {
  const frame = scene.frames[at]
  const hasPanes = !!scene.panes?.length
  const top = scene.arrange === 'top'
  const vizClass = !hasPanes ? styles.vizFull : top ? styles.vizTop : scene.arrange === 'wide' ? `${styles.vizSide} ${styles.vizWide}` : styles.vizSide
  return (
    <div className={`${styles.sceneBody} ${top ? styles.bodyTop : styles.bodySide}`}>
      {scene.visual && (
        <VizColumn key="viz" className={vizClass}>
          <div key={scene.id} className={styles.vizInner}>{scene.visual(at)}</div>
        </VizColumn>
      )}
      {hasPanes && (
        <div className={styles.panes}>
          {scene.panes!.map((pane) => (
            <PaneView key={paneKey(pane)} pane={pane} source={sourceAt(scene, pane, at)} lines={frame.hl?.[pane.id] ?? []} notes={(frame.notes ?? []).filter((n) => n.pane === pane.id)} />
          ))}
        </div>
      )}
    </div>
  )
}

// ---- questions -------------------------------------------------------------------------------

function Predict({ ask, prefix, chosen, onChoose }: { ask: Ask; prefix: string; chosen: number | undefined; onChoose: (i: number) => void }) {
  const done = chosen !== undefined
  return (
    <div className={styles.predict}>
      <div className={styles.q}><Md text={prefix + ask.q} /></div>
      <div className={styles.opts}>
        {ask.options.map((option, i) => (
          <button
            key={i}
            type="button"
            className={`${styles.opt} ${done && i === ask.answer ? styles.right : ''} ${done && i === chosen && i !== ask.answer ? styles.wrong : ''}`}
            disabled={done}
            onClick={() => onChoose(i)}
          >
            <Md text={option} />
          </button>
        ))}
      </div>
      {done && <div className={styles.why}><Md text={(chosen === ask.answer ? 'Right. ' : 'Not quite. ') + ask.why} /></div>}
    </div>
  )
}

// ---- the rail --------------------------------------------------------------------------------

const progressKey = 'lean-course-progress'
const themes = ['system', 'light', 'dark'] as const
type Theme = (typeof themes)[number]

function ThemeButton() {
  const [theme, setTheme] = useState<Theme>('system')
  useEffect(() => {
    try {
      const stored = localStorage.getItem('vocs-theme') as Theme | null
      if (stored && themes.includes(stored)) setTheme(stored)
    } catch {}
  }, [])
  const choose = () => {
    const next = themes[(themes.indexOf(theme) + 1) % themes.length]
    setTheme(next)
    try {
      localStorage.setItem('vocs-theme', next)
    } catch {}
    const resolved = next === 'system' ? (window.matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light') : next
    document.documentElement.setAttribute('data-vocs-theme', resolved)
    document.documentElement.style.colorScheme = resolved
  }
  return <button type="button" className={styles.themeBtn} onClick={choose}>Theme: {theme}</button>
}

const frameCount = (l: Lesson) => l.scenes.reduce((sum, s) => sum + s.frames.length, 0)

function Rail({ current, done }: { current: Lesson; done: Readonly<Record<string, boolean>> }) {
  return (
    <nav className={styles.rail} aria-label="Lessons">
      <Link to="/lean" className={styles.brand}>
        <svg width="26" height="26" viewBox="0 0 24 24" aria-hidden="true">
          <circle cx="12" cy="12" r="12" fill="var(--ink)" />
          <path d="M8 6v12M8 12h9" fill="none" stroke="#EDB100" strokeWidth="2.2" strokeLinecap="round" />
        </svg>
        <div>
          <strong>A definition in Lean</strong>
          <span>From a definition to a checked proof</span>
        </div>
      </Link>
      <ol className={styles.lessons}>
        {course.map((l) => {
          const n = l.number === undefined ? '00' : l.number === 0 ? 'P' : String(l.number).padStart(2, '0')
          return (
            <li key={l.id}>
              <Link to={l.number === undefined ? '/lean' : `/lean/${l.id}`} className={`${styles.row} ${done[l.id] ? styles.done : ''}`} aria-current={l === current ? 'page' : undefined}>
                <span className={styles.n}>{done[l.id] ? '✓' : n}</span>
                <span className={styles.t}>{l.title}</span>
                <span className={styles.m}>{l.scenes.length} scene{l.scenes.length === 1 ? '' : 's'} · {frameCount(l)} step{frameCount(l) === 1 ? '' : 's'}</span>
              </Link>
            </li>
          )
        })}
      </ol>
      <div className={styles.railFoot}>
        <p>
          Each lesson names the kcore-spec commit it was written against.
          It lives in this repository under <code>kcore/kcore-spec</code>.
        </p>
        <p><Link to="/lean/state-of-the-core">State of the core →</Link> what is settled, what is trusted, and the open decisions.</p>
        <p>Space plays or pauses. ← and → step.</p>
        <div className={styles.railLinks}>
          <Link to="/">← k-rust and KRS</Link>
          <ThemeButton />
        </div>
      </div>
    </nav>
  )
}

// ---- the player ------------------------------------------------------------------------------

/** How long a frame stays while playing: long enough to read what it adds. */
const dwellOf = (frame: Frame, speed: number) => {
  const text = [frame.say ?? '', ...(frame.notes ?? []).map((n) => n.text), frame.ask?.why ?? ''].join(' ')
  const words = text.trim() ? text.trim().split(/\s+/).length : 0
  return (frame.ms ?? 1400 + words * 290) / speed
}

function Player({ lesson, onFinish }: { lesson: Lesson; onFinish: () => void }) {
  const [pos, setPos] = useState({ s: 0, f: 0 })
  const [playing, setPlaying] = useState(false)
  const [speed, setSpeed] = useState(1)
  const [answers, setAnswers] = useState<Record<string, number>>({})
  const [reachedEnd, setReachedEnd] = useState(false)

  const scene = lesson.scenes[pos.s]
  const frame = scene.frames[pos.f]
  const key = `${scene.id}:${pos.f}`
  const lastScene = lesson.scenes.length - 1
  const atEnd = pos.s === lastScene && pos.f === scene.frames.length - 1

  // A deep link names a scene.
  useEffect(() => {
    const open = () => {
      const id = location.hash.slice(1)
      const found = lesson.scenes.findIndex((s) => s.id === id)
      if (found < 0) return
      setPlaying(false)
      setPos((p) => (p.s === found ? p : { s: found, f: 0 }))
    }
    open()
    window.addEventListener('hashchange', open)
    return () => window.removeEventListener('hashchange', open)
  }, [lesson])
  useEffect(() => {
    if (pos.s === 0 && !location.hash) return
    try {
      history.replaceState(history.state, '', `#${scene.id}`)
    } catch {}
  }, [scene.id, pos.s])

  useEffect(() => {
    if (!atEnd) return
    setReachedEnd(true)
    onFinish()
  }, [atEnd, onFinish])

  const forward = useCallback((p: { s: number; f: number }) => {
    if (p.f < lesson.scenes[p.s].frames.length - 1) return { s: p.s, f: p.f + 1 }
    if (p.s < lesson.scenes.length - 1) return { s: p.s + 1, f: 0 }
    return p
  }, [lesson])
  const backward = useCallback((p: { s: number; f: number }) => {
    if (p.f > 0) return { s: p.s, f: p.f - 1 }
    if (p.s > 0) return { s: p.s - 1, f: lesson.scenes[p.s - 1].frames.length - 1 }
    return p
  }, [lesson])

  const answered = answers[key] !== undefined
  useEffect(() => {
    if (!playing) return
    if (frame.ask && !answered) {
      setPlaying(false)
      return
    }
    const dwell = dwellOf(frame, speed)
    const timer = window.setTimeout(() => {
      if (atEnd) setPlaying(false)
      else setPos(forward)
    }, dwell)
    return () => window.clearTimeout(timer)
  }, [playing, pos, speed, frame, answered, atEnd, forward])

  const toggle = useCallback(() => {
    if (playing) return setPlaying(false)
    // Play acts at once: whoever presses it has seen this frame. At the end it starts over.
    setPos(atEnd ? { s: 0, f: 0 } : forward)
    setPlaying(true)
  }, [playing, atEnd, forward])

  useEffect(() => {
    const onKey = (event: KeyboardEvent) => {
      const target = event.target instanceof Element ? event.target : null
      if (target?.closest('input, select, textarea') || event.altKey || event.ctrlKey || event.metaKey) return
      if (event.key === ' ') {
        if (target?.closest('button, a')) return
        event.preventDefault()
        toggle()
      } else if (event.key === 'ArrowRight') {
        setPlaying(false)
        setPos(forward)
      } else if (event.key === 'ArrowLeft') {
        setPlaying(false)
        setPos(backward)
      }
    }
    document.addEventListener('keydown', onKey)
    return () => document.removeEventListener('keydown', onKey)
  }, [toggle, forward, backward])

  const index = course.indexOf(lesson)
  const next = course[index + 1]
  // While playing, the current segment fills toward the next frame, so waiting is visibly running.
  const waiting = playing && !(frame.ask && !answered)
  const fill = (i: number, s: Scene) => {
    if (i < pos.s) return { width: '100%' }
    if (i > pos.s) return { width: 0 }
    if (!waiting) return { width: `${((pos.f + 1) / s.frames.length) * 100}%` }
    return { width: `${(Math.min(pos.f + 2, s.frames.length) / s.frames.length) * 100}%`, transition: `width ${dwellOf(frame, speed)}ms linear` }
  }

  return (
    <div className={styles.main}>
      <header className={styles.head}>
        <span className={styles.eyebrow}>{lesson.number === undefined ? 'Overview' : lesson.number === 0 ? 'Prologue' : `Lesson ${lesson.number}`}</span>
        <span className={styles.eyebrow}>written against kcore-spec <code style={{ textTransform: 'none' }}>{lesson.against}</code></span>
        <h1 className={styles.title}>{lesson.title}</h1>
        <span className={styles.sceneName}>Scene {pos.s + 1} of {lesson.scenes.length}: <b>{subs(scene.title)}</b></span>
      </header>
      <section className={styles.stage} aria-label={spoken(scene.title)}>
        <div className={styles.sceneRoot}>
          <SceneView scene={scene} at={pos.f} />
          {/* The connecting thought is an annotation with no target, inside the stage, so the eye stays on what is shown. */}
          {/* Every note of the scene is laid out in one cell and only the current one is shown, so the
              room it takes is the same on every frame of the scene and nothing resizes as it comes and goes. */}
          {scene.frames.some((f) => f.say) && (
            <div className={styles.freeSlot} aria-hidden="true">
              {scene.frames.map((f, i) => f.say && <div key={i} className={`${styles.free} ${i === pos.f ? styles.freeOn : ''}`} role="note"><Md text={f.say} /></div>)}
            </div>
          )}
          {/* Screen readers hear the narration and the annotations; on screen the annotations are in the panes. */}
          <span className={styles.srOnly} aria-live="polite">{spoken([frame.say ?? '', ...(frame.notes ?? []).map((n) => n.text)].join(' ').replace(/`|==|\*\*/g, ''))}</span>
        </div>
      </section>
      <div className={styles.controls}>
        <button type="button" className={styles.btn} aria-label="Previous step" disabled={pos.s === 0 && pos.f === 0} onClick={() => { setPlaying(false); setPos(backward) }}>←</button>
        <button type="button" className={`${styles.btn} ${styles.primary}`} onClick={toggle}>{playing ? '❚❚ Pause' : '▶ Play'}</button>
        <button type="button" className={styles.btn} aria-label="Next step" disabled={atEnd} onClick={() => { setPlaying(false); setPos(forward) }}>→</button>
        <div className={styles.timeline} role="group" aria-label="Scenes">
          {lesson.scenes.map((s, i) => (
            <button
              key={s.id}
              type="button"
              className={styles.seg}
              title={spoken(s.title)}
              aria-label={spoken(`Scene ${i + 1}: ${s.title}`)}
              aria-current={i === pos.s ? 'step' : undefined}
              onClick={() => { setPlaying(false); setPos({ s: i, f: 0 }) }}
            >
              <i style={fill(i, s)} />
            </button>
          ))}
        </div>
        <select className={styles.speed} aria-label="Playback speed" value={speed} onChange={(e) => setSpeed(Number(e.target.value))}>
          {[0.75, 1, 1.5, 2].map((v) => <option key={v} value={v}>{v}×</option>)}
        </select>
        <span className={styles.counter}>step {pos.f + 1}/{scene.frames.length}</span>
      </div>
      {frame.ask && (
        <section className={styles.narr}>
          <Predict ask={frame.ask} prefix="Predict: " chosen={answers[key]} onChoose={(i) => setAnswers((a) => ({ ...a, [key]: i }))} />
        </section>
      )}
      {reachedEnd && (
        <section className={styles.end}>
          {lesson.quiz?.length ? (
            <>
              <h3>Check yourself</h3>
              <div className={styles.quiz}>
                {lesson.quiz.map((ask, i) => (
                  <Predict key={i} ask={ask} prefix="" chosen={answers[`quiz:${i}`]} onChoose={(c) => setAnswers((a) => ({ ...a, [`quiz:${i}`]: c }))} />
                ))}
              </div>
            </>
          ) : null}
          {lesson.checked?.length ? (
            <>
              <h3>What is checked here</h3>
              <ul>{lesson.checked.map((c, i) => <li key={i}><Md text={c} /></li>)}</ul>
            </>
          ) : null}
          {lesson.tryit?.length ? (
            <>
              <h3>Try it on your machine</h3>
              <div className={styles.tryit}>
                {lesson.tryit.map((t, i) => (
                  <div key={i}>
                    <p><Md text={t.say} /></p>
                    {t.cmd && <pre>{t.cmd}</pre>}
                  </div>
                ))}
              </div>
            </>
          ) : null}
          {next && <Link to={`/lean/${next.id}`} className={`${styles.btn} ${styles.primary}`}>Next: {next.title} →</Link>}
          {!next && <Link to="/lean" className={`${styles.btn} ${styles.primary}`}>Back to the overview</Link>}
        </section>
      )}
    </div>
  )
}

export function LeanCourse({ lesson: id }: { lesson: string }) {
  const lesson = course.find((l) => l.id === id)
  if (!lesson) throw new Error(`lean lessons: no lesson ${id}`)
  const [done, setDone] = useState<Record<string, boolean>>({})
  useEffect(() => {
    try {
      setDone(JSON.parse(localStorage.getItem(progressKey) ?? '{}'))
    } catch {}
  }, [])
  const onFinish = useCallback(() => {
    setDone((d) => {
      if (d[id]) return d
      const next = { ...d, [id]: true }
      try {
        localStorage.setItem(progressKey, JSON.stringify(next))
      } catch {}
      return next
    })
  }, [id])
  return (
    <div className={styles.app}>
      <Rail current={lesson} done={done} />
      <Player key={id} lesson={lesson} onFinish={onFinish} />
    </div>
  )
}
