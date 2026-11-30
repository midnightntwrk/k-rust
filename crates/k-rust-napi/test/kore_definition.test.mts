// The KoreDefinition surface, over definitions read from the Rust tests' fixture files. No KORE
// text is written here: every definition comes from a file, and every check reads the answers'
// fields (module, index, hook, cellName) or compares the binding's own prints.

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'
import type { KoreDefinitionDocument, KoreSentenceFilter } from '../dist/index.js'

const {
  KoreDefinition,
  collectionHooks,
  decodeKoreLabel,
  controlExpectedEnd,
  controlExpectedEnds,
  entryExpectedEnds,
  hookParts,
  hookPartsAll,
  koreLexicalCensus,
  koreSentenceAttributeString,
  koreSentencesEqual,
  orderConnectiveOperands,
  parseKore,
  parseKoreSentences,
  printKoreSentence,
  renumberGeneratedVariables,
} = binding

const fixture = (relative: string): string =>
  fs.readFileSync(path.join(import.meta.dirname, '../..', relative), 'utf8')
const cellsFixture = () => KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/query-cells.kore'))

test('a definition survives its JSON form', () => {
  for (const relative of [
    'k-rust-kore/tests/fixtures/query-cells.kore',
    'k-rust-backend/tests/fixtures/fun-prelude-hooked-equations.kore',
  ]) {
    const definition = KoreDefinition.parse(fixture(relative))
    const document = definition.toJson()
    assert.equal(document.format, 'KORE-DEFINITION')
    assert.equal(document.version, 1)
    const back = KoreDefinition.fromJson(JSON.parse(JSON.stringify(document)) as KoreDefinitionDocument)
    assert.equal(back.print(), definition.print(), relative)
    assert.deepEqual(back.moduleNames(), definition.moduleNames())
  }
})

test('a JSON document of another format is refused', () => {
  const document = cellsFixture().toJson()
  assert.throws(() => KoreDefinition.fromJson({ ...document, format: 'KORE' } as unknown as KoreDefinitionDocument))
  assert.throws(() => KoreDefinition.fromJson({ ...document, version: 2 } as unknown as KoreDefinitionDocument))
})

test('sentences are selected by kind, module, attribute, hook and label', () => {
  const definition = cellsFixture()
  const places = (filter: KoreSentenceFilter) => definition.sentences(filter).map(({ module, index }) => `${module}#${index}`)
  assert.deepEqual(places({ kind: 'Symbol', attribute: 'cell' }), ['CELLS#5', 'CELLS#6', 'CELLS#7'])
  assert.deepEqual(places({ hook: 'INT.add' }), ['CELLS#8'])
  assert.deepEqual(places({ kind: 'Axiom', label: 'plus-zero' }), ['CELLS#9'])
  assert.deepEqual(places({ kind: 'Claim' }), ['SPEC#1'])
  assert.deepEqual(places({ module: 'SPEC' }), ['SPEC#0', 'SPEC#1'])
  assert.deepEqual(places({ kind: 'Sort', hook: 'MAP.Map' }), ['CELLS#3', 'CELLS#14'])
  const [plusZero] = definition.sentences({ label: 'plus-zero' })
  assert.equal(plusZero.label, 'plus-zero')
  assert.equal(plusZero.sentence.tag, 'Axiom')
  assert.throws(() => definition.sentences({ kind: 'Symbol', sort: 'any' } as KoreSentenceFilter))
})

test('cells report only what their declarations write', () => {
  const answer = cellsFixture()
    .cells()
    .map(({ index, cellName, topcell }) => [index, cellName ?? null, topcell])
  assert.deepEqual(answer, [
    [5, null, false],
    [6, 'top', true],
    [7, 'account', false],
  ])
})

test('collections list each role and the cells their elements hold', () => {
  const definition = cellsFixture()
  const indices = (list: { index: number }[]) => list.map(({ index }) => index)
  const answer = definition
    .collections()
    .map((collection) => [
      collection.index,
      collection.hook,
      indices(collection.concat),
      indices(collection.unit),
      indices(collection.element),
      indices(collection.cellSymbols),
    ])
  assert.deepEqual(answer, [
    [3, 'MAP.Map', [13], [12], [11], [7]],
    [14, 'MAP.Map', [], [], [15], []],
  ])
  const [accounts] = definition.collections()
  assert.equal(accounts.cellSymbols[0].cellName, 'account')
  const [account] = definition.sentences({ kind: 'Symbol', attribute: 'cell' }).filter(({ index }) => index === 7)
  assert.equal(accounts.cellSymbols[0].name, account.sentence.name)
})

test('a KORE symbol name decodes to the K label it encodes', () => {
  const [, top] = cellsFixture().cells()
  const label = decodeKoreLabel(top.sentence.name)
  assert.equal(typeof label, 'string')
  assert.notEqual(label, top.sentence.name)
  assert.equal(decodeKoreLabel(top.sentence.name), label)
})

test("a cell collection's sort is told by t405 (5)'s reader test, with its parts", () => {
  const map = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/cell-collection-map.kore'))
  const set = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/cell-collection-set.kore'))
  const [accounts] = map.collections()
  const parts = accounts.cellCollection
  assert.ok(parts !== null && parts.passes)
  assert.equal(parts.collectionCells.length, 1)
  assert.equal(parts.element?.name, accounts.element[0].name)
  assert.deepEqual(parts.instances.map(({ keyCell }) => keyCell), [true])
  assert.equal(map.cellCollectionSort(accounts.sort), true)
  const [xs] = set.collections()
  assert.ok(xs.cellCollection?.passes)
  assert.deepEqual(xs.cellCollection?.instances.map(({ keyCell }) => keyCell), [undefined])
  assert.equal(set.cellCollectionSort(xs.sort), true)
  assert.equal(set.cellCollectionSort(xs.cellCollection.collectionCells[0].resultSort.name), false)
  const [, plainMap] = cellsFixture().collections()
  assert.equal(plainMap.cellCollection?.passes, false)
})

test("two prints of one Set end, in different element orders, print alike once the definition's collection laws order them", () => {
  const definition = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/canonical-collections.kore'))
  const first = fixture('k-rust-kore/tests/fixtures/canonical-collections-set-end-a.kore')
  const second = fixture('k-rust-kore/tests/fixtures/canonical-collections-set-end-b.kore')
  assert.notEqual(parseKore(first).text, parseKore(second).text)
  assert.equal(definition.orderCollections(first), definition.orderCollections(second))
  // A definition that declares no Set concatenation gives the prints no law, so they stay apart.
  const none = cellsFixture()
  assert.notEqual(none.orderCollections(first), none.orderCollections(second))
})

test("a library collection sort is told by t405 (2)'s test, with its element symbol's own hook", () => {
  const definition = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/canonical-collections.kore'))
  assert.deepEqual(definition.libraryCollectionSort('SortSet'), {
    hook: 'SET.Set',
    element: 'LblSetItem',
    elementHook: 'SET.element',
  })
  assert.equal(definition.libraryCollectionSort('SortMap')?.elementHook, 'MAP.element')
  assert.equal(definition.libraryCollectionSort('SortList')?.elementHook, 'LIST.element')
  // Passes (2) with an element symbol that carries no hook: the narrowing's case.
  assert.deepEqual(definition.libraryCollectionSort('SortBareSet'), {
    hook: 'SET.Set',
    element: 'LblBareSetItem',
    elementHook: null,
  })
  // An element at SortInt fails (2); a RANGEMAP sort is no LIST, SET or MAP sort.
  assert.equal(definition.libraryCollectionSort('SortIntSet'), null)
  assert.equal(definition.libraryCollectionSort('SortRangeMap'), null)
})

test('the collection hook table is exported', () => {
  const hooks = collectionHooks()
  assert.deepEqual(hooks.map(({ sort }) => sort), ['LIST.List', 'MAP.Map', 'RANGEMAP.RangeMap', 'SET.Set'])
  assert.equal(hooks.find(({ sort }) => sort === 'RANGEMAP.RangeMap')?.element, 'RANGEMAP.elementRng')
})

test('each sentence of a parsed text reports the lines it is written on', () => {
  const definition = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/sentence-spans.kore'))
  const spans = definition.sentences().map((located) => [located.module, located.index, located.span])
  assert.deepEqual(spans, [
    ['FIRST', 0, { startLine: 3, endLine: 3 }],
    ['FIRST', 1, { startLine: 3, endLine: 3 }],
    ['FIRST', 2, { startLine: 6, endLine: 7 }],
    ['FIRST', 0, { startLine: 11, endLine: 15 }],
  ])
  const back = KoreDefinition.fromJson(definition.toJson())
  assert.ok(back.sentences().every((located) => located.span === undefined))
})

// The texts under `fixtures/catalogue/texts` are frozen copies of krs catalogue texts (t412 copied
// at c21cb6e922, t413 at 30eeea335b), so that a krs edit moving a text's sentences or lines does
// not move this test of validity's answer.
test('validity names the first condition a text breaks, and a valid text breaks none', () => {
  const t412 = KoreDefinition.parse(
    fixture('k-rust-napi/test/fixtures/catalogue/texts/t412-ill-sorted-application/t412-ill-sorted-application.kore'),
  )
  const violation = t412.validity()
  assert.ok(violation !== null)
  assert.equal(violation.entry, 'kk:t412-ill-sorted-application')
  assert.equal(violation.condition, 'ArgumentSort')
  assert.equal(violation.sentence, 6)
  assert.deepEqual(violation.span, { startLine: 10, endLine: 10 })
  const t413 = KoreDefinition.parse(
    fixture('k-rust-napi/test/fixtures/catalogue/texts/t413-inj-no-subsort-pair/t413-inj-no-subsort-pair.kore'),
  )
  assert.equal(t413.validity(), null)
})

// t807's text (copied at d01223d304) writes a raw tab in a literal: no lexical fault, so the
// reader reads it, and validity names the cause. The print keeps the tab raw, so the printed text
// is the same invalid text, and reads back to the same verdict.
test('a raw control character in a literal reads, and validity names kk:t807', () => {
  const t807 = KoreDefinition.parse(
    fixture(
      'k-rust-napi/test/fixtures/catalogue/texts/t807-string-literal-control-character/t807-string-literal-control-character.kore',
    ),
  )
  const violation = t807.validity()
  assert.ok(violation !== null)
  assert.equal(violation.entry, 'kk:t807-string-literal-control-character')
  assert.equal(violation.condition, 'ControlCharacterInLiteral')
  assert.equal(violation.definite, true)
  assert.equal(violation.sentence, 2)
  assert.deepEqual(violation.span, { startLine: 6, endLine: 6 })
  assert.match(violation.message, /U\+0009/)
  const printed = t807.print()
  const reread = KoreDefinition.parse(printed)
  assert.equal(reread.print(), printed)
  assert.equal(reread.validity()?.entry, 'kk:t807-string-literal-control-character')
})

test('a sentence prints without the attribute keys named, and with its generated variables renumbered', () => {
  const sentences = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/canonical-generated.kore'))
    .sentences()
    .map((located) => located.sentence)
  const read = { dropAttributes: ['label'], renumberGenerated: true }
  assert.equal(printKoreSentence(sentences[4], read), printKoreSentence(sentences[5], read))
  assert.notEqual(printKoreSentence(sentences[4], { renumberGenerated: true }), printKoreSentence(sentences[5], { renumberGenerated: true }))
  assert.notEqual(printKoreSentence(sentences[4], { dropAttributes: ['label'] }), printKoreSentence(sentences[5], { dropAttributes: ['label'] }))
  assert.equal(
    printKoreSentence(renumberGeneratedVariables(sentences[4]), { compact: true }),
    printKoreSentence(sentences[4], { renumberGenerated: true, compact: true }),
  )
  assert.throws(() => printKoreSentence(sentences[4], { drop: ['label'] } as never))
})

test('sentence equality identifies only the attribute keys named and the generated variables\' numbers', () => {
  const sentences = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/canonical-generated.kore'))
    .sentences()
    .map((located) => located.sentence)
  assert.ok(koreSentencesEqual(sentences[4], sentences[5], ['label']))
  assert.ok(!koreSentencesEqual(sentences[4], sentences[5]))
  assert.ok(!koreSentencesEqual(sentences[4], sentences[6], ['label']))
  assert.ok(!koreSentencesEqual(sentences[8], sentences[9]))
  assert.ok(!koreSentencesEqual(sentences[10], sentences[11]))
})

test('a bare sentence sequence reads with its sentences\' and comments\' lines', () => {
  const read = parseKoreSentences(fixture('k-rust-kore/tests/fixtures/sentence-sequence.kore'))
  assert.deepEqual(
    read.sentences.map(({ span }) => [span.startLine, span.endLine]),
    [[2, 2], [3, 4], [8, 9]],
  )
  assert.deepEqual(
    read.comments.map(({ startLine, endLine }) => [startLine, endLine]),
    [[1, 1], [4, 4], [5, 6], [7, 7]],
  )
  const definition = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/sentence-spans.kore'))
  for (const { sentence } of definition.sentences()) {
    assert.equal(
      printKoreSentence(parseKoreSentences(printKoreSentence(sentence)).sentences[0].sentence),
      printKoreSentence(sentence),
    )
  }
})

test('an attribute written with one string reads as that string', () => {
  const sentences = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/canonical-generated.kore'))
    .sentences()
    .map((located) => located.sentence)
  assert.equal(koreSentenceAttributeString(sentences[4], 'label'), 'first')
  assert.equal(koreSentenceAttributeString(sentences[7], 'label'), null)
})

test('operands in another order compare equal once ordered, and only then', () => {
  const sentences = KoreDefinition.parse(fixture('k-rust-kore/tests/fixtures/canonical-operands.kore'))
    .sentences()
    .map((located) => located.sentence)
  assert.ok(!koreSentencesEqual(sentences[5], sentences[6]))
  assert.ok(koreSentencesEqual(orderConnectiveOperands(sentences[5]), orderConnectiveOperands(sentences[6])))
  assert.ok(!koreSentencesEqual(orderConnectiveOperands(sentences[5]), orderConnectiveOperands(sentences[7])))
})

// The entries under `fixtures/catalogue` are frozen copies of krs catalogue entries (copied at
// c21cb6e922), so that a krs decision moving an entry's end does not move this test of the reader.
test('a catalogue entry gives its strict end and, beside an open one, its default-mode end', () => {
  const entry = (relative: string): string => path.join(import.meta.dirname, 'fixtures/catalogue', relative)
  assert.deepEqual(entryExpectedEnds(entry('cases/c08-undef-rhs-blocks')), [
    {
      assignment: null,
      kind: 'open',
      ids: ['kk:t03-applied-rule-blocks', 'kk:t397-functional-attribute-alone', 'kk:t439-kompiled-start'],
      finals: 0,
      patterns: [],
    },
    {
      assignment: {
        'functional-attribute-meaning': 'functional-axiom',
        'rule-blocks-with-undefined-result': 'applied-blocks',
        'start-counter': 'initializer-value',
      },
      kind: 'finals',
      ids: [],
      finals: 0,
      patterns: [],
    },
  ])
  // t01 states a [ruling] and a [ruling.kore] but no [ruling.kore.end], so no end: null.
  // Contrast: c08's default-mode end above is a stated empty end, a record.
  assert.equal(entryExpectedEnds(entry('texts/t01-rule-applies')), null)
  // t420's one final is given as parseKore gives its canonical text.
  const numerals = entryExpectedEnds(entry('texts/t420-priority-numerals'))
  assert.ok(numerals !== null && numerals.length === 1)
  const [{ patterns, ...end }] = numerals
  assert.deepEqual(end, { assignment: null, kind: 'finals', ids: [], finals: 1 })
  assert.equal(patterns.length, 1)
  assert.deepEqual(parseKore(patterns[0].text), patterns[0])
  // A refused end names the entry that rules the text invalid.
  assert.deepEqual(entryExpectedEnds(entry('texts/t412-ill-sorted-application')), [
    { assignment: null, kind: 'refused', ids: ['kk:t412-ill-sorted-application'], finals: 0, patterns: [] },
  ])
  assert.throws(() => entryExpectedEnds(entry('cases/no-such-entry')), /no-such-entry/)
})

// The controls under `fixtures/controls` are frozen copies of krs native controls (copied at
// c21cb6e922), so that a krs decision moving a control's end does not move this test of the reader.
test('a native control gives the end its end.toml states under the set of hypotheses asked for', () => {
  const control = (name: string): string => path.join(import.meta.dirname, 'fixtures/controls', name)
  // No readings asked for: the strict block, which names none.
  assert.deepEqual(controlExpectedEnd(control('c1-t409-alone')), { hypotheses: null, kind: 'finals', ids: [], finals: 1 })
  // The empty set asks for the strict block too; c113's is open on one id, written as a string.
  assert.deepEqual(controlExpectedEnd(control('c113-t407-not-meet-closed'), []), {
    hypotheses: null,
    kind: 'open',
    ids: ['kk:t407-overload-uncovered'],
    finals: 0,
  })
  const applied = 'kk:t03-applied-rule-blocks#applied-blocks'
  const notBlocking = 'kk:t03-applied-rule-blocks#undefined-rhs-does-not-block'
  assert.deepEqual(controlExpectedEnd(control('c75-dd-t03-applied-blocks')), {
    hypotheses: null,
    kind: 'finals',
    ids: [],
    finals: 0,
  })
  // A hypothesis block: the one whose readings are the set asked for.
  assert.deepEqual(controlExpectedEnd(control('c75-dd-t03-applied-blocks'), [applied]), {
    hypotheses: [applied],
    kind: 'finals',
    ids: [],
    finals: 0,
  })
  assert.deepEqual(controlExpectedEnd(control('c75-dd-t03-applied-blocks'), [notBlocking]), {
    hypotheses: [notBlocking],
    kind: 'finals',
    ids: [],
    finals: 1,
  })
  // An unsupported block, its readings compared as a set whatever the order asked for.
  assert.deepEqual(controlExpectedEnd(control('c79-dd-t03-inadmissible'), [notBlocking, applied]), {
    hypotheses: [applied, notBlocking],
    kind: 'unsupported',
    ids: ['KK-READINGS-INADMISSIBLE'],
    finals: 0,
  })
  // Contrast: a set no block names is refused, naming the control and the set.
  assert.throws(
    () => controlExpectedEnd(control('c1-t409-alone'), [applied]),
    (error: Error) =>
      error.message.includes('c1-t409-alone') &&
      error.message.includes('no [[end]] block under the readings') &&
      error.message.includes(applied),
  )
  assert.throws(() => controlExpectedEnd(control('no-such-control')), /no-such-control/)
})

// c1003's end.toml is frozen under `fixtures/controls` at 2cf88fe19c, after a8's ruling that
// controls have entries' shape: its strict block is open on t532, the text's end, and its
// [default_end] is the end under the registry's decided atan2-argument-order.
test("a native control's ends in an entry's shape: the strict block, then its [default_end]", () => {
  const control = (name: string): string => path.join(import.meta.dirname, 'fixtures/controls', name)
  const [strict, defaultEnd, ...rest] = controlExpectedEnds(control('c1003-float-atan2-order'))
  assert.deepEqual(rest, [])
  assert.deepEqual(strict, { assignment: null, kind: 'open', ids: ['kk:t532-float-atan2'], finals: 0, patterns: [] })
  const { patterns, ...end } = defaultEnd
  assert.deepEqual(end, { assignment: { 'atan2-argument-order': 'ordinate-first' }, kind: 'finals', ids: [], finals: 1 })
  assert.equal(patterns.length, 1)
  assert.deepEqual(patterns[0], parseKore('Lblc{}(\\dv{SortB{}}("true"))'))
  // The strict run still chooses the strict block, the text's end.
  assert.deepEqual(controlExpectedEnd(control('c1003-float-atan2-order')), {
    hypotheses: null,
    kind: 'open',
    ids: ['kk:t532-float-atan2'],
    finals: 0,
  })
  // A control with no [default_end] has its strict block's end alone, whatever its other blocks.
  assert.deepEqual(controlExpectedEnds(control('c75-dd-t03-applied-blocks')), [
    { assignment: null, kind: 'finals', ids: [], finals: 0, patterns: [] },
  ])
  assert.throws(() => controlExpectedEnds(control('no-such-control')), /no-such-control/)
})

test('a hook string splits into the namespace and name krust dispatches by', () => {
  assert.deepEqual(hookParts('INT.add'), { namespace: 'INT', name: 'add', dispatched: true })
  assert.deepEqual(hookParts('SET.set2list'), { namespace: 'SET', name: 'set2list', dispatched: true })
  assert.deepEqual(hookParts('STRING.token2string'), { namespace: 'STRING', name: 'token2string', dispatched: true })
  // A family krust names whose hook the dispatch refuses by name, beside one of it the dispatch
  // evaluates: only `dispatched` differs.
  assert.deepEqual(hookParts('IO.system'), { namespace: 'IO', name: 'system', dispatched: false })
  assert.deepEqual(hookParts('IO.getc'), { namespace: 'IO', name: 'getc', dispatched: true })
  // A sort's hook names its family, and the dispatch has no builtin at it; contrast INT.add.
  assert.deepEqual(hookParts('INT.Int'), { namespace: 'INT', name: 'Int', dispatched: false })
  // No namespace krust names: no `.`, or one the dispatch and the frontend both leave unnamed.
  // Contrast: the same name under a namespace krust names has parts.
  assert.equal(hookParts('add'), null)
  assert.equal(hookParts('FOO.add'), null)
  assert.notEqual(hookParts('INT.add'), null)
  assert.deepEqual(hookPartsAll(['INT.add', 'FOO.add']), [
    { hook: 'INT.add', namespace: 'INT', name: 'add', dispatched: true },
    { hook: 'FOO.add', unknown: true },
  ])
})

test('the lexical census counts escapes and comments as written', () => {
  // The fixture writes one block comment, one line comment, and one `\n` escape in a label.
  const census = koreLexicalCensus(fixture('k-rust-kore/tests/fixtures/sentence-spans.kore'))
  assert.equal(census.lineComments, 1)
  assert.equal(census.blockComments, 1)
  assert.equal(census.escapes['\\n'], 1)
  assert.deepEqual(Object.keys(census.escapes).sort(), ['\\"', '\\U', '\\\\', '\\f', '\\n', '\\r', '\\t', '\\u', '\\x'].sort())
  assert.equal(Object.values(census.escapes).reduce((a, b) => a + b, 0), 1)
  // Parsing decodes the escape and drops the comments, which the census still sees: contrast a
  // fixture with neither.
  const none = koreLexicalCensus(fixture('k-rust-kore/tests/fixtures/query-cells.kore'))
  assert.equal(none.lineComments + none.blockComments, 0)
})
