// Generate the negative cell-type check from the recorded KRS IMP definition.
import { createRequire } from 'node:module'
import { resolve } from 'node:path'
import type { KorePattern, KoreSentence } from '../../crates/k-rust-napi/typescript/index.ts'

const bindingDir = process.env.K_RUST_NAPI ?? resolve(import.meta.dir, '../../crates/k-rust-napi')
const { KoreDefinition, koreSentencesEqual, parseKore } = createRequire(import.meta.url)(
  resolve(bindingDir, 'dist/index.js'),
) as typeof import('../../crates/k-rust-napi/typescript/index.ts')

const [src, dst] = process.argv.slice(2)
if (!src || !dst) throw new Error('usage: bun krs-imp-ill-typed.ts IN/definition.kore OUT/definition.kore')

const definition = KoreDefinition.parse(await Bun.file(src).text())
const matches = definition.sentences({ kind: 'Axiom', label: 'KRS-IMP.assign' })
if (matches.length !== 1) throw new Error('expected exactly one KRS-IMP.assign axiom')
const [assign] = matches
const document = definition.toJson()
const module = document.definition.modules.find(m => m.name === assign.module)!
const rule = module.sentences[assign.index]
if (rule.tag !== 'Axiom' || rule.pattern.tag !== 'Rewrites' || rule.pattern.dest.tag !== 'And') {
  throw new Error('expected an assign rewrite with a configuration on its right')
}

// The recorded update binds VarName to VarValue. Keep it as the inner update.
const expected = parseKore(`LblMap'Coln'update{}(
  VarE:SortMap{}, inj{SortId{},SortKItem{}}(VarName:SortId{}),
  inj{SortValue{},SortKItem{}}(VarValue:SortValue{}))`).kore.term
const asAxiom = (pattern: KorePattern): KoreSentence => ({ tag: 'Axiom', parameters: [], pattern, attributes: [] })
const envs = rule.pattern.dest.patterns
  .flatMap(p => p.tag === 'App' && p.name === "Lbl'-LT-'generatedTop'-GT-'" ? p.args : [])
  .filter(p => p.tag === 'App' && p.name === "Lbl'-LT-'env'-GT-'")
const env = envs[0]
const inner = env?.tag === 'App' && env.args.length === 1 ? env.args[0] : undefined
if (envs.length !== 1 || env.tag !== 'App' || inner?.tag !== 'App' ||
    !koreSentencesEqual(asAxiom(inner), asAxiom(expected))) {
  throw new Error('the assign rule does not have the expected <env> update')
}

const statement = parseKore(`inj{SortStmt{},SortKItem{}}(LblstmtSyntaxBlock{}(
  LblstmtSyntaxSequence{}(LblstmtSyntaxEmptyBlock{}(), LblstmtSyntaxEmptyBlock{}())))`).kore.term
env.args[0] = { ...inner, args: [inner, inner.args[1], statement] }
await Bun.write(dst, KoreDefinition.fromJson(document).print() + '\n')
