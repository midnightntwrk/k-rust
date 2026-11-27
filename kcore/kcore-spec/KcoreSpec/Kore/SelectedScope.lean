import KoreParser.Validity

/-! # The selected module's import scope in source order -/

namespace Kore

/-- Modules in the scope of the module at `root`, paired with their zero-based positions in the
original definition. Filtering the indexed source retains empty modules and source order. -/
def Definition.selectedModules (d : Definition) (root : Nat) : List (Module × Nat) :=
  let scope := d.scope root
  d.modules.zipIdx.filter fun (_, i) => i ∈ scope

/-- A sentence with its zero-based source coordinates. `fileIndex` counts sentences across all
modules of the original definition, as in validity diagnostics. -/
structure ScopedSentence where
  moduleIndex : Nat
  sentenceIndex : Nat
  fileIndex : Nat
  sentence : Sentence
  deriving Repr, DecidableEq

/-- The sentences in the selected scope, including import sentences, in original file order. -/
def Definition.selectedSentences (d : Definition) (root : Nat) : List ScopedSentence :=
  (d.selectedModules root).flatMap fun (m, i) =>
    let offset := d.offset i
    m.sentences.zipIdx.map fun (s, j) => ⟨i, j, offset + j, s⟩

/-- A finite path of zero or more resolved imports from `root`. Each step uses the same module
name resolution as validity checking, including for forward and cyclic imports. -/
inductive Definition.ImportPath (d : Definition) (root : Nat) : Nat → Prop where
  | refl : d.ImportPath root root
  | step {i j} : d.ImportPath root i → j ∈ d.importsOf i → d.ImportPath root j

end Kore
