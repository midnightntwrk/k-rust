/-
  The library's sentences, as the reader recognises them by content (`Parse.kBuiltinModule?`). Run
  from the package root: `lake env lean test/LibraryContent.lean`.

  A sentence of a text is the library's where it is, up to its `Source` and `Location`, a sentence
  the library's text writes with a place (`Parse.libraryPlaced`, both of the text's forms); its
  module is that sentence's. The module is then the sentence's own only where no two modules hold
  the same sentence:
  - `libraryPlaced_modules_apart`: two entries of `libraryPlaced` that are the same sentence are of
    the same module (a sentence the two forms of one module both hold is one entry per form);
  - `libraryPlaced_keyed`: every entry has a key (`Parse.libKey?`: a declaration's name, an axiom's
    unique id), which `kBuiltinModule?` compares before the sentences, and its key is among
    `libraryPlacedKeys`;
  - each entry is recognised as its own module's (`kBuiltinModule?` of the sentence is its module).
  Each is checked by `#guard`, the compiled evaluation of the decision, over the library's text.
-/
import KcoreSpec

set_option autoImplicit false

open KCore KCore.Parse

/-- Two entries of `libraryPlaced` that are the same sentence are of one module. -/
def libraryPlacedModulesApart : Bool :=
  libraryPlaced.all fun (i, t) => libraryPlaced.all fun (j, u) =>
    libKey? t != libKey? u || !decide (t = u) || i == j

/-- Every entry of `libraryPlaced` has a key, and its key is among `libraryPlacedKeys`. -/
def libraryPlacedKeyed : Bool :=
  libraryPlaced.all fun (_, t) => match libKey? t with
    | some k => libraryPlacedKeys.contains k
    | none => false

/-- Every entry of `libraryPlaced` is recognised as its own module's sentence. -/
def libraryPlacedRecognised : Bool :=
  libraryPlaced.all fun (i, t) => kBuiltinModule? t == some i

#guard libraryPlaced.length > 0
#guard libraryPlacedModulesApart
#guard libraryPlacedKeyed
#guard libraryPlacedRecognised
