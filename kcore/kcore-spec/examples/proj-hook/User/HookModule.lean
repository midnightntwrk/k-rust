import ProjHook.FnHyp
/-
  Written by hand; not generated. The account of ProjHook's hook module: what the generated
  package's statements assume of the interpretation H of the parameters, written as owed by the
  hook module that serves them, named by its identity.

  The definition (`User/proj-hook.k`, its KORE `ProjHook/definition.kore`) declares three hooked
  functions of the namespace TOY. The KORE names a hook as `hook{}("TOY.name")` and nothing more:
  KCore's reader refuses a symbol attribute that is not one of K's keys (`symbolAttrUnkeyed`), so
  no attribute can carry the module's digest. `kcore gen` reads only the KORE, so the generated
  package (`ProjHook.*`) is about every interpretation H and names no module. Its statements hold
  for every H that meets their hypotheses whatever computes H; which module computed H in a
  given run is a fact about that run, not about the text.

  The digest therefore enters here, beside the KORE: `identity` is the SHA-256 of the module's
  bytes, `User/toy_module.wasm` (`sha256sum User/toy_module.wasm`), whose manifest this file
  restates (`entries`). The module is the `toy_module` example of `crates/k-rust-hooks-guest`,
  built and stripped by that crate's `tests/module/check.sh`; `krust kcompile --hook-module
  User/toy_module.wasm` admits its namespace and writes the KORE above, and `krust krun` of
  `go(5)` with it gives 10 and names it by this digest.

  What the statements owe, and to whom:
  - `ParamsTotal` (the generated `HooksTotal`): H gives each parameter the text declares total a
    value of its sort at every argument list of its sorts. Here that is `add` only
    (`totalParams_eq`), served by TOY.add. Without it the definition owes `twice`'s totality as a
    named obligation (`ProjHook.Wf.Wf`'s `obligations`: `totalObligations = [385]`); with it no
    fact is named (`total_named`, `obl_nil`).
  - `FnLaws`: H satisfies at values the law the text writes, `add`'s associativity (`laws_eq`),
    a condition on TOY.add.
  - The entries' definedness declarations (`EntriesDefined`): TOY.add and TOY.mul are declared
    defined on every argument, TOY.div partial. k-rust reads the declaration of an entry it
    serves to treat an application as defined where its arguments are (definedness by entry),
    which at `mul` assumes more than `ParamsTotal`, since `mul` is not declared total. KCore's
    statements do not read it, so it is no hypothesis of `sound_withHooks` below; it is owed by
    the module to the proofs k-rust makes with it. At the declared-total parameters it implies
    `ParamsTotal` (`hooksTotal_of_entriesDefined`), since each is bound to an entry declared
    defined on every argument (`totalParams_onEvery`).
  Each is a property of the module's function that no Lean proof reaches: it is a trusted
  assumption of every result relative to `identity`, backed by sampling (the totality fuzzer for
  definedness, the equation checker for laws).

  `User/kcore-account.txt` is `kcore account examples/proj-hook/ProjHook/definition.kore`, run from
  kcore-spec: the reader reads the text with nothing refused and lists the law as FnLaws owed.

  Build after the package: `gen/build.sh examples/proj-hook User.HookModule`.
-/
set_option autoImplicit false
set_option maxRecDepth 1000000

namespace ProjHook.HookModule
open KCore

/-- An entry's definedness declaration, as a module's manifest states it
(`docs/hook-module-abi.md`, "Manifest", field `definedness`). -/
inductive Definedness where
  /-- `OnEveryArgument`: a value at every argument list of the entry's sorts. -/
  | onEveryArgument
  /-- `Partial`: a value or `\bottom`, as the module says. -/
  | «partial»
  deriving DecidableEq, Repr

/-- A manifest entry: its name `NAMESPACE.local` and its definedness declaration. -/
structure Entry where
  name : String
  definedness : Definedness
  deriving DecidableEq, Repr

/-- The module's identity: the SHA-256 digest of the bytes of `User/toy_module.wasm`, as 64
lowercase hexadecimal digits (`docs/hook-module-abi.md`, "Identity"). -/
def identity : String := "c6b55475260b7590d6463bab810d7d74797de1380868fafea1ade14015397412"

/-- The one namespace the module's manifest declares. -/
def ns : String := "TOY"

/-- The module's manifest entries, with their definedness declarations
(`crates/k-rust-hooks-guest/examples/toy_module.rs`, `entries`). -/
def entries : List Entry :=
  [⟨"TOY.add", .onEveryArgument⟩, ⟨"TOY.mul", .onEveryArgument⟩, ⟨"TOY.div", .«partial»⟩,
   ⟨"TOY.reverse", .onEveryArgument⟩, ⟨"TOY.swap", .«partial»⟩]

/-- The definition's own parameters with their presentations, paired as
`KCore.Definition.totalParams` pairs them. -/
noncomputable def ownParams : List (ParamSig × ParamPres) :=
  withPres (defn.sem.params.filter fun k => decide (nRegSyms ≤ k.sig.name)) defn.pres.params

/-- The parameters whose `hook` names an entry of the module declared `d`. -/
noncomputable def bound (d : Definedness) : List Sym :=
  (ownParams.filter fun kp => entries.any fun e => e.name == kp.2.hook && e.definedness == d).map
    (·.1.sig.name)

/-- The parameters the module serves here, with the entry each names: `add`, `mul` and `div`.
TOY.reverse and TOY.swap name no symbol of the definition, so they owe it nothing. -/
theorem served :
    (ownParams.filter fun kp => entries.any (·.name == kp.2.hook)).map
      (fun kp => (defn.sem.symName kp.1.sig.name, kp.2.hook)) =
    [("Lbladd", "TOY.add"), ("Lblmul", "TOY.mul"), ("Lbldiv", "TOY.div")] := by decide +kernel

/-- The parameters bound to an entry declared defined on every argument: `add` and `mul`. -/
theorem onEvery_names :
    (bound .onEveryArgument).map defn.sem.symName = ["Lbladd", "Lblmul"] := by decide +kernel

/-- The parameters bound to a partial entry: `div`. -/
theorem partial_names : (bound .«partial»).map defn.sem.symName = ["Lbldiv"] := by decide +kernel

/-- The parameters the text declares total are `add`'s (`totalParams_eq`), served by the module. -/
theorem totalParams_names : defn.totalParams.map defn.sem.symName = ["Lbladd"] := by decide +kernel

/-- Each parameter the text declares total is bound to an entry the module declares defined on
every argument: the module's declaration covers what `ParamsTotal` asks. -/
theorem totalParams_onEvery : ∀ f ∈ defn.totalParams, f ∈ bound .onEveryArgument := by
  decide +kernel

/-- `add`'s associativity over Ints, `add(add(V0, V1), V2) = add(V0, add(V1, V2))`. -/
noncomputable def addAssoc : LawEq :=
  Parse.hookAssocLawOf (ParamSchema.paramNamed defn.sem "Lbladd").sig.name

/-- The one law the text writes for its functions is `addAssoc` (its sorts, and its two sides by
`Term.beq`): a condition on TOY.add. -/
theorem laws_eq :
    (defn.laws.map fun l => (l.vars, l.lhs.beq addAssoc.lhs && l.rhs.beq addAssoc.rhs)) =
      [(addAssoc.vars, true)] := by
  decide +kernel

/-- **The entries' definedness declarations** at H: H gives each parameter bound to an entry
declared defined on every argument a value of its result sort at every argument list of its
sorts. It is `ParamsTotal` at those parameters, `add` and `mul`. -/
abbrev EntriesDefined (H : HookParams) : Prop := ParamsTotal defn.sem (bound .onEveryArgument) H

/-- The entries' declarations give `ParamsTotal` at the parameters the text declares total. -/
theorem hooksTotal_of_entriesDefined {H : HookParams} (h : EntriesDefined H) : HooksTotal H :=
  fun k hk hi hm vs hs => h k hk hi (totalParams_onEvery _ hm) vs hs

/-- **Soundness for every interpretation the module may compute** (`KCore.Sound`): for every H
total where the text declares the parameters total (`ParamsTotal`, owed by TOY.add) and
satisfying the law the text writes (`FnLaws`, owed by TOY.add), the definition's semantics under
H is sound. No other fact is named (`ProjHook.obl_nil`). -/
theorem sound_withHooks (H : HookParams) (hH : ParamsTotal defn.sem defn.totalParams H)
    (hl : FnLaws (defn.sem.withHooks H) defn.laws) : Sound { defn with sem := defn.sem.withHooks H } :=
  sound_defn H hH hl

/-- **Completeness for every interpretation the module may compute** (`KCore.Complete`), under the
same two hypotheses as `sound_withHooks`. -/
theorem complete_withHooks (ref : OutFn) (H : HookParams)
    (hH : ParamsTotal defn.sem defn.totalParams H) (hl : FnLaws (defn.sem.withHooks H) defn.laws) :
    Complete { defn with sem := defn.sem.withHooks H } ref :=
  complete_defn ref H hH hl

/-- The account, one line per item owed: what the statements assume of H, owed by the module
named by `identity`. Data for the reader; the statements are `sound_withHooks`,
`complete_withHooks`, `EntriesDefined`, and the decided facts above. -/
def account : List String := [
  s!"hook module sha256:{identity} serves {ns}: TOY.add at Lbladd, TOY.mul at Lblmul, TOY.div at Lbldiv (served); TOY.reverse and TOY.swap name no symbol here",
  "ParamsTotal owed by the module: Lbladd (TOY.add), the one parameter the text declares total (totalParams_names); a hypothesis of sound_withHooks and complete_withHooks",
  "FnLaws owed by the module: assoc of Lbladd (TOY.add), a condition on the interpretation (laws_eq); a hypothesis of sound_withHooks and complete_withHooks",
  "definedness declared by the module, owed by it: TOY.add OnEveryArgument at Lbladd, which covers ParamsTotal (hooksTotal_of_entriesDefined); TOY.mul OnEveryArgument at Lblmul, not declared total, read by k-rust's definedness by entry and by no KCore statement; TOY.div Partial at Lbldiv, nothing owed (EntriesDefined, onEvery_names, partial_names)",
  "no other fact is named: twice's totality, owed without ParamsTotal (ProjHook.Wf.Wf obligations), follows under it (ProjHook.total_named)"]

end ProjHook.HookModule
