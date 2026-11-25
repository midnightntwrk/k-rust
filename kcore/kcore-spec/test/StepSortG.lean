/-
  The (G) check of the step closure (lane L24b): what the reader does with a rule written at a
  sort other than the top cell's.

  The text is the catalogue's `empty-module` (the tracked fixture, no rule) with one rewrite axiom
  added to its last module, built as a KORE term (no text is written or read beside the fixture):
  `\rewrites{SortBool{}}(\and(\dv("true"), \top), \and(\dv("false"), \top))`, with a unique id.

  What the guards below pin:
  - the reader accepts the text and reads the axiom as a rule (1 rule in the semantics);
  - spec has the rule at `SortBool{}` (`Spec.rules`), and Γ writes it at
    `SortGeneratedTopCell{}` (`Faithful.prioRuleK`);
  - the text is outside the closure family's gate (`SortedStep.rulesAtSort`), and the fixture
    itself and the fixture with a rule at the top cell's sort (`X => X`) are inside it.
  `SortedStep.rulesAtSort`'s docstring says why Γ's closure is not entailed there.

  Run from the package root: `lake env lean -j1 test/StepSortG.lean`.
-/
import KcoreSpec.Parse
import KcoreSpec.SortedStep
import KcoreSpec.ClosureCheck
import KcoreSpec.Account

open KCore KoreAML

def emptyModule : String := "test/fixtures/kk-empty-module/definition.kore"

/-- `k` with the axiom `a` added at the end of its last module. -/
def addAxiom (k : Kore.Definition) (a : Kore.Axiom) : Kore.Definition :=
  match k.modules.reverse with
  | [] => k
  | m :: ms => { k with modules := ({ m with sentences := m.sentences ++ [.axiom a] } :: ms).reverse }

/-- The rule `l => r` written at the sort `S`. -/
def ruleAt (S : Kore.KSort) (l r : Kore.Pattern) : Kore.Axiom :=
  ⟨[], .rewrites S (.and S [l, .top S]) (.and S [r, .top S]), [⟨⟨⟨"UNIQUE'Unds'ID"⟩⟩, [], [.string "l24b"]⟩]⟩

/-- `true => false` at `SortBool{}`. -/
def boolRule : Kore.Axiom := ruleAt (srt "Bool") (.dv (srt "Bool") "true") (.dv (srt "Bool") "false")

/-- `X => X` at the top cell's sort. -/
def topRule : Kore.Axiom :=
  ruleAt (srt "GeneratedTopCell") (ev "VarX" (srt "GeneratedTopCell")) (ev "VarX" (srt "GeneratedTopCell"))

def report (k : Kore.Definition) : IO String := do
  match Parse.parse k with
  | .error r => pure s!"refused: {r.toText}"
  | .ok d =>
    let c := d.sem
    let C := srtOf c topCellSort
    let specSorts := (Spec.rules k).map fun r => Kore.Printer.sort r.sort
    let gammaSorts := c.rules.map fun r =>
      ((sortOf [] (Faithful.prioRuleK c r)).map Kore.Printer.sort).getD "?"
    pure s!"read ok, rules {c.rules.length}, spec at {specSorts}, Γ at {gammaSorts}, gate {SortedStep.rulesAtSort k C}"

/--
info: fixture: read ok, rules 0, spec at [], Γ at [], gate true
at Bool: read ok, rules 1, spec at [SortBool{}], Γ at [SortGeneratedTopCell{}], gate false
at the top cell: read ok, rules 1, spec at [SortGeneratedTopCell{}], Γ at [SortGeneratedTopCell{}], gate true
-/
#guard_msgs in
#eval do
  match Kore.parseDefinition (← IO.FS.readFile emptyModule) with
  | .error e => throw (IO.userError s!"{emptyModule}: KORE read error {e}")
  | .ok k =>
    IO.println s!"fixture: {← report k}"
    IO.println s!"at Bool: {← report (addAxiom k boolRule)}"
    IO.println s!"at the top cell: {← report (addAxiom k topRule)}"
