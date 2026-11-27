import KcoreSpec.CollExecCmd

/-! The readiness boundary of `kcore exec`. With today's empty
table, putting a Set frame under an alias of itself preserves its binding and value
but makes the pattern non-ready. The parser accepts the changed text. -/

namespace NonReadyPriorityTest
open KCore

private partial def aliasFrame (c : Semantics) : Term → Term
  | .app f ps => .app f (ps.map fun p =>
    match CExec.role c f, p with
    | some (.set, .concat), .var i => .as (.var i) i
    | _, _ => aliasFrame c p)
  | .as p i => .as (aliasFrame c p) i
  | .inj a b p => .inj a b (aliasFrame c p)
  | p => p

private def isRewrite : Kore.Sentence → Bool
  | .axiom a => match a.pattern with | .rewrites .. => true | _ => false
  | _ => false

private def check : IO Unit := do
  let .ok text := Kore.parseDefinition (← IO.FS.readFile "f2-examples/setcat.kompile.kore")
    | throw <| IO.userError "setcat syntax"
  let .ok d := Parse.parse text | throw <| IO.userError "setcat semantics"
  let config := "test/collexec/setcat-go.kore"
  let input ← IO.FS.readFile config
  let output ← IO.mkRef (#[] : Array String)
  let errors ← IO.mkRef (#[] : Array String)
  let run (c : Semantics) := CExec.execDefinition c config 1 100
    (fun line => output.modify (·.push line)) (fun line => errors.modify (·.push line))
  unless (← run d.sem) == 0 && (← output.get).contains "successors: 2" && (← errors.get).isEmpty do
    throw <| IO.userError "ready command did not return both successors"
  output.set #[]
  let ready ← IO.ofExcept (CExec.ready? d.sem)
  let x ← IO.ofExcept (ready.configOfText input)
  let ([next], true) := CExec.runFrom ready 100 1 x | throw <| IO.userError "expected branching drop step"
  if Exec.same next x then throw <| IO.userError "ready drop did not change the configuration"
  let some (drop, info) := (withPres d.sem.rules d.pres.rules).find? (fun (r, _) =>
      (CExec.ruleMatches d.sem 100 r x).any (·.2 == some true))
    | throw <| IO.userError "missing drop rule"
  let some (σ, _) := (CExec.ruleMatches d.sem 100 drop x).head? | throw <| IO.userError "drop binding"
  let high := { drop with lhs := aliasFrame d.sem drop.lhs }
  let low : Rule := { vars := [topCellSort], lhs := .var 0, rhs := .var 0, req := none, ens := none, prio := 200 }
  let lowInfo := { info with info := { info.info with uid := "fallback" }, names := ["Config"], label := none }
  let rules := ruleSentences { d.sem with rules := [high, low] } { d.pres with rules := [info, lowInfo] }
  let replaceRules (m : Kore.Module) :=
    if m.sentences.any isRewrite then { m with sentences := m.sentences.filter (fun a => !isRewrite a) ++ rules } else m
  let .ok parsed := Parse.parse { text with modules := text.modules.map replaceRules }
    | throw <| IO.userError "non-ready text refused by parser"
  let c := parsed.sem
  unless (← run c) == 4 && (← output.get).isEmpty && (← errors.get) == #["unsupported: readiness"] do
    throw <| IO.userError "non-ready command must report unsupported without successors"
  let [first, fallback] := c.rules | throw <| IO.userError "expected two rules"
  let .error "unsupported: readiness" := CExec.ready? c | throw <| IO.userError "non-ready runner accepted"
  let .error "unsupported: readiness" := CExec.configOfText c input | throw <| IO.userError "non-ready input evaluated"
  let subject := x
  unless CExec.execReady d.sem && !CExec.execReady c && !CExec.readyL c first.vars [first.lhs] &&
      first.prio == 50 && fallback.prio == 200 do throw <| IO.userError "readiness or priority"
  unless sortOfTerm c.patCtxNF first.vars first.lhs == some topCellSort && Exec.wellSorted c first.vars σ &&
      (CExec.patEval c σ first.lhs).any (Exec.same subject) && CExec.matchVal c 100 first σ == some true do
    throw <| IO.userError "lost the sorted match at priority 50"
  let some (some y) := CExec.evalT c 100 σ first.rhs | throw <| IO.userError "drop right-hand side"
  unless !Exec.same y subject && c.sortOf y == some topCellSort && CExec.ensVal c 100 first σ == some true &&
      CExec.predVal c 100 σ first.post == some true do throw <| IO.userError "drop successor"
  unless (CExec.ruleMatches c 100 first subject).isEmpty && !CExec.outOfFuel c 100 subject &&
      CExec.sameL (CExec.successorsN c 100 subject) [subject] do throw <| IO.userError "unchecked priority fallback"

#eval check

end NonReadyPriorityTest
