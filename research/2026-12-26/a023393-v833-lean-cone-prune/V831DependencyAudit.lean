import V829LiteralFirst
import V826LiteralMiddle
import Lean.Util.FoldConsts

open Lean Elab Command

set_option maxRecDepth 2000
set_option maxHeartbeats 10000000

private def mo (e : Environment) (n : Name) : String :=
  match e.getModuleIdxFor? n with
  | some i => e.header.moduleNames[i.toNat]!.toString
  | none => ""

private def project (s : String) : Bool :=
  s.startsWith "V7" || s.startsWith "V8" || s == "RealCirculation"

private def collect (e : Environment) (root : Name) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut work : Array Name := #[root]
  let mut cursor := 0
  let mut missing := 0
  while cursor < work.size do
    let n := work[cursor]!
    cursor := cursor+1
    if !seen.contains n then
      let m := mo e n
      if project m then
        let some inf := e.find? n | throwError "Missing project declaration {n}"
        if (match inf with | .thmInfo _ => true | _ => false) && (inf.value? (allowOpaque:=true)).isNone then
          missing := missing+1
        seen := seen.insert n
        for k in inf.getUsedConstantsAsSet do
          if !seen.contains k && project (mo e k) then
            work := work.push k
  IO.println s!"ROOT {root} COUNT {seen.size} MISSING {missing}"
  for n in seen do
    let m := mo e n
    IO.println s!"NEED {m} {privateToUserName n}"

run_cmd do
  let e ← getEnv
  collect e `A023393OriginalFirstCompactLiteral.exact_first_compact_literal
  collect e `A023393OriginalMiddleLiteral.exact_middle_literal

