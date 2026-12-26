import V815PhysicalRailLibrary
import Lean.DeclarationRange

open Lean Elab Command
set_option maxRecDepth 1000
set_option maxHeartbeats 8000000

run_cmd do
  let e ← getEnv
  let some modIdx := e.getModuleIdx? `V815PhysicalRailLibrary
    | throwError "Expected verified geometry module not found"
  let all := e.constants.fold (init := #[]) (fun a n _ =>
    if e.getModuleIdxFor? n == some modIdx then a.push n else a)
  let mut declared := 0
  let mut located := 0
  for n in all do
    let k := (privateToUserName n).toString
    if k.startsWith "V815A023393" && (k.splitOn ".").length == 2 then
      declared := declared+1
      if let some q ← findDeclarationRanges? n then
        located := located+1
        IO.println s!"SPAN {q.range.pos.line} {q.range.pos.column} {q.range.endPos.line} {q.range.endPos.column} {q.selectionRange.pos.line} {q.selectionRange.pos.column} {k}"
  IO.println s!"RANGES {located} / {declared}"

