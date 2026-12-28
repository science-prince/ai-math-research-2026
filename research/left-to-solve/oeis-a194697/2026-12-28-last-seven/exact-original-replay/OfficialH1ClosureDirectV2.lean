import Lean
import NarrowOfficialH1DirectV4
import RoomInput1
import RoomInput2
import RoomInput3
import RoomInput4ReboundV2

namespace Wider70H1ClosureDiagnostic

theorem exact_narrow_leaf : OMA.R_oeis_a194697_R1_H1_R1.H1 :=
  Wider70OfficialH1Direct.exact_quiet_from_accepted_room (OMA.R_oeis_a194433_R1_H1_R1.roomEmptyFromInputs
    Wider70CachedLeaf1.solution Wider70CachedLeaf2.solution Wider70CachedLeaf3.solution
    Wider70CachedLeaf4.solution)

#print axioms exact_narrow_leaf
open Lean Elab Command

private def projectModule (env : Environment) (n : Name) : String :=
  ((env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!.toString)).getD env.header.mainModule.toString

private partial def rangeNearest (n : Name) : CommandElabM (Option DeclarationRange) := do
  if n.isAnonymous then return none
  match ← Lean.findDeclarationRanges? n with
  | some r => return some r.range
  | none => rangeNearest n.getPrefix

private partial def dependencyRows (env : Environment) (admit : String→Bool)
    (queue : List Name) (seen : NameSet) (out : Array Json) : CommandElabM (Array Json) := do
  match queue with
  | [] => return out
  | n::q =>
    if seen.contains n then return ← dependencyRows env admit q seen out
    let seen := seen.insert n
    let mod := projectModule env n
    if !admit mod then return ← dependencyRows env admit q seen out
    let some info := env.find? n | return ← dependencyRows env admit q seen out
    let refs := info.getUsedConstantsAsSet.toList
    let desc ← rangeNearest n
    let fields := [("name",toJson n.toString),("module",toJson mod),
      ("declRange",match desc with
        | none => Json.null
        | some r => toJson [r.pos.line,r.pos.column,r.endPos.line,r.endPos.column])]
    dependencyRows env admit (refs++q) seen (out.push (Json.mkObj fields))

elab "#WiderExportClosure" : command => do
  let env ← getEnv
  let admit (mod : String) := mod.startsWith "OMA" || mod.startsWith "Room" ||
    mod.startsWith "Narrow" || mod.startsWith "Actual" || mod.startsWith "Wider" ||
    mod.startsWith "Dyad" || mod.startsWith "Compact" || mod.startsWith "Split" ||
    mod.startsWith "Registered" || mod.startsWith "Legacy" || mod.startsWith "Exact" ||
    mod.startsWith "Catalogue" || mod.startsWith "Conditional" || mod.startsWith "Concrete" ||
    mod.startsWith "Complete" || mod==env.header.mainModule.toString
  let rows ← dependencyRows env admit [``exact_narrow_leaf] {} #[]
  let json := (Json.arr rows).compress
  liftIO <| IO.FS.writeFile "/content/lts-wider70-a194697-offline/A194697-H1-KernelDependencyRanges-Direct-V2.json" json
  logInfo m!"WIDER_H1_CLOSURE {rows.size} declarations"
#WiderExportClosure
end Wider70H1ClosureDiagnostic
