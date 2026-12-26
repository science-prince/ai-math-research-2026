import V851FastTapeArithmeticV2

namespace A023393LowTape
open V815A023393PriorOrders V815A023393PriorTrace V815A023393PriorGapCert

def digitL : List Nat → Option (Nat × List Nat)
  | [] => none
  | n::ns => some (n,ns)

def grabL : Nat → List Nat → Option (List Nat × List Nat)
  | 0,s => some ([],s)
  | n+1,s => do
    let (u,t) ← digitL s
    let (v,r) ← grabL n t
    return (u::v,r)

def pathL (s : List Nat) : Option (List Nat × List Nat) := do
  let (k,t) ← digitL s
  grabL k t

def pathLs : Nat → List Nat → Option (List (List Nat) × List Nat)
  | 0,s => some ([],s)
  | n+1,s => do
    let (u,t) ← pathL s
    let (v,r) ← pathLs n t
    return (u::v,r)

def visitL (step : List Nat → Nat → Option (List Nat)) : List Nat → List Nat → Option (List Nat)
  | [],s => some s
  | i::is,s => do
    let t ← step s i
    visitL step is t

private theorem visitL_mem {step : List Nat → Nat → Option (List Nat)}
    {is s t : List Nat} {i : Nat} (H : visitL step is s=some t) (I : i∈is) :
    ∃ u v, step u i = some v := by
  induction is generalizing s with
  | nil => simp at I
  | cons j js ih =>
    cases E : step s j with
    | none => simp [visitL,E] at H
    | some s' =>
      have J : visitL step js s'=some t := by simpa [visitL,E] using H
      rcases List.mem_cons.mp I with A|A
      · subst i
        exact ⟨s,s',E⟩
      · exact ih J A

def checkL (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat) :
    Nat → List Nat → List Nat → List Nat → Option (List Nat)
  | 0,_,_,_ => none
  | f+1,p,todo,s =>
    match digitL s with
    | none => none
    | some (0,t) =>
      match pathL t with
      | none => none
      | some (q,r) => if directCut W C (a::p) q then some r else none
    | some (k+1,t) =>
      match todo,pathLs k t with
      | x::xs,some (cuts,r) =>
        visitL (fun u i =>
          match digitL u with
          | none => none
          | some (0,v) => checkL W C a f (p.insertIdx i x) xs v
          | some (j+1,v) =>
            match cuts[j]? with
            | none => none
            | some q => if directLocal W C a p x i q then some v else none)
          (List.range (p.length+1)) r
      | _,_ => none

theorem checkL_sound (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat)
    (fuel : Nat) (p todo : List Nat) (s t : List Nat) (H : checkL W C a fuel p todo s=some t) :
    Part W C a todo p := by
  induction fuel generalizing p todo s t with
  | zero => simp [checkL] at H
  | succ f IH =>
    cases E : digitL s with
    | none => simp [checkL,E] at H
    | some u =>
      rcases u with ⟨d,b⟩
      cases d with
      | zero =>
        cases B : pathL b with
        | none => simp [checkL,E,B] at H
        | some q =>
          rcases q with ⟨q,r⟩
          by_cases K : directCut W C (a::p) q=true
          · exact directPartOfCut K
          · simp [checkL,E,B,K] at H
      | succ k =>
        cases todo with
        | nil => simp [checkL,E] at H
        | cons x xs =>
          cases B : pathLs k b with
          | none => simp [checkL,E,B] at H
          | some u =>
            rcases u with ⟨cuts,r⟩
            let step (u : List Nat) (i : Nat) : Option (List Nat) :=
              match digitL u with
              | none => none
              | some (0,v) => checkL W C a f (p.insertIdx i x) xs v
              | some (j+1,v) =>
                match cuts[j]? with
                | none => none
                | some q => if directLocal W C a p x i q then some v else none
            have V : visitL step (List.range (p.length+1)) r=some t := by
              simpa [checkL,E,B,step] using H
            apply part_all_inserts
            intro i I
            obtain ⟨u,v,J⟩ := visitL_mem V (List.mem_range.mpr (Nat.lt_succ_of_le I))
            cases Z : digitL u with
            | none => simp [step,Z] at J
            | some q =>
              rcases q with ⟨d,h⟩
              cases d with
              | zero => exact IH _ _ _ _ (by simpa only [step,Z] using J)
              | succ j =>
                cases Q : cuts[j]? with
                | none => simp [step,Z,Q] at J
                | some q =>
                  by_cases K : directLocal W C a p x i q=true
                  · exact directPartOfCut K
                  · simp [step,Z,Q,K] at J

end A023393LowTape
#print axioms A023393LowTape.checkL_sound
