import V851FastTapeArithmeticV2

namespace A023393LowTape
open V815A023393PriorOrders V815A023393PriorTrace V815A023393PriorGapCert

def digitA : List Nat → Option (Nat × List Nat)
  | [] => none
  | n::ns => some (n,ns)

def grabA : Nat → List Nat → Option (List Nat × List Nat)
  | 0,s => some ([],s)
  | n+1,s => do
    let (u,t) ← digitA s
    let (v,r) ← grabA n t
    return (u::v,r)

def pathA (s : List Nat) : Option (List Nat × List Nat) := do
  let (k,t) ← digitA s
  grabA k t

def pathsA : Nat → List Nat → Option (List (List Nat) × List Nat)
  | 0,s => some ([],s)
  | n+1,s => do
    let (u,t) ← pathA s
    let (v,r) ← pathsA n t
    return (u::v,r)

def visitA (step : List Nat → Nat → Option (List Nat)) : List Nat → List Nat → Option (List Nat)
  | [],s => some s
  | i::is,s => do
    let t ← step s i
    visitA step is t

private theorem visitA_mem {step : List Nat → Nat → Option (List Nat)}
    {is s t : List Nat} {i : Nat} (H : visitA step is s=some t) (I : i∈is) :
    ∃ u v, step u i = some v := by
  induction is generalizing s with
  | nil => simp at I
  | cons j js ih =>
    cases E : step s j with
    | none => simp [visitA,E] at H
    | some s' =>
      have J : visitA step js s'=some t := by simpa [visitA,E] using H
      rcases List.mem_cons.mp I with A|A
      · subst i
        exact ⟨s,s',E⟩
      · exact ih J A

def checkA (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat) :
    Nat → List Nat → List Nat → List Nat → Option (List Nat)
  | 0,_,_,_ => none
  | f+1,p,todo,s =>
    match digitA s with
    | none => none
    | some (0,t) =>
      match pathA t with
      | none => none
      | some (q,r) => if directCut W C (a::p) q then some r else none
    | some (k+1,t) =>
      match digitA t with
      | none => none
      | some (x,u) =>
        if todo.contains x then
          match pathsA k u with
          | none => none
          | some (cuts,r) =>
            visitA (fun u i =>
              match digitA u with
              | none => none
              | some (0,v) => checkA W C a f (p.insertIdx i x) (todo.erase x) v
              | some (j+1,v) =>
                match cuts[j]? with
                | none => none
                | some q => if directLocal W C a p x i q then some v else none)
              (List.range (p.length+1)) r
        else none

theorem checkA_sound (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat)
    (fuel : Nat) (p todo : List Nat) (s t : List Nat) (H : checkA W C a fuel p todo s=some t) :
    Part W C a todo p := by
  induction fuel generalizing p todo s t with
  | zero => simp [checkA] at H
  | succ f IH =>
    cases E : digitA s with
    | none => simp [checkA,E] at H
    | some u =>
      rcases u with ⟨d,b⟩
      cases d with
      | zero =>
        cases B : pathA b with
        | none => simp [checkA,E,B] at H
        | some q =>
          rcases q with ⟨q,r⟩
          by_cases K : directCut W C (a::p) q=true
          · exact directPartOfCut K
          · simp [checkA,E,B,K] at H
      | succ k =>
        cases Z : digitA b with
        | none => simp [checkA,E,Z] at H
        | some z =>
          rcases z with ⟨x,z⟩
          by_cases X : todo.contains x=true
          · cases B : pathsA k z with
            | none => simp [checkA,E,Z,B] at H
            | some u =>
              rcases u with ⟨cuts,r⟩
              let step (u : List Nat) (i : Nat) : Option (List Nat) :=
                match digitA u with
                | none => none
                | some (0,v) => checkA W C a f (p.insertIdx i x) (todo.erase x) v
                | some (j+1,v) =>
                  match cuts[j]? with
                  | none => none
                  | some q => if directLocal W C a p x i q then some v else none
              have E' : x ∈ todo ∧ visitA step (List.range (p.length+1)) r=some t := by
                simpa [checkA,E,Z,B,step] using H
              have V := E'.2
              apply part_todo_transport (List.perm_cons_erase (List.contains_iff_mem.mp X))
              apply part_all_inserts
              intro i I
              obtain ⟨u,v,J⟩ := visitA_mem V (List.mem_range.mpr (Nat.lt_succ_of_le I))
              cases Z : digitA u with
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
          · simp [checkA,E,Z] at H
            exact (X (List.contains_iff_mem.mpr H.1)).elim

end A023393LowTape
#print axioms A023393LowTape.checkA_sound
