import V845TapeSplitJoin

namespace A023393LowTape
open V815A023393PriorOrders V815A023393PriorTrace V815A023393PriorGapCert

/-- Nibbles are supplied from least to most significant, above a final sentinel 1. -/
def digit (s : Nat) : Option (Nat × Nat) :=
  if s < 16 then none else some (s % 16, s / 16)

def numGrab : Nat → Nat → Option (List Nat × Nat)
  | 0,s => some ([],s)
  | n+1,s => do
    let (u,t) ← digit s
    let (v,r) ← numGrab n t
    return (u::v,r)

def numPath (s : Nat) : Option (List Nat × Nat) := do
  let (k,t) ← digit s
  numGrab k t

def numPaths : Nat → Nat → Option (List (List Nat) × Nat)
  | 0,s => some ([],s)
  | n+1,s => do
    let (u,t) ← numPath s
    let (v,r) ← numPaths n t
    return (u::v,r)

def visitN (step : Nat → Nat → Option Nat) : List Nat → Nat → Option Nat
  | [],s => some s
  | i::is,s => do
    let t ← step s i
    visitN step is t

private theorem visitN_mem {step : Nat → Nat → Option Nat}
    {is : List Nat} {s t i : Nat} (H : visitN step is s=some t) (I : i∈is) :
    ∃ u v, step u i = some v := by
  induction is generalizing s with
  | nil => simp at I
  | cons j js ih =>
    cases E : step s j with
    | none => simp [visitN,E] at H
    | some s' =>
      have J : visitN step js s'=some t := by simpa [visitN,E] using H
      rcases List.mem_cons.mp I with A|A
      · subst i
        exact ⟨s,s',E⟩
      · exact ih J A

def checkN (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat) :
    Nat → List Nat → List Nat → Nat → Option Nat
  | 0,_,_,_ => none
  | f+1,p,todo,s =>
    match digit s with
    | none => none
    | some (0,t) =>
      match numPath t with
      | none => none
      | some (q,r) => if cutOK W C (a::p) q then some r else none
    | some (k+1,t) =>
      match todo,numPaths k t with
      | x::xs,some (cuts,r) =>
        visitN (fun u i => if cuts.any (localCut W C a p x i) then some u
          else checkN W C a f (p.insertIdx i x) xs u) (List.range (p.length+1)) r
      | _,_ => none

theorem checkN_sound (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat)
    (fuel : Nat) (p todo : List Nat) (s t : Nat) (H : checkN W C a fuel p todo s=some t) :
    Part W C a todo p := by
  induction fuel generalizing p todo s t with
  | zero => simp [checkN] at H
  | succ f IH =>
    cases E : digit s with
    | none => simp [checkN,E] at H
    | some u =>
      rcases u with ⟨d,b⟩
      cases d with
      | zero =>
        cases B : numPath b with
        | none => simp [checkN,E,B] at H
        | some q =>
          rcases q with ⟨q,r⟩
          by_cases K : cutOK W C (a::p) q=true
          · exact part_of_cut K
          · simp [checkN,E,B,K] at H
      | succ k =>
        cases todo with
        | nil => simp [checkN,E] at H
        | cons x xs =>
          cases B : numPaths k b with
          | none => simp [checkN,E,B] at H
          | some u =>
            rcases u with ⟨cuts,r⟩
            let step (q : Nat) (i : Nat) : Option Nat :=
              if cuts.any (localCut W C a p x i) then some q
              else checkN W C a f (p.insertIdx i x) xs q
            have V : visitN step (List.range (p.length+1)) r=some t := by
              simpa [checkN,E,B,step] using H
            apply part_all_inserts
            intro i I
            obtain ⟨u,v,J⟩ := visitN_mem V (List.mem_range.mpr (Nat.lt_succ_of_le I))
            by_cases K : cuts.any (localCut W C a p x i)=true
            · obtain ⟨q,_,L⟩ := List.any_eq_true.mp K
              exact part_of_cut L
            · change (if cuts.any (localCut W C a p x i) then some u
                else checkN W C a f (p.insertIdx i x) xs u)=some v at J
              rw [if_neg K] at J
              exact IH _ _ _ _ J

end A023393LowTape
#print axioms A023393LowTape.checkN_sound

