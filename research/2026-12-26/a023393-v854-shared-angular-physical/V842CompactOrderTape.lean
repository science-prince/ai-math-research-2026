import V837EarlyBase

namespace A023393LowTape
open V815A023393PriorOrders V815A023393PriorTrace V815A023393PriorGapCert

/-- An externally generated string proposes cuts only. All cuts are checked.
A zero header denotes a closed prefix. A nonzero header gives the number
of portable insertion-cut tails (offset by one). -/
def grab : Nat → List Nat → Option (List Nat × List Nat)
  | 0,s => some ([],s)
  | k+1,x::xs => do
    let (u,v) ← grab k xs
    return (x::u,v)
  | _,[] => none

def takePath : List Nat → Option (List Nat × List Nat)
  | [] => none
  | n::xs => grab n xs

def takePaths : Nat → List Nat → Option (List (List Nat) × List Nat)
  | 0,xs => some ([],xs)
  | n+1,xs => do
    let (p,xs) ← takePath xs
    let (ps,ys) ← takePaths n xs
    return (p::ps,ys)

def visit (step : List Nat → Nat → Option (List Nat)) :
    List Nat → List Nat → Option (List Nat)
  | [],s => some s
  | i::is,s => do
    let t ← step s i
    visit step is t

private theorem visit_mem {step : List Nat → Nat → Option (List Nat)}
    {is s t : List Nat} (H : visit step is s = some t) {i : Nat} (I : i ∈ is) :
    ∃ u v, step u i = some v := by
  induction is generalizing s with
  | nil => simp at I
  | cons j js ih =>
    cases E : step s j with
    | none => simp [visit,E] at H
    | some s' =>
      have H' : visit step js s' = some t := by simpa [visit,E] using H
      rcases List.mem_cons.mp I with Eq|M
      · subst i
        exact ⟨s,s',E⟩
      · exact ih H' M

def compactCheck (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat) :
    Nat → List Nat → List Nat → List Nat → Option (List Nat)
  | 0,_,_,_ => none
  | _+1,p,_,0::s =>
    match takePath s with
    | none => none
    | some (path,t) => if cutOK W C (a::p) path then some t else none
  | f+1,p,x::xs,(k+1)::s =>
    match takePaths k s with
    | none => none
    | some (cuts,t) =>
      visit (fun r i => if cuts.any (localCut W C a p x i) then some r
        else compactCheck W C a f (p.insertIdx i x) xs r) (List.range (p.length+1)) t
  | _,_,_,_ => none

theorem compactCheck_sound (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat)
    (fuel : Nat) (p todo s t : List Nat) (H : compactCheck W C a fuel p todo s=some t) :
    Part W C a todo p := by
  induction fuel generalizing p todo s t with
  | zero => simp [compactCheck] at H
  | succ f IH =>
    cases s with
    | nil => simp [compactCheck] at H
    | cons tag tail =>
      cases tag with
      | zero =>
        cases E : takePath tail with
        | none => simp [compactCheck,E] at H
        | some v =>
          rcases v with ⟨path,rest⟩
          by_cases K : cutOK W C (a::p) path=true
          · intro l S _ G
            exact (cutOK_sound K) (good_sublist W C (S.cons_cons a) G)
          · simp [compactCheck,E,K] at H
      | succ k =>
        cases todo with
        | nil => simp [compactCheck] at H
        | cons x xs =>
          cases E : takePaths k tail with
          | none => simp [compactCheck,E] at H
          | some v =>
            rcases v with ⟨cuts,rest⟩
            let step (r : List Nat) (i : Nat) : Option (List Nat) :=
              if cuts.any (localCut W C a p x i) then some r
              else compactCheck W C a f (p.insertIdx i x) xs r
            have V : visit step (List.range (p.length+1)) rest = some t := by
              simpa [compactCheck,E,step] using H
            apply part_all_inserts
            intro i I
            obtain ⟨u,v,J⟩ := visit_mem V (List.mem_range.mpr (Nat.lt_succ_of_le I))
            by_cases K : cuts.any (localCut W C a p x i)=true
            · obtain ⟨path,_,L⟩ := List.any_eq_true.mp K
              have B : ¬ Good W C (a::p.insertIdx i x) := cutOK_sound L
              intro l S _ G
              exact B (good_sublist W C (S.cons_cons a) G)
            · change (if cuts.any (localCut W C a p x i) then some u
                else compactCheck W C a f (p.insertIdx i x) xs u) = some v at J
              rw [if_neg K] at J
              exact IH _ _ _ _ J

end A023393LowTape
#print axioms A023393LowTape.compactCheck_sound

