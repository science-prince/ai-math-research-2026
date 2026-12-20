import Std

namespace Green21Finite59

def fits (xs : List Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, (x+16*y+55*z)%59 ≠ 0

theorem fits_mono {xs ys : List Nat} (hsub : xs ⊆ ys)
    (h : fits ys) : fits xs :=
  fun a ha b hb c hc => h a (hsub ha) b (hsub hb) c (hsub hc)

def pairBan (v : Nat) : List Nat :=
  [ (47*v)%59, (26*v)%59, (19*v)%59, (54*v)%59, (25*v)%59, (28*v)%59 ]

def tripleBan (v w : Nat) : List Nat :=
  [ (15*v+4*w)%59, (15*w+4*v)%59, (11*v+15*w)%59,
    (11*w+15*v)%59, (43*v+4*w)%59, (43*w+4*v)%59 ]

def ban (v : Nat) (old : List Nat) : List Nat :=
  pairBan v ++ old.flatMap (tripleBan v)

theorem pair_sound {v b : Nat} {xs : List Nat} (hv : v ∈ xs)
    (hb : b ∈ xs) (hm : b ∈ pairBan v) : ¬ fits xs := by
  intro h
  simp only [pairBan, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he | he | he | he
  · exact h b hb v hv v hv (by omega)
  · exact h v hv b hb v hv (by omega)
  · exact h v hv v hv b hb (by omega)
  · exact h v hv b hb b hb (by omega)
  · exact h b hb v hv b hb (by omega)
  · exact h b hb b hb v hv (by omega)

theorem triple_sound {v w b : Nat} {xs : List Nat} (hv : v ∈ xs)
    (hw : w ∈ xs) (hb : b ∈ xs) (hm : b ∈ tripleBan v w) : ¬ fits xs := by
  intro h
  simp only [tripleBan, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he | he | he | he
  · exact h v hv w hw b hb (by omega)
  · exact h w hw v hv b hb (by omega)
  · exact h v hv b hb w hw (by omega)
  · exact h w hw b hb v hv (by omega)
  · exact h b hb v hv w hw (by omega)
  · exact h b hb w hw v hv (by omega)

theorem ban_sound {v b : Nat} {old xs : List Nat} (hv : v ∈ xs)
    (hb : b ∈ xs) (hsub : old ⊆ xs) (hm : b ∈ ban v old) : ¬ fits xs := by
  rw [ban, List.mem_append, List.mem_flatMap] at hm
  rcases hm with hp | ⟨w, hw, ht⟩
  · exact pair_sound hv hb hp
  · exact triple_sound hv (hsub hw) hb ht

def branches : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: branches xs

theorem branch_sound {x : Nat} {ys rest : List Nat}
    (h : (x::ys).Sublist rest) :
    ∃ ts, (x,ts) ∈ branches rest ∧ ys.Sublist ts := by
  induction rest with
  | nil => cases h
  | cons a as ih =>
    cases h with
    | cons _ hs =>
      obtain ⟨ts,hm,ht⟩ := ih hs
      exact ⟨ts,List.mem_cons_of_mem _ hm,ht⟩
    | cons_cons _ hs =>
      exact ⟨as, List.mem_cons_self, hs⟩

def keep (v : Nat) (old : List Nat) (w : Nat) : Bool :=
  !(ban v old).contains w

def noExt : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | k+1, rest, old =>
    (branches rest).all fun (v,rs) =>
      k > rs.length || noExt k (rs.filter (keep v old)) (v::old)

theorem noExt_sound {k : Nat} {chosen rest old : List Nat}
    (hsub : chosen.Sublist rest) (hlen : chosen.length = k)
    (hno : noExt k rest old = true) : ¬ fits (chosen ++ old) := by
  induction k generalizing chosen rest old with
  | zero => simp [noExt] at hno
  | succ k ih =>
    intro hf
    cases chosen with
    | nil => simp at hlen
    | cons v vs =>
      have hl : vs.length = k := by simpa using hlen
      obtain ⟨ts,hm,hs⟩ := branch_sound hsub
      rw [noExt, List.all_eq_true] at hno
      have hbranch := hno (v,ts) hm
      have hsz : k ≤ ts.length := hl ▸ hs.length_le
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbranch
      have hbranch := hbranch.resolve_left (by omega)
      have hfit : fits (vs ++ v::old) := fits_mono (by
        intro x hx
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm, or_comm] using hx) hf
      have hkeep : vs.filter (keep v old) = vs := by
        apply List.filter_eq_self.mpr
        intro w hw
        have hv' : v ∈ v::vs ++ old := by simp
        have hw' : w ∈ v::vs ++ old := by simp [hw]
        have hold : old ⊆ v::vs ++ old := by
          intro x hx; simp [hx]
        have hbad : w ∉ ban v old := fun hh => ban_sound hv' hw' hold hh hf
        simpa [keep, List.contains_iff_mem] using hbad
      have hs' := hs.filter (keep v old)
      rw [hkeep] at hs'
      exact ih hs' hl hbranch hfit

def start : List Nat := (List.range' 2 57).filter (keep 1 [])

def minSubsumCheck : Bool :=
  (List.range' 1 7).all fun i =>
    ( ((if i.testBit 0 then 1 else 0) + (if i.testBit 1 then 16 else 0)
     + (if i.testBit 2 then 55 else 0)) % 59 ) != 0

theorem validSubsum : minSubsumCheck = true := by decide

def height (t : Nat) : Nat := t%59 + (16*t)%59 + (55*t)%59
theorem exactHeight : (List.range' 1 58).all (fun t => 38 ≤ height t) = true ∧
    height 12 = 38 := by decide

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem excludeAnchoredNineIfChecked
    (certNoNine : noExt 8 start [1] = true) {ys : List Nat}
    (hs : ys.Sublist (List.range' 2 57)) (hl : ys.length = 8) :
    ¬ fits (ys ++ [1]) := by
  intro hf
  have hkeep : ys.filter (keep 1 []) = ys := by
    apply List.filter_eq_self.mpr
    intro w hw
    have hv' : 1 ∈ ys ++ [1] := by simp
    have hw' : w ∈ ys ++ [1] := by simp [hw]
    have hbad : w ∉ ban 1 [] :=
      fun hh => ban_sound hv' hw' (by simp) hh hf
    simpa [keep, List.contains_iff_mem] using hbad
  have hs' := hs.filter (keep 1 [])
  rw [hkeep] at hs'
  exact noExt_sound hs' hl certNoNine hf

def classes : List (List Nat) :=
  [ [1,4,9,15,35,50], [2,3,22,24,30,33,55], [5,8,16,20,32,41,52,53],
    [6,10,31,43,45,48,51], [7,21,23,26,28,29,56,58], [11,17,19,25,37,46,47],
    [12,13,14,18,34,40,42,44], [27,36,38,39,49,54,57] ]

theorem certPartition :
    classes.length = 8 ∧ classes.flatten.length = 58 ∧
      (List.range' 1 58).all (fun v => classes.flatten.count v == 1) = true := by decide

def auditClass (xs : List Nat) : Bool :=
  xs.all fun x => xs.all fun y => xs.all fun z => (x+16*y+55*z)%59 != 0

theorem certClasses : classes.all auditClass = true := by decide

theorem validClass {xs : List Nat} (hx : xs ∈ classes) : fits xs := by
  have h := List.all_eq_true.mp certClasses xs hx
  simpa only [fits, auditClass, List.all_eq_true, bne_iff_ne] using h

#print axioms certPartition
#print axioms certClasses
#print axioms validClass
#print axioms validSubsum
#print axioms exactHeight
#print axioms noExt_sound
#print axioms excludeAnchoredNineIfChecked
end Green21Finite59
