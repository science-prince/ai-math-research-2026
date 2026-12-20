import Std
set_option maxHeartbeats 2000000
namespace MatchedCliques

def opp (a i : Nat) : Nat :=
  if (a+1)/2 ≤ i then i-(a+1)/2 else i+a-(a+1)/2

def Row (a i x y : Nat) : Prop :=
  x+y=2*i ∨ x+y+1=2*i ∨ x+y=2*i+2*a ∨ x+y+1=2*i+2*a

theorem opp_data (a i : Nat) (hi : i<a) :
    opp a i<a ∧ Row a i (opp a i) (opp a i+a) := by
  unfold opp Row
  split <;> omega

theorem opp_injective (a i j : Nat) (hi : i<a) (hj : j<a)
    (h : opp a i=opp a j) : i=j := by
  unfold opp at h
  split at h <;> split at h <;> omega

def raw (a j : Nat) : Nat := a/2+2*(j/2)+a*(j%2)

def spill (a j : Nat) : Nat :=
  if 2*a ≤ raw a j then raw a j-2*a else raw a j

theorem spill_first (a : Nat) (ha : 0<a) :
    spill a 0 = opp a 0 ∧ spill a 1 = opp a 0+a := by
  have hq : ¬ (a+1)/2 ≤ 0 := by omega
  have h0 : ¬ 2*a ≤ raw a 0 := by simp [raw]; omega
  have h1 : ¬ 2*a ≤ raw a 1 := by simp [raw]; omega
  simp only [spill, if_neg h0, if_neg h1, opp, if_neg hq]
  simp [raw]
  omega

theorem spill_bound (a j : Nat) (hj : j<a) : spill a j<2*a := by
  unfold spill raw
  have ep : j%2=0 ∨ j%2=1 := by omega
  rcases ep with ep|ep <;> simp only [ep, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;>
    split <;> omega

theorem spill_injective (a i j : Nat) (hi : i<a) (hj : j<a)
    (h : spill a i = spill a j) : i=j := by
  unfold spill raw at h
  have ep : i%2=0 ∨ i%2=1 := by omega
  have eq : j%2=0 ∨ j%2=1 := by omega
  rcases ep with ep|ep <;> rcases eq with eq|eq <;>
    simp only [ep,eq,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at h <;>
    split at h <;> (try split at h) <;> omega

theorem spill_row (a j : Nat) (hj : j+1<a) : Row a j (spill a j) (spill a (j+1)) := by
  unfold Row spill raw
  have ep : j%2=0 ∨ j%2=1 := by omega
  rcases ep with ep|ep
  · have eq : (j+1)%2=1 := by omega
    simp only [ep,eq,Nat.mul_zero,Nat.mul_one,Nat.add_zero]
    split <;> split <;> omega
  · have eq : (j+1)%2=0 := by omega
    simp only [ep,eq,Nat.mul_zero,Nat.mul_one,Nat.add_zero]
    split <;> split <;> omega

def E (a b : Nat) : Nat × Nat := if a≤b then (a,b) else (b,a)
def trace : List Nat → List (Nat × Nat)
  | x::y::rest => E x y :: trace (y::rest)
  | _ => []

theorem trace_join (L R : List Nat) (a b : Nat) :
    trace ((L++[a])++(b::R)) =
      trace (L++[a]) ++ E a b :: trace (b::R) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons u V =>
      change E x u :: trace (((u::V)++[a])++(b::R)) = _
      rw [ih]
      rfl

theorem join_nodup (L R : List Nat) (m : Nat)
    (hL : L.Nodup) (hR : R.Nodup)
    (h1 : ∀ x ∈ L, x<m) (h2 : ∀ x ∈ R, m≤x) :
    (L++R).Nodup := by
  refine List.nodup_append.mpr ⟨hL,hR,?_⟩
  intro x hx y hy
  have := h1 x hx
  have := h2 y hy
  omega

theorem paired_count (a b s : Nat) (ha : s≤a) (hb : s≤b) :
    2*s+(a-s)+(b-s)+1=a+b+1 := by omega

theorem edge_symm (x y : Nat) : E x y = E y x := by
  by_cases h : x≤y <;> by_cases k : y≤x
  · have he : x=y := by omega
    simp [he]
  · simp [E,h,k]
  · simp [E,h,k]
  · omega

theorem paired_splice (L R : List Nat) (x y z w : Nat) :
    (trace ((L++[y])++(w::R)) ++ trace [y,x,z,w]).Perm
      (trace (L++[y]) ++ trace (w::R) ++ [E x y, E x z, E z w, E y w]) := by
  rw [trace_join]
  change ((trace (L++[y]) ++ E y w :: trace (w::R)) ++ [E y x,E x z,E z w]).Perm _
  rw [edge_symm y x, List.append_assoc, List.append_assoc]
  apply List.Perm.append_left
  have h : (E y w :: (trace (w::R) ++ [E x y,E x z,E z w])).Perm
      (trace (w::R) ++ E y w :: [E x y,E x z,E z w]) := List.perm_middle.symm
  exact h.trans (List.Perm.append_left _ (by
    simpa using (List.perm_append_comm (l₁ := [E y w]) (l₂ := [E x y,E x z,E z w]))))

#print axioms paired_splice
#print axioms opp_data
#print axioms opp_injective
#print axioms spill_first
#print axioms spill_bound
#print axioms spill_injective
#print axioms spill_row
#print axioms trace_join
#print axioms join_nodup
#print axioms paired_count
end MatchedCliques
