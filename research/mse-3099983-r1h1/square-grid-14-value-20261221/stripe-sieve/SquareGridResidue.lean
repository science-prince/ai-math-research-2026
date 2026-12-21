import Lean
namespace SquareGridResidue

def sq (m x : Nat) : Bool :=
  (List.range m).any (fun r => (r*r)%m == x%m)

def legal (m a b c d : Nat) : Bool :=
  sq m (a+c) && sq m (a+d) && sq m (b+c) && sq m (b+d)

abbrev Finite (m : Nat) : Prop :=
  ∀ a b c d : Fin m, legal m a b c d = true → a=b ∨ c=d

theorem finite3 : Finite 3 := by decide
theorem finite4 : Finite 4 := by decide

theorem square_sound {m x r : Nat} (hm : 0 < m) (hr : x = r*r) :
    sq m x = true := by
  unfold sq
  apply List.any_eq_true.mpr
  refine ⟨r%m, List.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  rw [hr, ← Nat.mul_mod, beq_self_eq_true]

theorem sum_square_congr (m a c : Nat) :
    sq m ((a%m)+(c%m)) = sq m (a+c) := by
  unfold sq
  rw [← Nat.add_mod a c m]

theorem no_double_variation {m a b c d : Nat} (hm : 0 < m)
    (hF : Finite m) (h : legal m a b c d = true) :
    a%m=b%m ∨ c%m=d%m := by
  let A : Fin m := ⟨a%m,Nat.mod_lt _ hm⟩
  let B : Fin m := ⟨b%m,Nat.mod_lt _ hm⟩
  let C : Fin m := ⟨c%m,Nat.mod_lt _ hm⟩
  let D : Fin m := ⟨d%m,Nat.mod_lt _ hm⟩
  have H : legal m A B C D = true := by
    change legal m (a%m) (b%m) (c%m) (d%m) = true
    unfold legal
    rw [sum_square_congr, sum_square_congr, sum_square_congr, sum_square_congr]
    exact h
  exact (hF A B C D H).imp (congrArg Fin.val) (congrArg Fin.val)

theorem no_double_variation_3 {a b c d : Nat} (h : legal 3 a b c d = true) :
    a%3=b%3 ∨ c%3=d%3 :=
  no_double_variation (by decide) finite3 h

theorem no_double_variation_4 {a b c d : Nat} (h : legal 4 a b c d = true) :
    a%4=b%4 ∨ c%4=d%4 :=
  no_double_variation (by decide) finite4 h

theorem finite24 :
    ∀ r : Fin 24, (r : Nat)%2=1 → (r : Nat)%3≠0 → ((r : Nat)*(r : Nat))%24=1 := by
  decide

theorem sq_unit24 (r : Nat) (h2 : r%2=1) (h3 : r%3≠0) : (r*r)%24=1 := by
  have h24 := finite24 ⟨r%24,Nat.mod_lt _ (by decide)⟩
  have D2 : 2 ∣ 24 := by decide
  have D3 : 3 ∣ 24 := by decide
  have T2 := Nat.mod_mod_of_dvd r D2
  have T3 := Nat.mod_mod_of_dvd r D3
  have H : ((r%24)*(r%24))%24=1 := h24 (T2.trans h2) (by rw [T3]; exact h3)
  rw [Nat.mul_mod r r 24]
  exact H

def c (i : Nat) : Nat := match i with
  | 0 => 0
  | 1 => 5
  | 2 => 8
  | 3 => 11
  | 4 => 13
  | _ => 14

def compositions : Nat → Nat → List (List Nat)
  | 0, r => if r=0 then [[]] else []
  | t+1, r => (List.range (r+1)).flatMap fun i =>
      (compositions t (r-i)).map (i::·)

def cost (s : List Nat) : Nat := (s.map c).sum
def nonsingle (s : List Nat) : Bool := 1 < (s.filter (· != 0)).length

theorem finite_stripe :
    ((compositions 5 5).filter nonsingle).all
      (fun L => decide (18≤cost L ∧ (cost L=18 → 4∈L ∧ 1∈L))) = true := by
  decide

end SquareGridResidue
#print axioms SquareGridResidue.finite3
#print axioms SquareGridResidue.finite4
#print axioms SquareGridResidue.no_double_variation
#print axioms SquareGridResidue.sq_unit24
#print axioms SquareGridResidue.finite_stripe
