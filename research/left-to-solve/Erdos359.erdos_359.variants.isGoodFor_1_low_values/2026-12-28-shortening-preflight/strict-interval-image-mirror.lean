import Lean
namespace Erdos359Mirror

def Icc (a b : Nat) := List.range' a (b + 1 - a)
def Iic (j : Nat) := List.range (j + 1)
def sum (s : List Nat) (f : Nat → Nat) := (s.map f).sum
scoped syntax:67 "∑ " ident " ∈ " term:67 ", " term:67 : term
macro_rules | `(∑ $i:ident ∈ $s, $a) => `(sum $s (fun $i => $a))

theorem mem_Icc {i a b : Nat} : i ∈ Icc a b ↔ a ≤ i ∧ i ≤ b := by
  simp only [Icc,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨i-a,by omega,by omega⟩

theorem mem_Iic {i j : Nat} : i ∈ Iic j ↔ i ≤ j := by
  simp [Iic,Nat.lt_succ_iff]

theorem right_mem_Icc {a b : Nat} : b ∈ Icc a b ↔ a ≤ b := by simp [mem_Icc]

theorem subset_iff {a b : List Nat} : a ⊆ b ↔ ∀ ⦃i⦄, i ∈ a → i ∈ b := Iff.rfl

theorem Icc_eq_empty_of_lt {a b : Nat} (h : b < a) : Icc a b = [] := by
  have : b + 1 - a = 0 := by omega
  simp [Icc,this]

theorem sum_empty (A : Nat → Nat) : sum [] A = 0 := rfl

theorem sum_congr {A B : Nat → Nat} {s t : List Nat}
    (st : s = t) (h : ∀ i ∈ t, A i = B i) : sum s A = sum t B := by
  subst st
  exact congrArg List.sum (List.map_congr_left h)

def Good (A : Nat → Nat) (j m : Nat) :=
  A j < m ∧ ∀ a b, Icc a b ⊆ Iic j → m ≠ ∑ i ∈ Icc a b, A i

def IsLeast (f : Nat → Prop) (m : Nat) :=
  f m ∧ ∀ x, f x → m ≤ x

theorem IsLeast.unique {f : Nat → Prop} {x y : Nat} (h : IsLeast f x) (g : IsLeast f y) : x = y :=
  Nat.le_antisymm (h.2 _ g.1) (g.2 _ h.1)

def IsGoodFor (A : Nat → Nat) (n : Nat) := A 0 = n ∧
  (∀ i j, i < j → A i < A j) ∧
  ∀ j, IsLeast (Good A j) (A (j+1))

-- Context-and-tactic mirror. Matching list intervals are definitional in pinned Mathlib.
private def B (i : Nat) : Nat := [1,2,4,5,8,10,14,15].getD i 0
private theorem P : ∀ j < 7, B j < B (j+1) ∧
    (∀ b ≤ j, ∀ a ≤ b, B (j+1) ≠ ∑ i ∈ Icc a b, B i) ∧
    ∀ m < B (j+1), B j < m → ∃ b ≤ j, ∃ a ≤ b, m = ∑ i ∈ Icc a b, B i := by decide

theorem certificate (A : Nat → Nat) (hA : IsGoodFor A 1) (i : Nat) (hi : i ≤ 7) : A i = B i := by
  have H (i) : i ≤ 7 → A i = B i := by
    refine Nat.caseStrongRecOn i (fun _ => hA.1) ?_
    intro j ih hj
    obtain ⟨p,q,r⟩ := P j hj
    have h (i) (hi : i ≤ j) := ih i hi (by omega)
    have k a b (s : Icc a b ⊆ Iic j) : ∑ i ∈ Icc a b, A i = ∑ i ∈ Icc a b, B i :=
      sum_congr rfl fun i hi => h i (mem_Iic.mp (s hi))
    refine (hA.2.2 j).unique ⟨⟨by grind,?_⟩,?_⟩
    · intro a b s
      grind [subset_iff,mem_Iic,right_mem_Icc,Icc_eq_empty_of_lt,sum_empty]
    · rintro m ⟨hm,t⟩
      grind [subset_iff,mem_Iic,mem_Icc]
  exact H i hi
-- Pointwise theorem at the same original image predicate and the same eight values.
theorem exactImage (A : Nat → Nat) (hA : IsGoodFor A 1) :
    (fun x => ∃ i, i ≤ 7 ∧ A i = x) =
      (fun x => x ∈ ([1,2,4,5,8,10,14,15] : List Nat)) := by
  have e : (Iic 7).map A = [1,2,4,5,8,10,14,15] := calc
    _ = (Iic 7).map B := List.map_congr_left fun i hi => certificate A hA i (mem_Iic.mp hi)
    _ = _ := by decide
  funext m
  apply propext
  rw [← e,List.mem_map]
  simp only [mem_Iic]

#print axioms mem_Icc
#print axioms mem_Iic
#print axioms Icc_eq_empty_of_lt
#print axioms sum_congr
#print axioms P
#print axioms certificate
#print axioms exactImage
end Erdos359Mirror
