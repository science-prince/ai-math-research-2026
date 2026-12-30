
namespace CubicScalarEmbedding

open Lean.Grind Std CubicActualSelectedMinor CubicActualRootValues CubicOrderCore
  CubicActualCauchyCoefficient CubicSameActualMinor
open CubicSyntheticRoots (numericDet pascalChoose)
open CubicNumericActualDet (completeChoices)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E F : Type} [Field E] [Field F]

structure Embedding (φ : E→F) : Prop where
  inj : Function.Injective φ
  zero : φ 0=0
  one : φ 1=1
  add : ∀ a b,φ (a+b)=φ a+φ b
  mul : ∀ a b,φ (a*b)=φ a*φ b
  sub : ∀ a b,φ (a-b)=φ a-φ b
  nat : ∀ n : Nat,φ (n:E)=(n:F)
  int : ∀ n : Int,φ (n:E)=(n:F)

theorem map_power (φ : E→F) (hf : Embedding φ) (x : E) (n : Nat) :
    φ (x^n)=φ x^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,hf.one]
  | succ n ih => simp only [Semiring.pow_succ,hf.mul,ih]

theorem map_inverse (φ : E→F) (hf : Embedding φ) (x : E) : φ x⁻¹=(φ x)⁻¹ := by
  by_cases x0 : x=0
  · rw [x0,Field.inv_zero,hf.zero,Field.inv_zero]
  · have b : φ x≠0 := fun e=>x0 (hf.inj (e.trans hf.zero.symm))
    have e := congrArg φ (Field.mul_inv_cancel x0)
    rw [hf.mul,hf.one] at e
    have p := Field.mul_inv_cancel b
    grind only

theorem map_neg (φ : E→F) (hf : Embedding φ) (x : E) : φ (-x)= -(φ x) := by
  have e : -x=0-x := by grind only
  rw [e,hf.sub,hf.zero]
  grind only

theorem map_list_sum {I : Type} (φ : E→F) (hf : Embedding φ) (xs : List I) (f : I→E) :
    φ ((xs.map f).sum)=(xs.map (fun i=>φ (f i))).sum := by
  induction xs with
  | nil => exact hf.zero
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,hf.add,ih]

theorem map_list_product {I : Type} (φ : E→F) (hf : Embedding φ) (xs : List I) (f : I→E) :
    φ ((xs.map f).prod)=(xs.map (fun i=>φ (f i))).prod := by
  induction xs with
  | nil => exact hf.one
  | cons i xs ih => simp only [List.map_cons,List.prod_cons,hf.mul,ih]

theorem map_numeric_det {n : Nat} (φ : E→F) (hf : Embedding φ) (M : Fin n→Fin n→E) :
    φ (numericDet M (completeChoices E n))=
      numericDet (fun i j=>φ (M i j)) (completeChoices F n) := by
  simp only [numeric_det_complete_row_term,map_list_sum φ hf,hf.mul,hf.int,map_list_product φ hf]

theorem map_evalInt (φ : E→F) (hf : Embedding φ) (C : C) (x : E) :
    φ (evalInt C x)=evalInt C (φ x) := by
  simp only [evalInt,evalAt,hf.add,hf.mul,hf.int]

theorem map_alpha_one (φ : E→F) (hf : Embedding φ) (q : Int) (U : C) (x : E) :
    φ (alphaOne q U x)=alphaOne q U (φ x) := by
  exact map_evalInt φ hf _ x

theorem map_alpha_two (φ : E→F) (hf : Embedding φ) (q s : Int) (x : E) :
    φ (alphaTwo q s x)=alphaTwo q s (φ x) := by
  simp only [alphaTwo,hf.mul,map_power φ hf,hf.sub,hf.int,map_inverse φ hf,map_neg φ hf]

theorem map_laurent_entry {K L R S : Nat} (φ : E→F) (hf : Embedding φ) (hL : 0<L)
    (a b : E) (m : Nat) (i : Fin (K*L)) (j : Fin R×Fin S) :
    φ (laurentEntry hL pascalChoose a b m i j)=laurentEntry hL pascalChoose (φ a) (φ b) m i j := by
  simp only [laurentEntry,hf.mul,hf.nat,map_power φ hf]

theorem map_minor_at {K L R S : Nat} (φ : E→F) (hf : Embedding φ) (hL : 0<L)
    (q s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (x : E) :
    φ (minorAt hL q s U m cols x)=minorAt hL q s U m cols (φ x) := by
  simp only [minorAt,map_numeric_det φ hf,map_laurent_entry φ hf,map_alpha_one φ hf,map_alpha_two φ hf]

theorem map_minor_at_nonzero {K L R S : Nat} (φ : E→F) (hf : Embedding φ) (hL : 0<L)
    (q s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (x : E)
    (ne : minorAt hL q s U m cols x≠0) : minorAt hL q s U m cols (φ x)≠0 := by
  intro e
  rw [←map_minor_at φ hf hL q s U m cols x] at e
  exact ne (hf.inj (e.trans hf.zero.symm))

#print axioms map_power
#print axioms map_inverse
#print axioms map_neg
#print axioms map_list_sum
#print axioms map_list_product
#print axioms map_numeric_det
#print axioms map_evalInt
#print axioms map_alpha_one
#print axioms map_alpha_two
#print axioms map_laurent_entry
#print axioms map_minor_at
#print axioms map_minor_at_nonzero

end CubicScalarEmbedding
