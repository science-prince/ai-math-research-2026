import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card
import Std
namespace ZeroCorner
set_option linter.unnecessarySeqFocus false
theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have ht := Rat.mul_nonneg h' h'
    grind
open Finset
def Sq (x : Rat) : Prop := ∃ a : Rat, x = a*a
def NoSquareArea : Prop :=
  ∀ u v w t : Rat, t ≠ 0 → u*u+v*v=w*w → u*v=2*(t*t) → False
theorem square_step (h : NoSquareArea) (x d : Rat) (hd : d ≠ 0)
    (h₀ : Sq x) (h₁ : Sq (x+d)) (h₂ : Sq (x+2*d)) (hs : Sq d) : False := by
  rcases h₀ with ⟨r, hr⟩
  rcases h₁ with ⟨s, hss⟩
  rcases h₂ with ⟨t, ht⟩
  rcases hs with ⟨e, he⟩
  have hn : e ≠ 0 := by intro hn; simp [hn] at he; exact hd he
  apply h (t+r) (t-r) (2*s) e hn
  · calc
      (t+r)*(t+r)+(t-r)*(t-r) = 2*(t*t+r*r) := by grind
      _ = (2*s)*(2*s) := by rw [← ht, ← hr]; grind
  · calc
      (t+r)*(t-r) = t*t-r*r := by grind
      _ = 2*(e*e) := by rw [← ht, ← hr, ← he]; grind
theorem no_double (h : NoSquareArea) (x : Rat) (hx : x ≠ 0)
    (h₁ : Sq x) (h₂ : Sq (x+x)) : False := by
  rcases h₁ with ⟨s, hs⟩
  rcases h₂ with ⟨r, hr⟩
  have hn : s ≠ 0 := by intro hn; simp [hn] at hs; exact hx hs
  apply h r r (2*s) s hn
  · rw [← hr]; grind
  · rw [← hr]; grind

def sums (A B : Finset Rat) : Finset Rat :=
  (A.product B).image (fun p => p.1+p.2)
theorem mem_sums {A B : Finset Rat} {t : Rat} :
    t ∈ sums A B ↔ ∃ a ∈ A, ∃ b ∈ B, a+b=t := by
  unfold sums
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩, hp, he⟩
    have hh : a ∈ A ∧ b ∈ B := Finset.mem_product.mp hp
    exact ⟨a,hh.1,b,hh.2,he⟩
  · rintro ⟨a,ha,b,hb,hp⟩
    exact ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, hp⟩

theorem individual (A B : Finset Rat) (hA : 0 ∈ A) (hB : 0 ∈ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, Sq (a+b)) :
    (∀ a ∈ A, Sq a) ∧ (∀ b ∈ B, Sq b) := by
  constructor
  · intro a ha; have hh := h a ha 0 hB; convert hh using 1; grind
  · intro b hb; have hh := h 0 hA b hb; convert hh using 1 <;> grind

theorem split_support (A B : Finset Rat) (hA : 0 ∈ A) (hB : 0 ∈ B) :
    sums A B = {0} ∪ ((A.erase 0 ∪ B.erase 0) ∪ sums (A.erase 0) (B.erase 0)) := by
  ext t
  simp only [Finset.mem_union, Finset.mem_singleton, mem_sums, Finset.mem_erase]
  constructor
  · rintro ⟨a,ha,b,hb,hp⟩
    by_cases ha0 : a=0 <;> by_cases hb0 : b=0
    · left; grind
    · right; left; right
      have he : t=b := by grind
      rw [he]; exact ⟨hb0,hb⟩
    · right; left; left
      have he : t=a := by grind
      rw [he]; exact ⟨ha0,ha⟩
    · exact Or.inr (Or.inr ⟨a,⟨ha0,ha⟩,b,⟨hb0,hb⟩,hp⟩)
  · rintro (rfl | (⟨_,ht⟩ | ⟨_,ht⟩) | ⟨a,⟨_,ha⟩,b,⟨_,hb⟩,hp⟩)
    · exact ⟨0,hA,0,hB,by grind⟩
    · exact ⟨t,ht,0,hB,by grind⟩
    · exact ⟨0,hA,t,ht,by grind⟩
    · exact ⟨a,ha,b,hb,hp⟩
theorem apos_bpos_disjoint (A B : Finset Rat) (hA : 0 ∈ A) (hB : 0 ∈ B)
    (F : NoSquareArea) (h : ∀ a ∈ A, ∀ b ∈ B, Sq (a+b)) :
    Disjoint (A.erase 0) (B.erase 0) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨hn, hma⟩ := Finset.mem_erase.mp ha
  have hmb := (Finset.mem_erase.mp hb).2
  exact no_double F a hn ((individual A B hA hB h).1 a hma) (h a hma a hmb)

theorem apos_core_disjoint (A B : Finset Rat) (hA : 0 ∈ A) (hB : 0 ∈ B)
    (F : NoSquareArea) (h : ∀ a ∈ A, ∀ b ∈ B, Sq (a+b)) :
    Disjoint (A.erase 0) (sums (A.erase 0) (B.erase 0)) := by
  rw [Finset.disjoint_left]
  intro t ht hc
  obtain ⟨a, ha, b, hb, he⟩ := mem_sums.mp hc
  obtain ⟨han, ham⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbn, hbm⟩ := Finset.mem_erase.mp hb
  have ht' := (Finset.mem_erase.mp ht).2
  have H := individual A B hA hB h
  apply square_step F a b hbn (H.1 a ham) (h a ham b hbm) _ (H.2 b hbm)
  have hh := h t ht' b hbm
  convert hh using 1; grind

theorem sums_comm (A B : Finset Rat) : sums A B = sums B A := by
  ext t
  simp only [mem_sums]
  constructor <;> rintro ⟨a,ha,b,hb,hp⟩ <;> exact ⟨b,hb,a,ha,by grind⟩

theorem bpos_core_disjoint (A B : Finset Rat) (hA : 0 ∈ A) (hB : 0 ∈ B)
    (F : NoSquareArea) (h : ∀ a ∈ A, ∀ b ∈ B, Sq (a+b)) :
    Disjoint (B.erase 0) (sums (A.erase 0) (B.erase 0)) := by
  rw [sums_comm]
  apply apos_core_disjoint B A hB hA F
  intro b hb a ha
  have H := h a ha b hb
  convert H using 1; grind

theorem corner_support_count (A B : Finset Rat) (hA : 0 ∈ A) (hB : 0 ∈ B)
    (F : NoSquareArea) (h : ∀ a ∈ A, ∀ b ∈ B, Sq (a+b)) :
    (sums A B).card = 1+(A.card-1)+(B.card-1)+(sums (A.erase 0) (B.erase 0)).card := by
  have hn : 0 ∉ sums (A.erase 0) (B.erase 0) := by
    intro hz
    obtain ⟨a, ha, b, hb, he⟩ := mem_sums.mp hz
    obtain ⟨han, ham⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbn, hbm⟩ := Finset.mem_erase.mp hb
    have H := individual A B hA hB h
    obtain ⟨s,hs⟩ := H.1 a ham
    obtain ⟨r,hr⟩ := H.2 b hbm
    have ha0 : 0 ≤ a := hs.symm ▸ sq_nonneg s
    have hb0 : 0 ≤ b := hr.symm ▸ sq_nonneg r
    have haeq : a=0 := by grind only
    exact han haeq
  have hu : Disjoint (A.erase 0 ∪ B.erase 0) (sums (A.erase 0) (B.erase 0)) := by
    rw [Finset.disjoint_left]
    intro t ht
    rcases Finset.mem_union.mp ht with ha | hb
    · exact Finset.disjoint_left.mp (apos_core_disjoint A B hA hB F h) ha
    · exact Finset.disjoint_left.mp (bpos_core_disjoint A B hA hB F h) hb
  have h0 : Disjoint ({0} : Finset Rat) ((A.erase 0 ∪ B.erase 0) ∪ sums (A.erase 0) (B.erase 0)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    have he : t=0 := Finset.mem_singleton.mp ht
    subst t
    simp [hn] at ht'
  rw [split_support A B hA hB, Finset.card_union_of_disjoint h0,
      Finset.card_union_of_disjoint hu,
      Finset.card_union_of_disjoint (apos_bpos_disjoint A B hA hB F h),
      Finset.card_singleton, Finset.card_erase_of_mem hA, Finset.card_erase_of_mem hB]
  omega
theorem magic_layout (c d e : Rat) :
    let a00 := c+d
    let a01 := c-d-e
    let a02 := c+e
    let a10 := c-d+e
    let a11 := c
    let a12 := c+d-e
    let a20 := c-e
    let a21 := c+d+e
    let a22 := c-d
    a00+a01+a02=3*c ∧ a10+a11+a12=3*c ∧ a20+a21+a22=3*c ∧
    a00+a10+a20=3*c ∧ a01+a11+a21=3*c ∧ a02+a12+a22=3*c ∧
    a00+a11+a22=3*c ∧ a02+a11+a20=3*c := by
  dsimp
  repeat' apply And.intro
  all_goals grind

theorem distinct_magic (c d e : Rat) (hd : 0<d) (he : d<e) (hne : e ≠ 2*d) :
    ([c+d, c-d-e, c+e, c-d+e, c, c+d-e, c-e, c+d+e, c-d] : List Rat).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true, not_or]
  repeat' apply And.intro
  all_goals grind

#print axioms magic_layout
#print axioms distinct_magic
#print axioms square_step
#print axioms no_double
#print axioms corner_support_count
end ZeroCorner
