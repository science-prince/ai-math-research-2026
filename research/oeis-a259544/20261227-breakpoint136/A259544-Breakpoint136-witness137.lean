import NormalizeCoverV2
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace A259544QuickWitnessV1
open PackedOuterEightV1 (Good paint block keys keys_subparts parts subparts mem_subparts)

private theorem mark (i j : Nat) : (1 <<< i).testBit j = decide (i=j) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

theorem nonzeroPaint {r u m : Nat} {p : List (Nat×Nat)}
    (ok : paint r u p m ≠ 0) :
    (keys r u p).Nodup ∧ ∀ j ∈ keys r u p, m.testBit j = false := by
  induction p generalizing m with
  | nil => simp [keys]
  | cons a p ih =>
    obtain ⟨k,s⟩ := a
    by_cases e : r+k=0
    · simp only [paint,e,beq_self_eq_true,cond_true] at ok
      rw [keys,if_pos e]
      exact ih ok
    · let i := MeanSlots8V1.code (u+s) (r+k)
      have eb : (r+k == 0) = false := by
        cases hh : (r+k == 0) with
        | false => rfl
        | true => exact (e (beq_iff_eq.mp hh)).elim
      simp only [paint,eb,cond_false] at ok
      change (bif (m &&& (1<<<i)) == 0 then paint r u p (m ||| (1<<<i)) else 0) ≠ 0 at ok
      have inter : (m &&& (1<<<i)) = 0 := by
        by_cases z : (m &&& (1<<<i)) = 0
        · exact z
        · have b : ((m &&& (1<<<i)) == 0) = false := by simp [z]
          rw [b,cond_false] at ok
          contradiction
      rw [beq_iff_eq.mpr inter,cond_true] at ok
      have next := ih ok
      have new : m.testBit i = false := by
        have q := congrArg (fun n => Nat.testBit n i) inter
        simpa [Nat.testBit_and,mark] using q
      have ni : i ∉ keys r u p := by
        intro hi
        have q := next.2 i hi
        simp [Nat.testBit_or] at q
      rw [keys,if_neg e]
      change (i :: keys r u p).Nodup ∧ ∀ j∈i::keys r u p,m.testBit j=false
      refine ⟨List.nodup_cons.mpr ⟨ni,next.1⟩,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | tail
      · exact new
      · have q := next.2 j tail
        rw [Nat.testBit_or,Bool.or_eq_false_iff] at q
        exact q.1

theorem good_of_nonzero_block (s : List Nat) (l : s.length≤8)
    (ok : block (parts s) 0 0 ≠ 0) : Good s := by
  have k := (nonzeroPaint ok).1
  rw [keys_subparts] at k
  simp only [Nat.zero_add] at k
  let S := (subparts s).filter fun a => a.length != 0
  let f := fun a : List Nat => MeanSlots8V1.code a.sum a.length
  have kn : (S.map f).Nodup := k
  have hpair : S.Pairwise (fun a b => f a ≠ f b) := List.pairwise_map.mp kn
  have hp := List.pairwise_iff_getElem.mp hpair
  intro u v hu hv up vp crossed
  have mk (w : List Nat) (hw : w.Sublist s) (pos : 0<w.length) : w∈S :=
    List.mem_filter.mpr ⟨(mem_subparts _ _).mpr hw,bne_iff_ne.mpr (by omega)⟩
  have uv : f u=f v :=
    (MeanSlots8V1.code_eq_iff _ _ _ _ up vp (Nat.le_trans hu.length_le l)
      (Nat.le_trans hv.length_le l)).mpr crossed
  obtain ⟨i,hi,wi⟩ := List.getElem_of_mem (mk _ hu up)
  obtain ⟨j,hj,wj⟩ := List.getElem_of_mem (mk _ hv vp)
  rcases Nat.lt_trichotomy i j with hlt | ee | hgt
  · exact ((hp i j hi hj hlt) (by rw [wi,wj,uv])).elim
  · subst j
    exact wi.symm.trans wj
  · exact ((hp j i hj hi hgt) (by rw [wi,wj,uv])).elim

theorem upper215 : Good [1,5,10,16,45,67,75,215] := by
  apply good_of_nonzero_block _ (by decide)
  decide +kernel

/-- First cutoff where the constrained 215 optimum can fall. -/
theorem betterAt137 : Good [1,3,9,13,33,133,138,198] := by
  apply good_of_nonzero_block _ (by decide)
  decide +kernel

theorem widths137and197 : (138:Nat)-1=137 ∧ (198:Nat)-1=197 := by decide +kernel

end A259544QuickWitnessV1
#print axioms A259544QuickWitnessV1.nonzeroPaint
#print axioms A259544QuickWitnessV1.good_of_nonzero_block
#print axioms A259544QuickWitnessV1.upper215

#print axioms A259544QuickWitnessV1.betterAt137
#print axioms A259544QuickWitnessV1.widths137and197
