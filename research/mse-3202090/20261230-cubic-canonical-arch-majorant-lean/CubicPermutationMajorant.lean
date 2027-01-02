
namespace CubicPermutationMajorant

open Lean.Grind Std CubicCompletePermutations CubicFiniteMagnitude CubicMagnitudeLimit
open CubicDeterminantConstants (fac)
open CubicActualCauchyCoefficient (rowPrefactor)
open CubicActualMajorant (prefNorm)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem count_enumerate {I : Type} (xs : List I) : (enumerate xs).length=fac xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [enumerate,List.length_flatMap]
    have l : ((enumerate xs).map
        (fun t=>((List.range (t.length+1)).map (fun i=>t.insertIdx i a)).length)) =
        (enumerate xs).map (fun _=>xs.length+1) := by
      apply List.map_congr_left
      intro t ht
      rw [List.length_map,List.length_range,((enum_mem_perm xs t).mp ht).length_eq]
    have s (l : List (List I)) : (l.map (fun _=>xs.length+1)).sum=(xs.length+1)*l.length := by
      induction l with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ]; omega
    rw [l,s,ih,List.length_cons,fac]

theorem complete_count (n : Nat) : (completePerms n).length=fac n := by
  rw [completePerms,List.length_map,List.length_attach,enumPermLists,count_enumerate,List.length_finRange]

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E]
  [IsLinearOrder E] [OrderedRing E]

theorem magnitude_int_cast (mag : F→E) (hm : Magnitude mag) (z : Int) :
    mag (z:F)=(z.natAbs:E) := by
  rcases Int.natAbs_eq z with h|h
  · have e := congrArg (fun x : Int=>(x:F)) h
    rw [Ring.intCast_natCast] at e
    rw [e,hm.naturals]
  · have e := congrArg (fun x : Int=>(x:F)) h
    rw [Ring.intCast_neg,Ring.intCast_natCast] at e
    rw [e,mag_neg mag hm,hm.naturals]

theorem actual_perm_sign_magnitude {n : Nat} (mag : F→E) (hm : Magnitude mag)
    (p : CubicPermutationWindow.SignedPermutation n) (hp : p∈completePerms n) :
    mag (p.sign:F)=1 := by
  unfold completePerms at hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  change mag (((-1:Int)^inversions w.val:Int):F)=1
  rw [Ring.intCast_pow,Ring.intCast_neg,Ring.intCast_one,magnitude_pow mag hm,mag_neg mag hm,hm.one,
    Semiring.one_pow]

theorem pref_norm_product {n : Nat} (mag : F→E) (hm : Magnitude mag) (m : F)
    (k : Fin n→Nat) (z : Fin n→F) (p : CubicPermutationWindow.SignedPermutation n)
    (hp : p∈completePerms n) :
    prefNorm mag m k z p=
      ((List.finRange n).map (fun i=>
        (mag (m*z (p.fn i)))^(k i)*(fac (k i):E)⁻¹)).prod := by
  rw [prefNorm,actual_perm_sign_magnitude mag hm p hp,Semiring.one_mul,magnitude_prod mag hm]
  simp only [rowPrefactor,hm.multiply,magnitude_pow mag hm,hm.inverse,hm.naturals]

omit [LawfulOrderLT E] in
theorem perm_sum_uniform {n : Nat} (f : CubicPermutationWindow.SignedPermutation n→E) (V : E)
    (h : ∀ p∈completePerms n,f p≤V) :
    ((completePerms n).map f).sum≤(fac n:E)*V := by
  have t := sum_order (completePerms n) f (fun _=>V) h
  have e (xs : List (CubicPermutationWindow.SignedPermutation n)) :
      (xs.map (fun _=>V)).sum=(xs.length:E)*V := by
    induction xs with
    | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Semiring.natCast_zero,Semiring.zero_mul]
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Semiring.natCast_succ]
      grind only
  rwa [e,complete_count] at t

#print axioms count_enumerate
#print axioms complete_count
#print axioms magnitude_int_cast
#print axioms actual_perm_sign_magnitude
#print axioms pref_norm_product
#print axioms perm_sum_uniform

end CubicPermutationMajorant
