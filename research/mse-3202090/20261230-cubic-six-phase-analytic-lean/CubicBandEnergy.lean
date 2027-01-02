
namespace CubicBandEnergy

open Lean.Grind Std CubicFieldBandProduct CubicBandBounds CubicCanonicalArchCapacity
attribute [local instance] Lean.Grind.Semiring.natCast

theorem range_suffix_filter (J S n : Nat) (h₁ : S≤J) (h₂ : J≤S+n) :
    (List.range' S n).filter (fun h=>decide (J≤h))=List.range' J (S+n-J) := by
  induction n generalizing S with
  | zero =>
    have e : S+0-J=0 := by omega
    simp only [e,List.range'_zero,List.filter_nil]
  | succ n ih =>
    by_cases e : J=S
    · subst J
      have h : S+(n+1)-S=n+1 := by omega
      rw [h]
      apply List.filter_eq_self.mpr
      intro h hh
      obtain ⟨i,hi,e⟩ := List.mem_range'.mp hh
      exact decide_eq_true_eq.mpr (by omega)
    · rw [List.range'_succ]
      have z : ¬ J≤S := by omega
      rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using z)]
      have t := ih (S+1) (by omega) (by omega)
      rw [t]
      have q : S+1+n-J=S+(n+1)-J := by omega
      rw [q]

variable {E : Type} [Field E]

theorem sum_filter_indicator {I : Type} (xs : List I) (p : I→Bool) (f : I→E) :
    ((xs.filter p).map f).sum=(xs.map (fun i=>if p i then f i else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases e : p a=true
    · simp only [List.filter_cons,e,if_true,List.map_cons,List.sum_cons,ih]
    · rw [List.filter_cons_of_neg e,List.map_cons,List.sum_cons,if_neg e,AddCommMonoid.zero_add,ih]

theorem nat_cast_list_sum {I : Type} (xs : List I) (f : I→Nat) :
    (((xs.map f).sum:Nat):E)=(xs.map (fun i=>(f i:E))).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.natCast_zero]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,Semiring.natCast_add,ih]

def bandMass {I : Type} (xs : List I) (J k : I→Nat) (h : Nat) : Nat :=
  ((xs.filter (fun i=>decide (J i≤h))).map k).sum

theorem tail_energy_capture {I : Type} (xs : List I) (J k : I→Nat)
    (bounds : ∀ i∈xs,2≤J i ∧ J i≤20) :
    (xs.map (fun i=>(k i:E)*tailEnergy (J i))).sum=
      ((List.range' 2 18).map (fun h=>(bandMass xs J k h:E)*((h+1:Nat):E)⁻¹)).sum := by
  let hs := List.range' 2 18
  have e : (xs.map (fun i=>(k i:E)*tailEnergy (J i))).sum =
      (xs.map (fun i=>(hs.map (fun h=>if J i≤h then (k i:E)*((h+1:Nat):E)⁻¹ else 0)).sum)).sum := by
    apply congrArg (fun l : List E=>l.sum)
    apply List.map_congr_left
    intro i hi
    obtain ⟨low,high⟩ := bounds i hi
    have g : hs.filter (fun h=>decide (J i≤h))=List.range' (J i) (20-J i) :=
      range_suffix_filter (J i) 2 18 low high
    unfold tailEnergy
    rw [←g,←CubicDeterminantListLaws.sum_map_mul_left,sum_filter_indicator]
    simp only [decide_eq_true_eq]
  rw [e,CubicDeterminantListLaws.sum_exchange]
  apply congrArg (fun l : List E=>l.sum)
  apply List.map_congr_left
  intro h hh
  unfold bandMass
  rw [nat_cast_list_sum,←CubicDeterminantListLaws.sum_map_mul_right,sum_filter_indicator]
  simp only [decide_eq_true_eq]

def displacement (W X : Nat) : Nat := (2*X-W)+(W-2*X)

def gridDisplacement {N R S : Nat} (cols : Fin N→Fin R×Fin S) (m : Nat) (i : Fin N) : Nat :=
    displacement (span m R S) ((cols i).1.val*m+(cols i).2.val)

theorem gridDisplacement_le {N R S : Nat} (cols : Fin N→Fin R×Fin S) (m : Nat) (i : Fin N) :
    gridDisplacement cols m i≤span m R S := by
  let x := (cols i).1.val*m+(cols i).2.val
  let W := span m R S
  have hx : x≤W := by
    have a : (cols i).1.val≤R-1 := by have e := (cols i).1.isLt; omega
    have b : (cols i).2.val≤S-1 := by have e := (cols i).2.isLt; omega
    exact Nat.add_le_add (Nat.mul_le_mul_right m a) b
  change (2*x-W)+(W-2*x)≤W
  omega

theorem central_rows_eq_filter {N R S : Nat} (cols : Fin N→Fin R×Fin S) (m h : Nat)
    (Wpos : 0<span m R S) (hh : 2≤h) :
    centralRows cols m h=
      (List.finRange N).filter (fun i=>decide (startBand (gridDisplacement cols m i) (span m R S)≤h)) := by
  unfold centralRows
  apply congrArg (fun f=>(List.finRange N).filter f)
  funext i
  apply Bool.eq_iff_iff.mpr
  let p := ((cols i).1.val,(cols i).2.val)
  have s := actual_band_membership m (span m R S) h [p] p
  simp only [band,List.mem_filter,List.mem_cons_self,true_and] at s
  change (!(leftTail m (span m R S) h p || rightTail m (span m R S) h p))=true ↔ _
  rw [decide_eq_true_eq,band_threshold _ _ _ Wpos hh]
  exact s

theorem exact_grid_tail_energy {K L R S : Nat} (cols : Fin (K*L)→Fin R×Fin S) (m : Nat)
    (Wpos : 0<span m R S) :
    ((List.finRange (K*L)).map (fun i=>(rowDegree i:E)*
      tailEnergy (startBand (gridDisplacement cols m i) (span m R S)))).sum =
      ((List.range' 2 18).map (fun h=>(((centralRows cols m h).map rowDegree).sum:E)*
        ((h+1:Nat):E)⁻¹)).sum := by
  rw [tail_energy_capture _ _ rowDegree
    (fun i _=>band_in_range _ _ Wpos (gridDisplacement_le cols m i))]
  apply congrArg (fun l : List E=>l.sum)
  apply List.map_congr_left
  intro h hh
  have lo : 2≤h := by obtain ⟨j,hj,e⟩ := List.mem_range'.mp hh; omega
  rw [central_rows_eq_filter cols m h Wpos lo]
  rfl

#print axioms range_suffix_filter
#print axioms sum_filter_indicator
#print axioms nat_cast_list_sum
#print axioms tail_energy_capture
#print axioms gridDisplacement_le
#print axioms central_rows_eq_filter
#print axioms exact_grid_tail_energy

end CubicBandEnergy
