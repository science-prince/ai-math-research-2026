
namespace CubicLogActualScale
open Lean.Grind Std CubicLogFactorial CubicDiscreteLogBounds CubicGridPolynomialGain
open CubicCanonicalArchCapacity (rowDegree)
open CubicBandBounds (span)
attribute [local instance] Lean.Grind.Semiring.natCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem sum_finRange (f : Nat→E) (n : Nat) :
    ((List.finRange n).map (fun i=>f i.val)).sum=nsum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,nsum_succ]
    simp only [List.map_append,sum_append,List.map_map,Function.comp_def,Fin.val_castSucc,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.val_last,Semiring.add_zero]
    rw [ih]

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem group_six (f : Nat→E) (K : Nat) :
    nsum (fun j=>f (j/6)) (K*6)=6*nsum f K := by
  induction K with
  | zero => simp only [Nat.zero_mul,nsum_zero,Semiring.mul_zero]
  | succ K ih =>
    have s : (K+1)*6=K*6+1+1+1+1+1+1 := by omega
    have j0 : K*6/6=K := by omega
    have j1 : (K*6+1)/6=K := by omega
    have j2 : (K*6+1+1)/6=K := by omega
    have j3 : (K*6+1+1+1)/6=K := by omega
    have j4 : (K*6+1+1+1+1)/6=K := by omega
    have j5 : (K*6+1+1+1+1+1)/6=K := by omega
    rw [s,nsum_succ,nsum_succ,nsum_succ,nsum_succ,nsum_succ,nsum_succ,nsum_succ,ih,
      j0,j1,j2,j3,j4,j5]
    grind only

omit [LawfulOrderLT E] in
theorem positive_prod {I : Type} (xs : List I) (f : I→E) (c : ∀ i∈xs,0<f i) :
    0<(xs.map f).prod := by
  induction xs with
  | nil => exact OrderedRing.zero_lt_one
  | cons j js ih =>
    simp only [List.map_cons,List.prod_cons]
    exact OrderedRing.mul_pos (c _ (by simp)) (ih (fun i ht=>c i (by simp [ht])))

omit [LawfulOrderLT E] in
theorem log_prod {I : Type} (log : E→E) (h : LogLaws log) (xs : List I) (f : I→E)
    (c : ∀ i∈xs,0<f i) :
    log ((xs.map f).prod)=(xs.map (fun i=>log (f i))).sum := by
  induction xs with
  | nil => simpa only [List.map_nil,List.prod_nil,List.sum_nil] using h.one
  | cons j js ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    have cj := c j (by simp)
    have cs : ∀ i∈js,0<f i := fun i hi=>c i (by simp [hi])
    rw [h.multiply _ _ cj (positive_prod js f cs),ih cs]

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem neg_sum {I : Type} (xs : List I) (f : I→E) :
    (xs.map (fun i=> -(f i))).sum= -((xs.map f).sum) := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind only
  | cons j js ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem factorial_same (k : Nat) : CubicDeterminantConstants.fac k=CubicLogFactorial.fac k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [CubicDeterminantConstants.fac,CubicLogFactorial.fac,ih]

theorem six_phase_actual_polylog (log : E→E) (h : LogLaws log)
    (m R S K : Nat) (hW : 0<span m R S) :
    let P := ((List.finRange (K*6)).map rowDegree).sum
    0<polyScale (E:=E) m R S K 6 ∧
    log (polyScale m R S K 6)=(P:E)*log (halfSpan m R S)-
      6*nsum (fun j=>log (CubicLogFactorial.fac j:E)) K := by
  dsimp only []
  unfold polyScale
  have W0 : (0:E)<(span m R S:E) := by
    simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ hW
  have two : (0:E)<2 := by have o := OrderedRing.zero_lt_one (R:=E); grind only
  have hspan : 0<halfSpan (E:=E) m R S := OrderedRing.mul_pos W0 (Field.IsOrdered.inv_pos_iff.mpr two)
  have fp : ∀ i : Fin (K*6),0<(CubicDeterminantConstants.fac (rowDegree i):E) := by
    intro i
    rw [factorial_same]
    simpa only [Semiring.natCast_zero] using
      OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ (fac_pos (rowDegree i))
  have fp' : ∀ i ∈ List.finRange (K*6),0<(CubicDeterminantConstants.fac (rowDegree i):E)⁻¹ :=
    fun i _=>Field.IsOrdered.inv_pos_iff.mpr (fp i)
  have x1 := pow_pos_explicit (halfSpan (E:=E) m R S) hspan (((List.finRange (K*6)).map rowDegree).sum)
  have x2 := positive_prod _ _ fp'
  refine ⟨OrderedRing.mul_pos x1 x2,?_⟩
  rw [h.multiply _ _ x1 x2,log_pow log h _ hspan,log_prod log h _ _ fp']
  have e : ((List.finRange (K*6)).map (fun i => log ((CubicDeterminantConstants.fac (rowDegree i):E)⁻¹))) =
      ((List.finRange (K*6)).map (fun i=>(-(log (CubicLogFactorial.fac (rowDegree i):E))))) := by
    apply List.map_congr_left
    intro i _
    rw [log_inverse log h _ (fp i),factorial_same]
  rw [e,neg_sum]
  have j := sum_finRange (fun j=>log (CubicLogFactorial.fac (j/6):E)) (K*6)
  change ((List.finRange (K*6)).map (fun i=>log (CubicLogFactorial.fac (rowDegree i):E))).sum =
    nsum (fun j=>log (CubicLogFactorial.fac (j/6):E)) (K*6) at j
  rw [j,group_six (fun j=>log (CubicLogFactorial.fac j:E)) K]
  grind only

theorem six_phase_degree_cast (K : Nat) :
    let P := ((List.finRange (K*6)).map rowDegree).sum
    (2:E)*(P:E)=6*(K:E)*((K:E)-1) := by
  dsimp only []
  have cf {I : Type} (xs : List I) (f : I→Nat) : (((xs.map f).sum:Nat):E)=(xs.map (fun i=>(f i:E))).sum := by
    induction xs with
    | nil => simp only [List.map_nil,List.sum_nil,Semiring.natCast_zero]
    | cons u us ih => simp only [List.map_cons,List.sum_cons,Semiring.natCast_add,ih]
  rw [cf]
  have j := sum_finRange (fun j=>((j/6:Nat):E)) (K*6)
  change ((List.finRange (K*6)).map (fun i=>(rowDegree i:E))).sum =
    nsum (fun j=>((j/6:Nat):E)) (K*6) at j
  rw [j,group_six]
  have g := twice_degree_sum (E:=E) K
  grind only

theorem six_phase_actual_polylog_upper (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (m R S K : Nat) (hW : 0<span m R S) (hK : 11100≤K)
    (endlog : log (11100:E)<47*(5:E)⁻¹)
    (scale : log (halfSpan (E:=E) m R S*(K:E)⁻¹)<3269*(1000:E)⁻¹) :
    let P := ((List.finRange (K*6)).map rowDegree).sum
    log (polyScale (E:=E) m R S K 6) < (P:E)*477*(100:E)⁻¹ := by
  dsimp only []
  obtain ⟨n,hn⟩ : ∃ n,K=n+1 := ⟨K-1,by omega⟩
  subst K
  let x : E := ((n+1:Nat):E)
  let y : E := (n:E)
  let w : E := halfSpan m R S
  let sum : E := nsum (fun j=>log (CubicLogFactorial.fac j:E)) (n+1)
  let P : E := ((((List.finRange ((n+1)*6)).map rowDegree).sum:Nat):E)
  have eq := (six_phase_actual_polylog log h m R S (n+1) hW).2
  change log (polyScale (E:=E) m R S (n+1) 6)=P*log w-6*sum at eq
  change _ < P*477*(100:E)⁻¹
  rw [eq]
  have xx : x=y+1 := by simp only [x,y,Semiring.natCast_succ]
  have A := factorial_correction_750 log exp h he n hK endlog
  change log x-1501*(1000:E)⁻¹ < (2*sum)*(x*y)⁻¹ at A
  have one := OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)<2 := by grind only
  have oneHundred : (0:E)<100 := by grind only
  have thousand : (0:E)<1000 := by grind only
  have six : (0:E)<6 := by grind only
  have y0 : 0<y := Preorder.lt_of_lt_of_le one (cast_one_le n (by omega))
  have x0 : 0<x := by grind only
  have wx : 0<w := by
    have W0 : (0:E)<(span m R S:E) := by
      simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ hW
    exact OrderedRing.mul_pos W0 (Field.IsOrdered.inv_pos_iff.mpr two)
  have hprod := OrderedRing.mul_pos x0 y0
  change log (w*x⁻¹)<3269*(1000:E)⁻¹ at scale
  rw [log_quotient log h _ _ wx x0] at scale
  have p6 := six_phase_degree_cast (E:=E) (n+1)
  change 2*P=6*x*(x-1) at p6
  have ps : (0:E)<2*P := by
    have hx := OrderedRing.mul_pos six hprod
    have i : (6:E)*(x*y)=6*x*(x-1) := by grind only
    rw [i,←p6] at hx
    exact hx
  have p0 : 0<P := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left two).mp
    simpa only [Semiring.mul_zero] using ps
  have b := OrderedRing.mul_lt_mul_of_pos_left A p0
  have c := OrderedRing.mul_lt_mul_of_pos_left scale p0
  have clearProd := Field.mul_inv_cancel (Preorder.ne_of_gt hprod)
  have i100 := Field.mul_inv_cancel (Preorder.ne_of_gt oneHundred)
  have i1000 := Field.mul_inv_cancel (Preorder.ne_of_gt thousand)
  have ex : P*((2*sum)*(x*y)⁻¹)=6*sum := by
    calc
      _ = (2*P)*sum*(x*y)⁻¹ := by grind only
      _ = (6*(x*y))*sum*(x*y)⁻¹ := by rw [p6]; grind only
      _ = (6*sum)*((x*y)*(x*y)⁻¹) := by grind only
      _ = _ := by rw [clearProd,Semiring.mul_one]
  rw [ex] at b
  have ce : (1501:E)*(1000:E)⁻¹+3269*(1000:E)⁻¹=477*(100:E)⁻¹ := by grind only
  clear A p6 ex ps he h hprod x0 y0 wx one two six oneHundred thousand clearProd i100 i1000
  grind only

#print axioms sum_finRange
#print axioms group_six
#print axioms positive_prod
#print axioms log_prod
#print axioms neg_sum
#print axioms factorial_same
#print axioms six_phase_actual_polylog
#print axioms six_phase_degree_cast
#print axioms six_phase_actual_polylog_upper

end CubicLogActualScale
