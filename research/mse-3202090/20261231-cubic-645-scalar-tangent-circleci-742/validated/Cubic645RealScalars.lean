import Cubic645SymbolicTaylor
import ConcreteLogEndpoint
import ConcreteTaylor
import Mathlib.Tactic

/- V2: UNRUN Mathlib adapter. Both denominator identities were checked
   independently in the stock Init kernel. This module only instantiates
   those identities into the previously accepted Real.exp interfaces. -/
noncomputable section
namespace Cubic645RealScalars

open Finset Cubic645TangentNumerics Cubic645EndpointNumerics

private theorem fact_eq (i : Nat) : fact i=i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fact,Nat.factorial_succ,ih]

private theorem range_sum_eq {A : Type} [AddCommMonoid A] (f : Nat→A) (n : Nat) :
    ((List.range n).map f).sum=∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,←ih]; simp

private theorem partial_eq (x : ℝ) (n : Nat) :
    Cubic645SymbolicTaylor.partialTaylor x n=∑ j ∈ Finset.range n, x^j/(j.factorial:ℝ) := by
  unfold Cubic645SymbolicTaylor.partialTaylor
  rw [range_sum_eq]
  simp only [Cubic645SymbolicTaylor.term,fact_eq,div_eq_mul_inv]

private theorem upper_eq (x : ℝ) :
    Cubic645SymbolicTaylor.upper14 x=CubicConcreteLogEndpoint.upper14 x := by
  unfold Cubic645SymbolicTaylor.upper14 CubicConcreteLogEndpoint.upper14
  rw [partial_eq]
  unfold CubicConcreteLogEndpoint.partial14
  have h : ((14:Nat):ℝ)+1=((15:Nat):ℝ) := by norm_num
  rw [h]
  simp only [fact_eq,Nat.cast_mul,div_eq_mul_inv,mul_assoc]

theorem upper14_clear (a : Nat) :
    CubicConcreteLogEndpoint.upper14 ((a:ℝ)/(tDen:ℝ))*(expDen:ℝ)=(expNum a:ℝ) := by
  simpa only [upper_eq,div_eq_mul_inv] using
    (Cubic645SymbolicTaylor.upper14_exact_denominator (E:=ℝ) a)

theorem exp_upper_num (a : Nat) (h : a≤tDen) :
    Real.exp ((a:ℝ)/1000000000)≤((expNum a:ℝ)/(expDen:ℝ))^8 := by
  have D0 : (0:ℝ)<(expDen:ℝ) := by norm_num [expDen,tDen,fact]
  have v := CubicConcreteLogEndpoint.exp_split_upper14 ((a:ℝ)/1000000000) 8
    (by decide) (by positivity) (by
      have ha : (a:ℝ)≤8000000000 := by exact_mod_cast h
      norm_num
      linarith only [ha])
  have e : (a:ℝ)/1000000000/(8:ℝ)=(a:ℝ)/(tDen:ℝ) := by
    norm_num [tDen]; ring
  have hclear : CubicConcreteLogEndpoint.upper14 ((a:ℝ)/(tDen:ℝ))=
      (expNum a:ℝ)/(expDen:ℝ) := (eq_div_iff D0.ne').mpr (upper14_clear a)
  norm_num only [Nat.cast_ofNat] at v
  rw [e,hclear] at v
  exact v

theorem log_node_upper (r : Fin 3) (j : Fin 11) :
    Real.log ((vNum r j:ℝ)/1000)< -(aNum r j:ℝ)/1000000000 := by
  have p := node_positive r j
  have vp : (0:ℝ)<(vNum r j:ℝ) := by exact_mod_cast p.2.2.1
  have D0 : (0:ℝ)<(expDen:ℝ) := by norm_num [expDen,tDen,fact]
  have raw : (vNum r j:ℝ)*(expNum (aNum r j):ℝ)^8<1000*(expDen:ℝ)^8 := by
    exact_mod_cast node_exp_caps r j
  have lt : ((expNum (aNum r j):ℝ)/(expDen:ℝ))^8<1000/(vNum r j:ℝ) := by
    rw [div_pow]
    exact (div_lt_div_iff₀ (pow_pos D0 _) vp).mpr (by simpa only [mul_comm] using raw)
  apply CubicConcreteLogEndpoint.real_log_lt_of_exp_neg_lt _ _ (by positivity)
  rw [inv_div,←neg_div,neg_neg]
  exact (exp_upper_num _ p.2.1.le).trans_lt lt

private theorem partial25_clear (a d : Nat) (dh : 0<d) :
    (∑ j ∈ Finset.range 26, ((a:ℝ)/(d:ℝ))^j/(j.factorial:ℝ))*(expLowerDen d 25:ℝ)=
      (expLowerNum a d 25:ℝ) := by
  simpa only [partial_eq,div_eq_mul_inv] using
    (Cubic645SymbolicTaylor.lower25_exact_denominator (E:=ℝ) a d dh)

theorem exp_lower_num (a d : Nat) (dh : 0<d) :
    (expLowerNum a d 25:ℝ)/(expLowerDen d 25:ℝ)≤Real.exp ((a:ℝ)/(d:ℝ)) := by
  have dp : (0:ℝ)<(d:ℝ) := by exact_mod_cast dh
  have Dp : (0:ℝ)<(expLowerDen d 25:ℝ) := by
    simp only [expLowerDen,Nat.cast_mul,Nat.cast_pow,fact_eq]
    positivity
  simpa only [←partial25_clear a d dh,mul_div_cancel_right₀ _ Dp.ne'] using
    CubicConcreteTaylor.real_minor_exp_weight ((a:ℝ)/(d:ℝ)) (by positivity) 26

theorem log_645_lower : (6469/1000:ℝ)<Real.log 645 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  have U := exp_upper_num 6469000000 (by decide)
  rw [show (((6469000000:Nat):ℝ)/1000000000)=(6469/1000:ℝ) by norm_num] at U
  refine lt_of_le_of_lt U ?_
  have D0 : (0:ℝ)<(expDen:ℝ) := by norm_num [expDen,tDen,fact]
  rw [div_pow]
  exact (div_lt_iff₀ (pow_pos D0 _)).mpr (by exact_mod_cast exact_645_log_lower_certs.1)

theorem log_rho_lower : (2557/1000:ℝ)<Real.log (129/10) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  have U := exp_upper_num 2557000000 (by decide)
  rw [show (((2557000000:Nat):ℝ)/1000000000)=(2557/1000:ℝ) by norm_num] at U
  refine lt_of_le_of_lt U ?_
  have D0 : (0:ℝ)<(expDen:ℝ) := by norm_num [expDen,tDen,fact]
  rw [div_pow]
  have a : (10:ℝ)*(expNum 2557000000:ℝ)^8<129*(expDen:ℝ)^8 := by
    exact_mod_cast exact_645_log_lower_certs.2
  apply (div_lt_iff₀ (pow_pos D0 _)).mpr
  linarith only [a]

theorem log_lt_from_lower (a d u v : Nat) (dh : 0<d) (uh : 0<u) (vh : 0<v)
    (h : u*expLowerDen d 25<v*expLowerNum a d 25) :
    Real.log ((u:ℝ)/(v:ℝ))<(a:ℝ)/(d:ℝ) := by
  have Dp : (0:ℝ)<(expLowerDen d 25:ℝ) := by
    simp only [expLowerDen,Nat.cast_mul,Nat.cast_pow,fact_eq]
    positivity
  have vp : (0:ℝ)<(v:ℝ) := by exact_mod_cast vh
  have raw : (u:ℝ)*(expLowerDen d 25:ℝ)<(v:ℝ)*(expLowerNum a d 25:ℝ) := by
    exact_mod_cast h
  have z : (u:ℝ)/(v:ℝ)<(expLowerNum a d 25:ℝ)/(expLowerDen d 25:ℝ) :=
    (div_lt_div_iff₀ vp Dp).mpr (by simpa only [mul_comm] using raw)
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  exact z.trans_le (exp_lower_num a d dh)

theorem log_two_upper : Real.log (2:ℝ)<7/10 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 7 10 2 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.1)

theorem log_10370_upper : Real.log (10370:ℝ)<925/100 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 925 100 10370 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.2.1)

theorem log_62220_upper : Real.log (62220:ℝ)<1105/100 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 1105 100 62220 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.2.2.1)

theorem log_12045_upper : Real.log (12045:ℝ)<498113/50000 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 498113 50000 12045 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.2.2.2.1)

theorem log_x0_upper : Real.log (6469/1000:ℝ)<2 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    log_lt_from_lower 2 1 6469 1000 (by decide) (by decide) (by decide)
      exact_645_log_upper_certs.2.2.2.2.1

theorem log_twenty_upper : Real.log (20:ℝ)<3 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 3 1 20 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.2.2.2.2.2.1)

theorem log_rho_upper : Real.log (129/10:ℝ)<255728/100000 := by
  simpa only [Nat.cast_ofNat] using
    log_lt_from_lower 255728 100000 129 10 (by decide) (by decide) (by decide)
      exact_645_log_upper_certs.2.2.2.2.2.2.1

#print axioms upper14_clear
#print axioms exp_upper_num
#print axioms log_node_upper
#print axioms exp_lower_num
#print axioms log_645_lower
#print axioms log_rho_lower
#print axioms log_lt_from_lower
#print axioms log_two_upper
#print axioms log_10370_upper
#print axioms log_62220_upper
#print axioms log_12045_upper
#print axioms log_x0_upper
#print axioms log_twenty_upper
#print axioms log_rho_upper

end Cubic645RealScalars
