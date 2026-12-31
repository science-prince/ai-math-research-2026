import CubicPlain840Poly
import CubicPlain840RealLog
import Mathlib.Tactic

/- Unrun: exact list/rectangle logarithm of the polynomial upper envelope.
   This normalizes the already checked uniform product, not the minor. -/
noncomputable section
namespace CubicPlain840Weights
open CubicDeterminantConstants (fac)
open CubicCanonicalArchCapacity (rowDegree rowPhase canonical_rows canonical_total_degree)

private theorem fac_eq_factorial (n : Nat) : fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fac,Nat.factorial_succ,ih,Nat.mul_comm]

theorem degree_pushforward {K L : ℕ} (hL : 0<L) (f : Nat→ℝ) :
    ((List.finRange (K*L)).map (fun i=>f (rowDegree i))).sum=
      (L:ℝ)*(CubicLogFactorial.nsum f K) := by
  have h := ((canonical_rows (K:=K) hL).map (fun p : Nat×Nat=>f p.1)).sum_eq
  change ((List.finRange (K*L)).map (fun i=>f (rowDegree i))).sum=
      (L:ℝ)*(CubicLogFactorial.nsum f K)
  have step (ks : List Nat) :
      ((ks.flatMap (fun k=>(List.range L).map (fun j=>(k,j)))).map
        (fun p : Nat×Nat=>f p.1)).sum=(L:ℝ)*(ks.map f).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
      simp only [List.map_map,Function.comp_def,List.map_const',List.length_range,List.sum_replicate,
        nsmul_eq_mul,List.map_cons,List.sum_cons]
      ring
  have q := h.trans (step (List.range K))
  simpa only [CubicLaurentWindow.rowPairs,List.map_map,Function.comp_def,CubicLogFactorial.nsum] using q

private def weight (x : ℝ) (j : ℕ) : ℝ := x^j*(fac j:ℝ)⁻¹

private theorem weight_pos (x : ℝ) (xp : 0<x) (j : Nat) : 0<weight x j := by
  unfold weight
  rw [fac_eq_factorial]
  exact mul_pos (pow_pos xp _) (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos j))

private theorem weight_prod_pos (x : ℝ) (xp : 0<x) (js : List Nat) :
    0<(js.map (weight x)).prod := by
  induction js with
  | nil => simp
  | cons j js ih => simpa only [List.map_cons,List.prod_cons] using mul_pos (weight_pos x xp j) ih

private theorem log_weight (x : ℝ) (xp : 0<x) (j : Nat) :
    Real.log (weight x j)=(j:ℝ)*Real.log x-Real.log (j.factorial:ℝ) := by
  have f : (0:ℝ)<(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  unfold weight
  rw [fac_eq_factorial,Real.log_mul (pow_pos xp _).ne' (inv_pos.mpr f).ne',
    Real.log_pow,Real.log_inv]
  ring

private theorem log_weight_prod (x : ℝ) (xp : 0<x) (js : List Nat) :
    Real.log ((js.map (weight x)).prod)=
      (js.sum:ℝ)*Real.log x-(js.map (fun j=>Real.log (j.factorial:ℝ))).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.prod_cons,
      Real.log_mul (weight_pos x xp j).ne' (weight_prod_pos x xp js).ne',log_weight x xp j,ih]
    simp only [List.sum_cons,Nat.cast_add,List.map_cons]
    ring

theorem polynomial_normalized_bound (K R S m : ℕ) (Kmin : 11100≤K)
    (width_pos : 0<CubicPlain840Poly.halfWidth R S m)
    (width_exp : CubicPlain840Poly.halfWidth R S m/(K:ℝ)<Real.exp (3269/1000)) :
    Real.log (CubicPlain840Poly.bound (K:=K) (L:=6) R S m) <
      ((K:ℝ)*((6*K:Nat):ℝ)/2)*(477/100:ℝ) := by
  let x := CubicPlain840Poly.halfWidth R S m
  let js := (List.finRange (K*6)).map (rowDegree (K:=K) (L:=6))
  let F := CubicLogFactorial.nsum (fun j=>Real.log (j.factorial:ℝ)) K
  have Kp : (0:ℝ)<(K:ℝ) := by exact_mod_cast (by omega : 0<K)
  have Kone : 1≤K := by omega
  have Km1 : (0:ℝ)<((K-1:Nat):ℝ) := by exact_mod_cast (by omega : 0<K-1)
  have hlog : Real.log (x/(K:ℝ))<3269/1000 :=
    (Real.log_lt_iff_lt_exp (div_pos width_pos Kp)).mpr width_exp
  rw [Real.log_div width_pos.ne' Kp.ne'] at hlog
  have d : (((K-1):Nat):ℝ)=(K:ℝ)-1 := by rw [Nat.cast_sub Kone]; norm_num
  have denom : (0:ℝ)<(K:ℝ)*((K-1:Nat):ℝ) := mul_pos Kp Km1
  have factor := CubicPlain840RealLog.actual_factorial_correction K Kmin
  have factor' : (Real.log (K:ℝ)-(1501/1000:ℝ))*((K:ℝ)*((K-1:Nat):ℝ))<2*F := by
    apply (lt_div_iff₀ denom).mp
    simpa only [F,div_eq_mul_inv] using factor
  have hg := congrArg (fun n : Nat=>(n:ℝ)) (canonical_total_degree (K:=K) (L:=6) (by omega) (by decide))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hg
  change (2:ℝ)*(js.sum:ℝ)=((K-1:Nat):ℝ)*((K:ℝ)*6) at hg
  have he : (js.sum:ℝ)=3*((K:ℝ)*((K-1:Nat):ℝ)) := by nlinarith only [hg]
  have pfac : (js.sum:ℝ)*(Real.log (K:ℝ)-1501/1000)<(6:ℝ)*F := calc
    _ = 3*((Real.log (K:ℝ)-1501/1000)*((K:ℝ)*((K-1:Nat):ℝ))) := by rw [he]; ring
    _ < 3*(2*F) := mul_lt_mul_of_pos_left factor' (by norm_num)
    _ = _ := by ring
  have wpos : 0<(js.sum:ℝ) := by rw [he]; positivity
  have wmax : (js.sum:ℝ)≤(K:ℝ)*((6*K:Nat):ℝ)/2 := by
    rw [he,d]
    push_cast
    nlinarith only [Kp]
  have wpoly : Real.log (CubicPlain840Poly.bound (K:=K) (L:=6) R S m)=
    (js.sum:ℝ)*Real.log x-(6:ℝ)*F := by
    have e : CubicPlain840Poly.bound (K:=K) (L:=6) R S m=(js.map (weight x)).prod := by
      simp only [CubicPlain840Poly.bound,x,js,weight,List.map_map,Function.comp_def]
    rw [e,log_weight_prod x width_pos]
    have le := degree_pushforward (K:=K) (L:=6) (by decide) (fun j=>Real.log (j.factorial:ℝ))
    simpa only [js,F,List.map_map,Function.comp_def,Nat.cast_ofNat] using
      congrArg (fun y : ℝ=>(js.sum:ℝ)*Real.log x-y) le
  rw [wpoly]
  have low : (js.sum:ℝ)*Real.log x-(6:ℝ)*F <
      (js.sum:ℝ)*(Real.log x-Real.log (K:ℝ)+(1501/1000:ℝ)) := by
    nlinarith only [pfac]
  have mid := mul_lt_mul_of_pos_left
    (show Real.log x-Real.log (K:ℝ)+(1501/1000:ℝ)<477/100 by linarith only [hlog]) wpos
  exact (low.trans mid).trans_le (mul_le_mul_of_nonneg_right wmax (by norm_num))

#print axioms degree_pushforward
#print axioms polynomial_normalized_bound

end CubicPlain840Weights
