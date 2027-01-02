
namespace CubicLogTerminalMinor
open Lean.Grind Std CubicLogFactorial CubicDiscreteLogBounds CubicLogActualScale CubicGridPolynomialGain
open CubicCanonicalArchCapacity (rowDegree)
open CubicBandBounds (span)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem fac_power_le (n N : Nat) (h : n≤N) : CubicLogFactorial.fac n≤N^n := by
  induction n with
  | zero => simp only [CubicLogFactorial.fac,Nat.pow_zero,Nat.le_refl]
  | succ n ih =>
    rw [CubicLogFactorial.fac,Nat.pow_succ,Nat.mul_comm _ N]
    exact Nat.mul_le_mul h (ih (by omega))

theorem log_factorial_trivial (log : E→E) (h : LogLaws log) (N : Nat) :
    log (CubicLogFactorial.fac N:E)≤(N:E)*log (N:E) := by
  have f0 : (0:E)<(CubicLogFactorial.fac N:E) := by
    simpa only [Semiring.natCast_zero] using
      OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ (fac_pos N)
  by_cases e : N=0
  · subst N
    simp only [CubicLogFactorial.fac,Semiring.natCast_zero,Semiring.natCast_one,h.one,Semiring.zero_mul]
    exact IsPreorder.le_refl _
  · have N0 : (0:E)<(N:E) := by
      simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 N (by omega)
    have z := OrderedRing.natCast_le_natCast_of_le (R:=E) _ _ (fac_power_le N N (Nat.le_refl _))
    simp only [Semiring.natCast_pow] at z
    have t := h.monotone _ _ f0 z
    rwa [log_pow log h _ N0] at t

theorem positive_of_norm_product (qpow u v w : E) (u0 : 0≤u) (v0 : 0≤v) (w0 : 0≤w)
    (h : 1≤qpow*(u*v*w)) : 0<u∧0<v∧0<w := by
  have notzero : qpow*(u*v*w)≠0 := Preorder.ne_of_gt (Preorder.lt_of_lt_of_le OrderedRing.zero_lt_one h)
  have un : u≠0 := by intro z; apply notzero; simp only [z,Semiring.zero_mul,Semiring.mul_zero]
  have vn : v≠0 := by intro z; apply notzero; simp only [z,Semiring.zero_mul,Semiring.mul_zero]
  have wn : w≠0 := by intro z; apply notzero; simp only [z,Semiring.mul_zero]
  grind only

theorem log_norm_lower (log : E→E) (h : LogLaws log) (q u v w : E) (D : Nat)
    (q0 : 0<q) (u0 : 0<u) (v0 : 0<v) (w0 : 0<w) (lo : 1≤q^(2*D)*(u*v*w)) :
    0≤(2*(D:E))*log q+log u+log v+log w := by
  have a := h.monotone _ _ OrderedRing.zero_lt_one lo
  simp only [h.one,h.multiply _ _ (pow_pos_explicit q q0 _) (OrderedRing.mul_pos (OrderedRing.mul_pos u0 v0) w0),
    h.multiply _ _ (OrderedRing.mul_pos u0 v0) w0,h.multiply u v u0 v0,log_pow log h q q0,
    Semiring.natCast_mul,Semiring.natCast_eq_ofNat 2] at a
  grind only

omit [LawfulOrderLT E] in
theorem log_minor_upper (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (r F B M v : E) (d : Nat) (r0 : 0<r) (F0 : 0<F) (B0 : 0<B) (v0 : 0<v)
    (hi : r^d*v≤F*B*exp M) :
    (d:E)*log r+log v≤log F+log B+M := by
  have rpow := pow_pos_explicit r r0 d
  have a := h.monotone _ _ (OrderedRing.mul_pos rpow v0) hi
  rwa [h.multiply _ _ rpow v0,log_pow log h _ r0,
    h.multiply _ _ (OrderedRing.mul_pos F0 B0) (he.exp_pos _),
    h.multiply F B F0 B0,he.log_exp] at a

/-- The exact rational gap between the scaled two-variable determinant
    exponent and the sum of the three final normalized costs. -/
theorem radius_margin (K : Nat) (hn : 0<K) (l : E) (lr : 2557*(160000000:E)⁻¹<l) :
    (((K*6:Nat):E)*(K:E))*109571*(10000:E)⁻¹ <
      2*((2061276*K^2:Nat):E)*l := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have pN : (0:E)<(K:E) := by
    simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ hn
  have p2 := OrderedRing.mul_pos pN pN
  have d : (0:E)<10000 := by grind only
  have e : (0:E)<160000000 := by grind only
  have i1 := Field.mul_inv_cancel (Preorder.ne_of_gt d)
  have i2 := Field.mul_inv_cancel (Preorder.ne_of_gt e)
  have ar : (6:E)*109571*(10000:E)⁻¹ < (2:E)*2061276*2557*(160000000:E)⁻¹ := by grind only
  have a := OrderedRing.mul_lt_mul_of_pos_right ar p2
  have zero : (0:E)<(2:E)*2061276 := by grind only
  have p3 := OrderedRing.mul_pos zero p2
  have b := OrderedRing.mul_lt_mul_of_pos_left lr p3
  simp only [Semiring.natCast_mul,Semiring.natCast_eq_ofNat 6,
    Semiring.natCast_eq_ofNat 2061276,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  grind only

theorem polynomial_margin (K : Nat) (hK : 0<K) (B : E) (log : E→E)
    (scale : log B < (((List.finRange (K*6)).map rowDegree).sum:E)*477*(100:E)⁻¹) :
    2*log B-2*(((List.finRange (K*6)).map rowDegree).sum:E)*315*(1000:E)⁻¹ <
      (((K*6:Nat):E)*(K:E))*4455*(1000:E)⁻¹ := by
  let P : E := ((((List.finRange (K*6)).map rowDegree).sum:Nat):E)
  let N : E := ((K*6:Nat):E)
  let y : E := (K:E)
  change log B<P*477*(100:E)⁻¹ at scale
  change 2*log B-2*P*315*(1000:E)⁻¹<(N*y)*4455*(1000:E)⁻¹
  have one := OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)<2 := by grind only
  have hundred : (0:E)<100 := by grind only
  have thousand : (0:E)<1000 := by grind only
  have y0 : 0<y := by
    simpa only [y,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ hK
  have nEq : N=y*6 := by simp only [N,y,Semiring.natCast_mul,Semiring.natCast_eq_ofNat 6]
  have n0 : 0<N := by rw [nEq]; exact OrderedRing.mul_pos y0 (by grind only)
  have p := six_phase_degree_cast (E:=E) K
  change 2*P=6*y*(y-1) at p
  have p2 : 2*P≤N*y := by
    have e := OrderedRing.mul_le_mul_of_nonneg_left (show y-1≤y by grind only) (Preorder.le_of_lt n0)
    rw [nEq] at e
    grind only
  have c : (0:E)≤4455*(1000:E)⁻¹ := OrderedRing.mul_nonneg (by grind only)
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr thousand))
  have r := OrderedRing.mul_le_mul_of_nonneg_right p2 c
  have a := OrderedRing.mul_lt_mul_of_pos_left scale two
  have ih := Field.mul_inv_cancel (Preorder.ne_of_gt hundred)
  have it := Field.mul_inv_cancel (Preorder.ne_of_gt thousand)
  have id : (2:E)*(P*477*(100:E)⁻¹)-2*P*315*(1000:E)⁻¹ =
    (2*P)*4455*(1000:E)⁻¹ := by grind only
  grind only

/-- With all analytic data supplied, the norm and the three analytic bounds
    compare for one and the same centered minor. Natural powers of the
    scaled radius retain the actual exact integral weight. -/
theorem actual_three_log_bounds_conflict (log exp : E→E) (h : LogLaws log)
    (he : ExpTermLaw log exp) (m R S K D : Nat) (hK : 11100≤K) (hW : 0<span m R S)
    (q radius x main u v w : E) (q0 : 0<q) (rad0 : 0<radius)
    (logq : log q=3*x) (lograd : 2557*(160000000:E)⁻¹<log radius)
    (endlog : log (11100:E)<47*(5:E)⁻¹)
    (geomScale : log (halfSpan (E:=E) m R S*(K:E)⁻¹)<3269*(1000:E)⁻¹)
    (u0 : 0≤u) (v0 : 0≤v) (w0 : 0≤w) (lower : 1≤q^(2*D)*(u*v*w))
    (count : 2*((K*6:Nat):E)*log (((K*6:Nat):E))+2 ≤
      (((K*6:Nat):E)*(K:E))*21*(10000:E)⁻¹)
    (geometry : 2*main+4*(D:E)*x ≤ (((K*6:Nat):E)*(K:E))*13*(2:E)⁻¹)
    (upper :
      let P := ((List.finRange (K*6)).map rowDegree).sum
      let B := polyScale (E:=E) m R S K 6
      let rhs := (CubicDeterminantConstants.fac (K*6):E)*B*exp (-(P:E)*315*(1000:E)⁻¹+main+1)
      radius^(2061276*K^2)*u≤rhs ∧ radius^(2061276*K^2)*v≤rhs ∧ radius^(2061276*K^2)*w≤rhs) :
    False := by
  let N : Nat := K*6
  let P : E := ((((List.finRange (K*6)).map rowDegree).sum:Nat):E)
  let B : E := polyScale m R S K 6
  let F : E := (CubicDeterminantConstants.fac N:E)
  let k : E := (K:E)
  let A : E := (N:E)*k
  let d : Nat := 2061276*K^2
  let c : E := -P*315*(1000:E)⁻¹+main+1
  change radius^d*u≤F*B*exp c ∧ radius^d*v≤F*B*exp c ∧ radius^d*w≤F*B*exp c at upper
  change 2*(N:E)*log (N:E)+2 ≤ A*21*(10000:E)⁻¹ at count
  change 2*main+4*(D:E)*x ≤ A*13*(2:E)⁻¹ at geometry
  have facNZ : (0:E)<F := by
    unfold F
    rw [factorial_same]
    simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ (fac_pos N)
  have poly := six_phase_actual_polylog log h m R S K hW
  have B0 : 0<B := poly.1
  obtain ⟨up,vp,wp⟩ := positive_of_norm_product _ _ _ _ u0 v0 w0 lower
  have l := log_norm_lower log h q u v w D q0 up vp wp lower
  rw [logq] at l
  have a := log_minor_upper log exp h he radius F B c u d rad0 facNZ B0 up upper.1
  have b := log_minor_upper log exp h he radius F B c v d rad0 facNZ B0 vp upper.2.1
  have f := log_minor_upper log exp h he radius F B c w d rad0 facNZ B0 wp upper.2.2
  have together : 2*(d:E)*log radius≤2*log F+2*log B-2*P*315*(1000:E)⁻¹+2*main+2+4*(D:E)*x := by
    dsimp only [c] at a b f
    clear q0 rad0 up vp wp facNZ B0 lower upper poly u0 v0 w0
    grind only
  have Flog : log F≤(N:E)*log (N:E) := by
    unfold F
    rw [factorial_same]
    exact log_factorial_trivial log h N
  have pMargin := polynomial_margin K (by omega) B log
    (six_phase_actual_polylog_upper log exp h he m R S K hW hK endlog geomScale)
  change 2*log B-2*P*315*(1000:E)⁻¹ < A*4455*(1000:E)⁻¹ at pMargin
  have rMargin := radius_margin K (by omega) (log radius) lograd
  change A*109571*(10000:E)⁻¹<2*(d:E)*log radius at rMargin
  have one := OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)<2 := by grind only
  have thousand : (0:E)<1000 := by grind only
  have tt : (0:E)<10000 := by grind only
  have e2 := Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have e3 := Field.mul_inv_cancel (Preorder.ne_of_gt thousand)
  have e4 := Field.mul_inv_cancel (Preorder.ne_of_gt tt)
  have summ : (21:E)*(10000:E)⁻¹+4455*(1000:E)⁻¹+13*(2:E)⁻¹=109571*(10000:E)⁻¹ := by grind only
  have ub : 2*(d:E)*log radius < A*109571*(10000:E)⁻¹ := by
    clear h he q q0 rad0 logq lograd endlog geomScale u v w u0 v0 w0 lower upper facNZ poly B0 up vp wp l a b f rMargin
    grind only
  exact Preorder.lt_irrefl _ (Preorder.lt_trans rMargin ub)

#print axioms fac_power_le
#print axioms log_factorial_trivial
#print axioms positive_of_norm_product
#print axioms log_norm_lower
#print axioms log_minor_upper
#print axioms radius_margin
#print axioms polynomial_margin
#print axioms actual_three_log_bounds_conflict

end CubicLogTerminalMinor
