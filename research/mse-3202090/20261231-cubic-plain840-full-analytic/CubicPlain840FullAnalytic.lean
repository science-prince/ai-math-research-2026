import CubicPlain840SameMinorGlue
import CubicPlain840RootScales
import CubicPlain840Gamma
import CubicPlain840Growth
import CubicPlain840Weights
import Mathlib.Tactic

/- Unrun end-to-end analytic draft only; finite verification is deliberately
   not an input to q_upper_even.  No official claim made for this file. -/
noncomputable section
namespace CubicPlain840FullAnalytic

open CubicPlain840Geometry
open CubicPlain840SameMinorGlue (Gscale P A)
open CubicPlain840RealLog (smallRadius smallRadius_greater_one smallRadius_second)
open CubicPlain840Terminal (cap)
open CubicConcreteMinorSandwich
open CubicDeterminantConstants (fac)
open CubicActualMajorant (gapThreshold)
open CubicCanonicalArchCapacity (rowDegree)
open CubicCompletePermutations (completePerms)

private theorem fac_pos (n : Nat) : 0<fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem Vpos {K L R S m : Nat}
    (h : 0<CubicPlain840Poly.halfWidth R S m) : 0<CubicPlain840Poly.bound (K:=K) (L:=L) R S m := by
  unfold CubicPlain840Poly.bound
  let f := fun i : Fin (K*L) =>
    (CubicPlain840Poly.halfWidth R S m)^(CubicCanonicalArchCapacity.rowDegree i)*
      ((fac (CubicCanonicalArchCapacity.rowDegree i)):ℝ)⁻¹
  change 0<((List.finRange (K*L)).map f).prod
  have hf i : 0<f i :=
    mul_pos (pow_pos h _) (inv_pos.mpr (by exact_mod_cast fac_pos (CubicCanonicalArchCapacity.rowDegree i)))
  have hp (xs : List (Fin (K*L))) : 0<(xs.map f).prod := by
    induction xs with
    | nil => simp
    | cons t ts ih => simpa only [List.map_cons,List.prod_cons] using mul_pos (hf t) ih
  exact hp _

private theorem sign_lift (p q m : Nat)
    (hp : p.Prime) (hq : q.Prime) (qp : q<p) (hm : 14≤m) (eqn : p^3=q^m+(p-q)) :
    ∃ s J : Int, (s=1∨s= -1) ∧ ((p:Int)-s=(q:Int)*J) := by
  have e : p^3-p=q^m-q := by omega
  have dq : q∣p^3-p := by
    rw [e]
    exact Nat.dvd_sub (dvd_pow_self _ (by omega : m≠0)) (Nat.dvd_refl _)
  have eq' : p^3-p=p*(p^2-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    congr 1
    ring
  rw [eq'] at dq
  have hpq : ¬ q∣p := by
    intro d
    have w := (Nat.dvd_prime hp).mp d
    have q2 := hq.two_le
    omega
  have d2 := (hq.dvd_mul.mp dq).resolve_left hpq
  have fact : (p-1)*(p+1)=p^2-1 := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.pow_two]
    omega
  rw [←fact] at d2
  rcases hq.dvd_mul.mp d2 with ⟨J,hJ⟩|⟨J,hJ⟩
  · refine ⟨1,J,Or.inl rfl,?_⟩
    have pp : 1≤p := by have := hp.two_le; omega
    have h := congrArg (fun v:Nat=>(v:Int)) hJ
    simpa only [Int.natCast_sub pp,Int.natCast_one,Int.natCast_mul] using h
  · refine ⟨-1,J,Or.inr rfl,?_⟩
    have h := congrArg (fun v:Nat=>(v:Int)) hJ
    simpa only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,sub_neg_eq_add] using h

theorem q_upper_even (p q m : Nat)
    (hp : p.Prime) (hq : q.Prime) (oq : Odd q) (qp : q<p)
    (hm : 14≤m) (even : m%2=0) (eqn : p^3=q^m+(p-q)) :
    q<592704000 := by
  by_contra! qlarge
  have q750 : (750:ℝ)^3≤(q:ℝ) := by
    have e : (592704000:ℝ)≤q := by exact_mod_cast qlarge
    have h : (750:ℝ)^3≤592704000 := by norm_num
    exact h.trans e
  have pI : (0:Int)<(p:Int) := by exact_mod_cast hp.pos
  have qpI : (q:Int)<(p:Int) := by exact_mod_cast qp
  have eqN : p^3+q=q^m+p := by omega
  have eqI := congrArg (fun v : Nat => (v:Int)) eqN
  push_cast at eqI
  have eqC : (p:Int)*(p:Int)*(p:Int)-(p:Int)+(q:Int)=(q:Int)^m := by
    calc
      _ = (p:Int)^3+(q:Int)-(p:Int) := by ring
      _ = _ := by omega
  obtain ⟨s,J,hs,hJ⟩ := sign_lift p q m hp hq qp hm eqn
  obtain ⟨roots0⟩ := CubicConcreteRoots.concrete_roots q q750
  have mlarge := CubicPlain840Gamma.actual_m_threshold roots0 p s J m qpI hs hm even hJ eqC
  have rootpar0 := CubicPlain840RootScales.actual_root_parameter roots0 qlarge
  let x : ℝ := Real.log (q:ℝ)/3
  have hx : x0<x := rootpar0.2.1
  have x0' : 0<x := (by norm_num [x0] : 0<x0).trans hx
  let K := CubicPlain840Geometry.K m x
  let R := CubicPlain840Geometry.R x
  let S2 := CubicPlain840Geometry.S2 m
  let S := S2+6-1
  have Sgeo : S=CubicPlain840Geometry.S m := by dsimp only [S,S2,CubicPlain840Geometry.S]; omega
  let G := exact_parameter_geometry m x mlarge hx
  have Klarge : 11100<K := G.largeK
  have K0 : 0<K := by omega
  have Rlarge : 1<R := G.largeR
  have R0 : 0<R := by omega
  have S2p : 0<S2 := G.posS2
  have qodd : (q:Int)%2=1 := by obtain ⟨d,u⟩ := oq; omega
  have Srel : S=S2+6-1 := rfl
  have totalS : S<m := by simpa only [Sgeo] using G.smallS
  have Sle : S2≤m := by rw [Srel] at totalS; omega
  have shape : (10000:Int)^2*((R:Int)*((S2+6-1:Nat):Int))<36*(1689:Int)^2*((K:Int)*6) := by
    rw [←Srel]
    simpa only [Sgeo] using G.exactShape
  let center := CubicPlain840Poly.ctr R S m
  let V := CubicPlain840Poly.bound (K:=K) (L:=6) R S m
  have hw0 : 0<CubicPlain840Poly.halfWidth R S m := by
    simpa only [Sgeo] using CubicPlain840Growth.width_positive m x (by omega) G
  have Vp : 0<V := Vpos hw0
  have Vbound (cols : Fin (K*6)→Fin R×Fin (S2+6-1)) (_ : Function.Injective cols) :
      ∀ v∈completePerms (K*6),
      ((List.finRange (K*6)).map (fun i=>
        ‖CubicCanonicalArchMajorant.centerW m center cols (v.fn i)‖^(rowDegree i)*
          (fac (rowDegree i):ℝ)⁻¹)).prod≤V := by
    intro v hv
    exact CubicPlain840Poly.all_column_polynomials m cols v
  obtain ⟨U,hU,normU,roots,cols,hInj,hNZ,D,hD,lower,hcompare⟩ :=
    concrete_choose_same_minor K0 (by decide : 0<6) R0 q p s J m q750 pI
      qodd hs eqC even hJ Sle G.enoughRank 1689 10000 (by decide) (by decide)
      shape center smallRadius V smallRadius_greater_one Vp.le Vbound
  have par := CubicPlain840RootScales.actual_root_parameter roots qlarge
  have tp : 0<roots.t := by linarith only [par.1]
  have xt : x=Real.log roots.t := by
    dsimp only [x]
    rw [par.2.2]
    ring
  let E : ℝ := (601/200:ℝ)/roots.t
  have E0 : 0≤E := by dsimp only [E]; positivity
  have Ecap : E≤(601/200:ℝ)/840 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) par.1
  have hB : (smallRadius ^ gapThreshold (K*6))^3 ≤
    (q:ℝ)^(2*D)*(upperAt K 6 R S 1689 10000 p q s m smallRadius V roots.x*
      upperAt K 6 R S 1689 10000 p q s m smallRadius V roots.y*
      upperAt K 6 R S 1689 10000 p q s m smallRadius V roots.z) := by
    simpa only [Srel] using hcompare
  have hcapD : 10000*D<1689*(K*6)*6*S := by simpa only [Srel] using hD
  have hrX : 5*roots.t/roots.t^m=5*Real.exp (x-(m:ℝ)*x) := by
    rw [xt,Real.exp_sub,Real.exp_nat_mul,Real.exp_log tp]
    ring
  have HN : ((K*6:Nat):ℝ)<6*((m:ℝ)*x/(3953/500:ℝ)+1) := by
    push_cast
    have e := G.ceilingK
    change (K:ℝ)<(m:ℝ)*x/(3953/500:ℝ)+1 at e
    linarith only [e]
  have HG := CubicPlain840SameMinorGlue.error_Gscale m x hx G
  have eScaling := CubicPlain840ErrorScale.uniform_error_term (m:ℝ) x ((K*6:Nat):ℝ)
    (Gscale K R) (by exact_mod_cast mlarge.le) hx.le (Nat.cast_nonneg _) HN
    (CubicPlain840SameMinorGlue.Gscale_nonneg K R) HG
  have One (w : ℂ) (hw : w=roots.x∨w=roots.y∨w=roots.z) :
      upperAt K 6 R S 1689 10000 p q s m smallRadius V w≤cap (fac (K*6):ℝ) V (P K) (A K R S m E) := by
    have bounds := CubicPlain840RootScales.exact_root_upper_logs roots p s m qpI hs hm eqC w hw
    have e : ‖lambdaAt p (q:Int) m w‖≤5*Real.exp (x-(m:ℝ)*x) := by rw [←hrX]; exact bounds.2.1.le
    have v := mul_le_mul_of_nonneg_right e (CubicPlain840SameMinorGlue.Gscale_nonneg K R)
    refine CubicPlain840SameMinorGlue.upper_at_uniform K R S m p q s w V E Vp.le bounds.1.le ?_
    rw [smallRadius_second]
    exact (mul_le_mul_of_nonneg_left v (Real.exp_pos _).le).trans
      (by simpa only [mul_assoc] using eScaling.le)
  let Ucap := cap (fac (K*6):ℝ) V (P K) (A K R S m E)
  have U0 : 0≤Ucap := by dsimp only [Ucap,cap]; positivity
  have A0 (w : ℂ) : 0≤upperAt K 6 R S 1689 10000 p q s m smallRadius V w := by
    unfold upperAt
    have h := smallRadius_greater_one
    positivity
  have prodU := mul_le_mul
    (mul_le_mul (One roots.x (Or.inl rfl)) (One roots.y (Or.inr (Or.inl rfl)))
      (A0 roots.y) U0)
    (One roots.z (Or.inr (Or.inr rfl))) (A0 roots.z) (mul_nonneg U0 U0)
  have compareU : (smallRadius^gapThreshold (K*6))^3≤(q:ℝ)^(2*D)*Ucap^3 := by
    refine hB.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [pow_succ,pow_zero,one_mul] using prodU
  have hdeg := CubicBivariate750ExactLean.exact_six_phase_exponent_gap K K0
  have widthB : CubicPlain840Poly.halfWidth R S m/(K:ℝ)<Real.exp (3269/1000) := by
    simpa only [Sgeo] using CubicPlain840Growth.width_over_K_exp m x mlarge hx G
  have weightB := CubicPlain840Weights.polynomial_normalized_bound K R S m (by omega) hw0 widthB
  have growB := CubicPlain840Growth.log_factorial_small K (by omega)
  have debtB := CubicPlain840SameMinorGlue.argument_debt m x mlarge hx G E E0 Ecap D
    (by simpa only [Sgeo] using hcapD)
  have qlog : Real.log (q:ℝ)=3*x := by dsimp only [x]; ring
  exact CubicPlain840Terminal.terminal_contradiction K (P K) (gapThreshold (K*6)) D
    q (fac (K*6)) V (A K R S m E) x K0
    (by exact_mod_cast hq.pos) (by exact_mod_cast fac_pos (K*6)) Vp hdeg qlog growB
    weightB debtB compareU

#print axioms q_upper_even

end CubicPlain840FullAnalytic
