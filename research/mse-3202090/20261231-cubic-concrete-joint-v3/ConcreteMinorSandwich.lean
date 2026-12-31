import ConcreteRoots
import ConcreteTaylor
import Mathlib.Tactic

/- Integration candidate only. CubicConcreteRoots imports the Init-only
   combined CubicVerifiedRoots module, whose existing declarations must
   be augmented by the determinant/norm replay closure. Not run yet.
   The helper is parametrized by a nonzero minor; the main proposed theorem
   chooses it through the real rank proof. Geometry, polynomial majorant and
   terminal numeric contradiction remain open in this file. -/

noncomputable section
namespace CubicConcreteMinorSandwich
open Finset
open CubicOrderCore (C norm mul pow)
open CubicActualRootValues (alphaOne alphaTwo alphaError)
open CubicActualConjugates750 (CubicRoots)
open CubicExponentialCentering (ExpLaws)
open CubicSameActualMinor (minorAt)
open CubicClosedNormLink (centeredAt)
open CubicDeterminantConstants (fac)
open CubicCanonicalArchCapacity (rowDegree)
open CubicArchArgumentBridge (geometricG)
open CubicActualMajorant (partialExp gapThreshold)
open CubicCompletePermutations (completePerms)

theorem complexExpLaws : ExpLaws Complex.exp where
  zero := Complex.exp_zero
  add := fun x y => Complex.exp_add x y

private theorem fac_nat (n : ℕ) : fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fac,Nat.factorial_succ,ih,Nat.mul_comm]

private theorem range_sum_eq {A : Type} [AddCommMonoid A] (f : ℕ→A) (n : ℕ) :
    ((List.range n).map f).sum=∑ j ∈ Finset.range n,f j := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,Finset.sum_range_succ,ih]

theorem partial_real (x : ℝ) (n : ℕ) :
    partialExp x n=∑ j ∈ Finset.range (n+1),x^j/(j.factorial:ℝ) := by
  unfold partialExp
  rw [range_sum_eq]
  simp only [CubicFactorialCauchy.ecoef,fac_nat,div_eq_mul_inv]

theorem partial_complex (x : ℂ) (n : ℕ) :
    partialExp x n=∑ j ∈ Finset.range (n+1),x^j/(j.factorial:ℂ) := by
  unfold partialExp
  rw [range_sum_eq]
  simp only [CubicFactorialCauchy.ecoef,fac_nat,div_eq_mul_inv]

theorem actualTaylor :
    CubicDeterminantLimit.TaylorHypothesis (fun z : ℂ => ‖z‖) Complex.exp := by
  intro z ε he
  obtain ⟨N,hN⟩ := CubicConcreteTaylor.complex_taylor_at z ε he
  exact ⟨N,fun n hn => by simpa only [partial_complex] using hN n hn⟩

theorem actualRealMajorant : CubicCanonicalArchMajorant.ScalarMajorant Real.exp where
  nonnegative := fun x => (Real.exp_pos x).le
  monotone := fun _ _ h => Real.exp_le_exp_of_le h
  taylor_upper := fun x hx n => by
    rw [partial_real]
    exact CubicConcreteTaylor.real_minor_exp_weight x hx (n+1)

def ellAt (s : Int) (w : ℂ) : ℂ :=
  CubicConcreteLogAlgebra.smallEll Complex.log (s:ℂ) w
def corrAt (p q : Int) (m : Nat) : ℂ :=
  (Real.log ((p:ℝ)^3 * ((q:ℝ)^m)⁻¹) : ℂ)
def lambdaAt (p q : Int) (m : Nat) (w : ℂ) : ℂ :=
  CubicConcreteLogAlgebra.smallLambda Complex.log (p:ℂ) w (corrAt p q m)

private theorem corr_exp (p q : Int) (m : Nat) (hp : 0<p) (hq : 0<q) :
    Complex.exp (corrAt p q m)=(p:ℂ)^3*((q:ℂ)^m)⁻¹ := by
  have pR : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp
  have qR : (0:ℝ)<(q:ℝ) := by exact_mod_cast hq
  have h : 0 < (p:ℝ)^3 * ((q:ℝ)^m)⁻¹ :=
    mul_pos (pow_pos pR 3) (inv_pos.mpr (pow_pos qR m))
  unfold corrAt
  rw [CubicConcreteTaylor.exp_on_real,Real.exp_log h] <;> simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_intCast]

theorem correction_norm_matches_root_scale (p q : Int) (m : Nat) (t : ℝ)
    (hq : 0<q) (hpq : q<p) (cube : (q:ℝ)=t^3)
    (eq : p*p*p-p+q=q^m) :
    ‖corrAt p q m‖=Real.log ((p:ℝ)^3*((t^m)^3)⁻¹) := by
  have qr : (0:ℝ)<(q:ℝ) := by exact_mod_cast hq
  have pr : (q:ℝ)<(p:ℝ) := by exact_mod_cast hpq
  have eqr : (p:ℝ)*(p:ℝ)*(p:ℝ)-(p:ℝ)+(q:ℝ)=(q:ℝ)^m := by exact_mod_cast eq
  have growth : (q:ℝ)^m<(p:ℝ)^3 := by nlinarith
  have ratio : 1<(p:ℝ)^3*((q:ℝ)^m)⁻¹ := by
    rw [←div_eq_mul_inv]
    exact (lt_div_iff₀ (pow_pos qr _)).mpr (by simpa only [one_mul] using growth)
  have c0 := (Real.log_pos ratio).le
  unfold corrAt
  rw [Complex.norm_of_nonneg c0]
  have matchPow : (q:ℝ)^m=(t^m)^3 := by rw [cube,←pow_mul,←pow_mul,Nat.mul_comm 3 m]
  rw [matchPow]

theorem embedding_value_at_the_same_unit (p q s : Int) (m : Nat) (U : C) (w : ℂ)
    (hp : 0<p) (hq : 0<q) (hs : s=1∨s= -1)
    (he : p*p*p-p+q=q^m) (even : m%2=0)
    (hw : w*w*w-w+(q:ℂ)=0)
    (hu : CubicOrderCore.mul q ⟨p,-1,0⟩ U=CubicOrderCore.pow q ⟨-s,1,0⟩ m) :
    Complex.exp (ellAt s w)=alphaTwo q s w ∧
    Complex.exp (lambdaAt p q m w)=alphaError p q m w ∧
    Complex.exp ((m:ℂ)*ellAt s w-lambdaAt p q m w)=alphaOne q U w := by
  have pC : (p:ℂ)≠0 := by exact_mod_cast (ne_of_gt hp)
  have qC : (q:ℂ)≠0 := by exact_mod_cast (ne_of_gt hq)
  have H : (p:ℂ)*(p:ℂ)*(p:ℂ)-(p:ℂ)+(q:ℂ)=(q:ℂ)^m := by exact_mod_cast he
  obtain ⟨w0,wm,wp⟩ := CubicConcreteLogAlgebra.root_shifts_nonzero q s w qC hs hw
  have psub : (p:ℂ)-w≠0 := by
    intro e
    have sw : (p:ℂ)=w := sub_eq_zero.mp e
    rw [sw,hw] at H
    exact pow_ne_zero m qC H.symm
  have mw : (1-(s:ℂ)*w⁻¹)*w=w-(s:ℂ) := by
    rw [sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ w0,mul_one]
  have aw : (1+(s:ℂ)*w⁻¹)*w=w+(s:ℂ) := by
    rw [add_mul,one_mul,mul_assoc,inv_mul_cancel₀ w0,mul_one]
  have pw : (1-w*(p:ℂ)⁻¹)*(p:ℂ)=(p:ℂ)-w := by
    rw [sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ pC,mul_one]
  have hm : 1-(s:ℂ)*w⁻¹≠0 := by
    intro h
    rw [h,zero_mul] at mw
    exact wm mw.symm
  have ha : 1+(s:ℂ)*w⁻¹≠0 := by
    intro h
    rw [h,zero_mul] at aw
    exact wp aw.symm
  have hpp : 1-w*(p:ℂ)⁻¹≠0 := by
    intro h
    rw [h,zero_mul] at pw
    exact psub pw.symm
  have t := CubicConcreteLogAlgebra.log_unit_second_equals_alpha q s w qC hs hw
    Complex.exp Complex.log complexExpLaws (Complex.exp_log hm) (Complex.exp_log ha)
  have l := CubicConcreteLogAlgebra.log_error_equals_alpha_error p q m w (corrAt p q m) pC
    Complex.exp Complex.log complexExpLaws (Complex.exp_log hpp) (corr_exp p q m hp hq)
  exact ⟨t,l,CubicConcreteLogAlgebra.log_ratio_equals_alpha_one p q s m U w
    (ellAt s w) (lambdaAt p q m w) Complex.exp complexExpLaws hw even hu t l⟩

def measureAt {K L R S : Nat} (hL : 0<L) (p q s : Int) (m : Nat)
    (ctr : ℂ) (cols : Fin (K*L)→Fin R×Fin S) (w : ℂ) : ℝ :=
  ‖centeredAt hL Complex.exp (ellAt s w) (lambdaAt p q m w) ctr m cols‖

def upperAt (K L R S a b : Nat) (p q s : Int) (m : Nat)
    (radius V : ℝ) (w : ℂ) : ℝ :=
  (fac (K*L):ℝ)*(V*(radius^160000)^((List.finRange (K*L)).map rowDegree).sum*
    Real.exp (radius^160000*(‖ellAt s w‖*
      ((m:ℝ)*geometricG a b K L R+geometricG a b K L S)))*
    Real.exp (radius^(82400*(K*L))*(‖lambdaAt p q m w‖*geometricG a b K L R)))

private theorem scaled_three_compare (G B X Y Z U V W : ℝ)
    (g0 : 0≤G) (b0 : 0≤B) (x0 : 0≤X) (y0 : 0≤Y) (z0 : 0≤Z)
    (lower : 1≤B*(X*Y*Z)) (hx : G*X≤U) (hy : G*Y≤V) (hz : G*Z≤W) :
    G^3≤B*(U*V*W) := by
  have u0 := (mul_nonneg g0 x0).trans hx
  have v0 := (mul_nonneg g0 y0).trans hy
  have hXY := mul_le_mul hx hy (mul_nonneg g0 y0) u0
  have hXYZ := mul_le_mul hXY hz (mul_nonneg g0 z0) (mul_nonneg u0 v0)
  calc
    _ = G^3*1 := by rw [mul_one]
    _ ≤ G^3*(B*(X*Y*Z)) := mul_le_mul_of_nonneg_left lower (pow_nonneg g0 3)
    _ = B*((G*X)*(G*Y)*(G*Z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hXYZ b0

/-- The same concrete roots and one algebraic order element give all
    three exponential identities for the exact chosen-column norm bound.
    For these very same centered determinants the majorant now uses
    Complex.exp Taylor convergence and the Real.exp scalar bounds.
    The nonzero minor input is deliberately retained, not assumed away
    in any proposed full cubic theorem. -/
theorem concrete_selected_minor_sandwich {K L R S : Nat}
    (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S)
    (q : ℕ) (p s H : Int) (m : Nat)
    (q750 : (750:ℝ)^3≤(q:ℝ)) (hp : 0<p)
    (qodd : (q:Int)%2=1) (sign : s=1∨s= -1)
    (eq : p*p*p-p+(q:Int)=(q:Int)^m) (even : m%2=0)
    (divides : p-s=(q:Int)*H)
    (a b : Nat) (ha : 0<a) (hb : 0<b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))<36*(a:Int)^2*((K:Int)*(L:Int)))
    (ctr : ℂ) (radius : ℝ) (r1 : 1<radius) :
    ∃ U : C, CubicOrderCore.mul (q:Int) ⟨p,-1,0⟩ U=CubicOrderCore.pow (q:Int) ⟨-s,1,0⟩ m ∧
      CubicOrderCore.norm (q:Int) U=1 ∧
    ∃ roots : CubicRoots q Complex.ofReal (fun w : ℂ => ‖w‖),
      ∀ (cols : Fin (K*L)→Fin R×Fin S), Function.Injective cols →
      ∀ V : ℝ, 0≤V →
      (∀ v∈completePerms (K*L),
        ((List.finRange (K*L)).map (fun i=>
          ‖CubicCanonicalArchMajorant.centerW m ctr cols (v.fn i)‖^(rowDegree i)*
            (fac (rowDegree i):ℝ)⁻¹)).prod≤V) →
      minorAt hL q s U m cols roots.x≠0 →
      ∃ D : Nat, b*D<a*(K*L)*L*S ∧
        1≤(q:ℝ)^(2*D)*
          (measureAt hL p (q:Int) s m ctr cols roots.x*
           measureAt hL p (q:Int) s m ctr cols roots.y*
           measureAt hL p (q:Int) s m ctr cols roots.z) ∧
        (∀ w : ℂ, radius^(gapThreshold (K*L))*measureAt hL p (q:Int) s m ctr cols w
          ≤ upperAt K L R S a b p (q:Int) s m radius V w) ∧
        (radius^(gapThreshold (K*L)))^3≤(q:ℝ)^(2*D)*
          (upperAt K L R S a b p (q:Int) s m radius V roots.x*
           upperAt K L R S a b p (q:Int) s m radius V roots.y*
           upperAt K L R S a b p (q:Int) s m radius V roots.z) := by
  have qR : (0:ℝ)<(q:ℝ) := lt_of_lt_of_le (by norm_num) q750
  have qN : 0<q := by exact_mod_cast qR
  have qI : 0<(q:Int) := by exact_mod_cast qN
  have qC : (q:ℂ)≠0 := by exact_mod_cast (ne_of_gt qN)
  have intInj : Function.Injective (fun n : Int => (n:ℂ)) := by
    intro x y h
    exact Int.cast_injective (show (x:ℂ)=(y:ℂ) from h)
  have natInj : Function.Injective (fun n : Nat => (n:ℂ)) := by
    intro x y h
    exact Nat.cast_injective (show (x:ℂ)=(y:ℂ) from h)
  have two : (2:ℂ)≠0 := by norm_num
  obtain ⟨U,_,unitEq,_,normU,_,_⟩ := CubicOrderCore.integral_unit_packet
    p (q:Int) s H m (ne_of_gt qI) eq sign divides even
  obtain ⟨roots⟩ := CubicConcreteRoots.concrete_roots q q750
  refine ⟨U,unitEq,normU,roots,?_⟩
  intro cols inj V hv poly nz
  have value (w : ℂ) (hw : w*w*w-w+(q:ℂ)=0) :
      Complex.exp (ellAt s w)=alphaTwo (q:Int) s w ∧
      Complex.exp ((m:ℂ)*ellAt s w-lambdaAt p (q:Int) m w)=alphaOne (q:Int) U w := by
    have hw' : w*w*w-w+((q:Int):ℂ)=0 := by simpa only [Int.cast_natCast] using hw
    have x := embedding_value_at_the_same_unit p (q:Int) s m U w hp qI sign eq even hw' unitEq
    exact ⟨x.1,x.2.2⟩
  have X := value roots.x roots.rx
  have Y := value roots.y roots.ry
  have Z := value roots.z roots.rz
  obtain ⟨D,cap,lower⟩ := CubicClosedNormLink.same_centered_minor_norm_lower
    hK hL hR hS q s U m cols inj a b ha hb shape roots.x roots.y roots.z
    intInj qC qodd sign roots.rx roots.ry roots.rz roots.v1 roots.v2 roots.v3 normU nz
    (ellAt s roots.x) (ellAt s roots.y) (ellAt s roots.z)
    (lambdaAt p (q:Int) m roots.x) (lambdaAt p (q:Int) m roots.y) (lambdaAt p (q:Int) m roots.z)
    ctr Complex.exp complexExpLaws _ CubicConcreteRoots.complexMagnitude two natInj
    X.2 Y.2 Z.2 X.1 Y.1 Z.1
  have upper (w : ℂ) :
      radius^(gapThreshold (K*L))*measureAt hL p (q:Int) s m ctr cols w
        ≤ upperAt K L R S a b p (q:Int) s m radius V w := by
    have up := CubicCanonicalArchMajorant.canonical_centered_arch_bound hK hL hR hS
      cols inj a b ha hb shape (fun z : ℂ => ‖z‖) CubicConcreteRoots.complexMagnitude
      Complex.exp complexExpLaws actualTaylor Real.exp actualRealMajorant m (ellAt s w)
      (lambdaAt p (q:Int) m w) ctr two natInj radius V r1 hv poly
    exact up
  refine ⟨D,cap,lower,upper,?_⟩
  exact scaled_three_compare _ _ _ _ _ _ _ _
    (pow_nonneg (le_of_lt (lt_trans zero_lt_one r1)) _)
    (pow_nonneg qR.le _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    lower (upper roots.x) (upper roots.y) (upper roots.z)

private theorem signed_array_real_map {n : Nat} (coef : Fin n→Fin n→Int)
    (phase r w : Fin n→Nat) (u a : ℝ) (ps : List (CubicPermutationWindow.SignedPermutation n)) :
    Complex.ofRealHom (CubicCanonicalNorm.signedArrayValue coef phase r w u a ps)=
      CubicCanonicalNorm.signedArrayValue coef phase r w
        (Complex.ofRealHom u) (Complex.ofRealHom a) ps := by
  simp only [CubicCanonicalNorm.signedArrayValue,map_list_sum,map_list_prod,
    List.map_map,Function.comp_def,Function.comp_apply,map_mul,map_pow,map_intCast]

theorem real_minor_map {K L R S : Nat} (hL : 0<L) (q s : Int) (U : C)
    (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (w : ℝ) :
    Complex.ofReal (minorAt hL q s U m cols w)=minorAt hL q s U m cols (Complex.ofReal w) := by
  change Complex.ofRealHom (minorAt hL q s U m cols w)=
    minorAt hL q s U m cols (Complex.ofRealHom w)
  have A1 : Complex.ofRealHom (alphaOne q U w)=alphaOne q U (Complex.ofRealHom w) := by
    exact CubicScalarEmbedding.map_evalInt Complex.ofReal CubicConcreteRoots.realEmbedding
      (CubicOrderCore.pow q U 3) w
  have A2 : Complex.ofRealHom (alphaTwo q s w)=alphaTwo q s (Complex.ofRealHom w) := by
    simp only [alphaTwo,map_mul,map_pow,map_sub,map_inv₀,map_neg,map_intCast]
  rw [CubicSameActualMinor.equivalent_signed_minor_at hL q s U m cols w,
    CubicSameActualMinor.equivalent_signed_minor_at hL q s U m cols (Complex.ofRealHom w),
    signed_array_real_map,A1,A2]

/-- The real rank theorem now provides the one common column list.
    Remaining inputs are precisely the geometry/size prerequisites and
    a polynomial bound valid for each injective column list, not an
    assumed nonzero determinant or an analytic scalar interface. -/
theorem concrete_choose_same_minor {K L R S2 : Nat}
    (hK : 0<K) (hL : 0<L) (hR : 0<R)
    (q : Nat) (p s H : Int) (m : Nat)
    (q750 : (750:ℝ)^3≤(q:ℝ)) (hp : 0<p)
    (qodd : (q:Int)%2=1) (sign : s=1∨s= -1)
    (eq : p*p*p-p+(q:Int)=(q:Int)^m) (even : m%2=0)
    (divides : p-s=(q:Int)*H)
    (hms : S2≤m) (hcard : (K-1)*L<R*S2)
    (a b : Nat) (ha : 0<a) (hb : 0<b)
    (shape : (b:Int)^2*((R:Int)*((S2+L-1:Nat):Int))<36*(a:Int)^2*((K:Int)*(L:Int)))
    (ctr : ℂ) (radius V : ℝ) (r1 : 1<radius) (hv : 0≤V)
    (poly : ∀ (cols : Fin (K*L)→Fin R×Fin (S2+L-1)), Function.Injective cols →
      ∀ v∈completePerms (K*L),
        ((List.finRange (K*L)).map (fun i=>
          ‖CubicCanonicalArchMajorant.centerW m ctr cols (v.fn i)‖^(rowDegree i)*
            (fac (rowDegree i):ℝ)⁻¹)).prod≤V) :
    ∃ U : C, CubicOrderCore.mul (q:Int) ⟨p,-1,0⟩ U=CubicOrderCore.pow (q:Int) ⟨-s,1,0⟩ m ∧
      CubicOrderCore.norm (q:Int) U=1 ∧
      ∃ roots : CubicRoots q Complex.ofReal (fun w : ℂ => ‖w‖),
      ∃ cols : Fin (K*L)→Fin R×Fin (S2+L-1), Function.Injective cols ∧
      minorAt hL q s U m cols roots.x≠0 ∧
      ∃ D : Nat, b*D<a*(K*L)*L*(S2+L-1) ∧
        1≤(q:ℝ)^(2*D)*
          (measureAt hL p (q:Int) s m ctr cols roots.x*
           measureAt hL p (q:Int) s m ctr cols roots.y*
           measureAt hL p (q:Int) s m ctr cols roots.z) ∧
        (radius^(gapThreshold (K*L)))^3≤(q:ℝ)^(2*D)*
          (upperAt K L R (S2+L-1) a b p (q:Int) s m radius V roots.x*
           upperAt K L R (S2+L-1) a b p (q:Int) s m radius V roots.y*
           upperAt K L R (S2+L-1) a b p (q:Int) s m radius V roots.z) := by
  have S2pos : 0<S2 := by
    cases S2 with
    | zero => simp at hcard
    | succ d => exact Nat.zero_lt_succ _
  have Spos : 0<S2+L-1 := by omega
  obtain ⟨U,unitEq,normU,roots,allCols⟩ := concrete_selected_minor_sandwich
    hK hL hR Spos q p s H m q750 hp qodd sign eq even divides a b ha hb shape ctr radius r1
  have qR : (0:ℝ)<(q:ℝ) := lt_of_lt_of_le (by norm_num) q750
  have qNZ : ((q:Int):ℝ)≠0 := by simpa only [Int.cast_natCast] using qR.ne'
  have rroot : (-roots.u)*(-roots.u)*(-roots.u)-(-roots.u)+((q:Int):ℝ)=0 := by
    push_cast <;> nlinarith [roots.uCubic]
  have u1 : 1<roots.u := lt_of_le_of_lt (by linarith [roots.tmin]) roots.tl
  have sr : (s:ℝ)=1∨(s:ℝ)= -1 := by
    rcases sign with hs|hs
    · left; exact_mod_cast hs
    · right; exact_mod_cast hs
  have two : (2:ℝ)≠0 := by norm_num
  have natInj : Function.Injective (fun n : Nat => (n:ℝ)) := by
    intro i j h
    exact Nat.cast_injective (show (i:ℝ)=(j:ℝ) from h)
  have er := CubicActualRootValues.unit_at_root (q:Int) p s m U (-roots.u) rroot unitEq
  have U0 : CubicOrderCore.evalInt U (-roots.u)≠0 := by
    intro z
    rw [z,mul_zero] at er
    exact pow_ne_zero m (CubicConcreteLogAlgebra.root_shifts_nonzero
      (q:Int) s (-roots.u) qNZ sign rroot).2.1 er.symm
  have A0 : alphaOne (q:Int) U (-roots.u)≠0 := by
    unfold alphaOne
    rw [CubicOrderCore.evalInt_pow _ _ _ rroot]
    exact pow_ne_zero 3 U0
  have rat := CubicActualRootValues.real_alpha_ratio_cross (q:Int) s roots.u rroot sign qNZ
  obtain ⟨cols,inj,nonzeroReal⟩ := CubicActualRankAndCoefficients.actual_laurent_minor_complete hL
    (alphaOne (q:Int) U (-roots.u)) (alphaTwo (q:Int) s (-roots.u))
    roots.u (s:ℝ) m R S2 two natInj A0 u1 sr rat hms hcard
  have nonzero : minorAt hL q s U m cols roots.x≠0 := by
    intro z
    have em := real_minor_map hL (q:Int) s U m cols (-roots.u)
    rw [←roots.anchored,z] at em
    exact nonzeroReal (Complex.ofReal_injective (em.trans Complex.ofReal_zero.symm))
  obtain ⟨D,cap,lower,_,comp⟩ := allCols cols inj V hv (poly cols inj) nonzero
  exact ⟨U,unitEq,normU,roots,cols,inj,nonzero,D,cap,lower,comp⟩

#print axioms complexExpLaws
#print axioms partial_real
#print axioms partial_complex
#print axioms actualTaylor
#print axioms actualRealMajorant
#print axioms correction_norm_matches_root_scale
#print axioms embedding_value_at_the_same_unit
#print axioms concrete_selected_minor_sandwich
#print axioms real_minor_map
#print axioms concrete_choose_same_minor
end CubicConcreteMinorSandwich
