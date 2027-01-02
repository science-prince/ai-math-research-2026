
namespace CubicNominalParameters750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial CubicGeometry750 CubicScaledError750
  CubicExponentialCentering
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def rho : E := 129*(10:E)⁻¹

/-- Standard Archimedean ceiling input; the actual chosen K, R, and S₂
    and their inequalities are constructed below. -/
structure CeilNat : Prop where
  exists_ceil : ∀ x : E,0≤x→∃ n : Nat,(n:E)-1<x∧x≤(n:E)

structure ExponentialEndpoints (exp : E→E) : Prop where
  scale_x : exp x₀<750
  gamma : exp (889*(50:E)⁻¹)<(750:E)^3*(8:E)⁻¹
  logK : (11100:E)<exp (47*(5:E)⁻¹)
  logN : (66600:E)<exp (56*(5:E)⁻¹)
  width : (widthScale:E)<exp (3269*(1000:E)⁻¹)
  rad_low : exp (2557*(1000:E)⁻¹)<rho
  rad_high : (rho:E)<exp (1317*(515:E)⁻¹)
  log20 : (20:E)<exp 3
  logM : (13300:E)<exp 10
  logX : (x₀:E)<exp 2

theorem log_lt_exp_endpoint (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (inv : ∀ x,0<x→exp (log x)=x) (x y : E) (x0 : 0<x) (a : x<exp y) :
    log x<y := by
  have b := h.monotone _ _ x0 (Preorder.le_of_lt a)
  rw [he.log_exp] at b
  rcases PartialOrder.le_iff_lt_or_eq.mp b with lt|eq
  · exact lt
  · have t := congrArg exp eq
    rw [inv x x0] at t
    rw [←t] at a
    exact False.elim (Preorder.lt_irrefl _ a)

theorem exp_endpoint_lt_log (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (inv : ∀ x,0<x→exp (log x)=x) (x y : E) (x0 : 0<x) (a : exp y<x) :
    y<log x := by
  have b := h.monotone _ _ (he.exp_pos y) (Preorder.le_of_lt a)
  rw [he.log_exp] at b
  rcases PartialOrder.le_iff_lt_or_eq.mp b with lt|eq
  · exact lt
  · have t := congrArg exp eq
    rw [inv x x0] at t
    rw [t] at a
    exact False.elim (Preorder.lt_irrefl _ a)

theorem choose_round_data (ceil : CeilNat (E:=E)) (m : Nat) (x : E)
    (m0 : 0<m) (x0 : 0<x) :
    ∃ K R S2 : Nat,CeilingPacket m K R S2 x := by
  let M := (m:E)
  let k0 := M*x*(c₀:E)⁻¹
  let r0 := (r₀:E)*x
  let s0 := (s₀:E)*M
  have c := exact_geometric_constants (E:=E)
  have M0 : 0<M := by
    simpa only [M,Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ m0
  have kp : 0<k0 := OrderedRing.mul_pos (OrderedRing.mul_pos M0 x0) (Field.IsOrdered.inv_pos_iff.mpr c.c0_pos)
  have rp : 0<r0 := OrderedRing.mul_pos c.r0_pos x0
  have sp : 0<s0 := OrderedRing.mul_pos c.s0_pos M0
  obtain ⟨K,k1,k2⟩ := ceil.exists_ceil k0 (Preorder.le_of_lt kp)
  obtain ⟨R,r1,r2⟩ := ceil.exists_ceil r0 (Preorder.le_of_lt rp)
  obtain ⟨S2,s1,s2⟩ := ceil.exists_ceil s0 (Preorder.le_of_lt sp)
  have a := OrderedRing.mul_lt_mul_of_pos_right k1 c.c0_pos
  have b := OrderedRing.mul_le_mul_of_nonneg_right k2 (Preorder.le_of_lt c.c0_pos)
  have e : k0*c₀=(m:E)*x := by
    unfold k0 M
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt c.c0_pos),Semiring.mul_one]
  rw [e] at a b
  exact ⟨K,R,S2,⟨a,b,r1,r2,s1,s2⟩⟩

theorem radius_scale_package (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (ha : ExpLaws exp) (inv : ∀ x,0<x→exp (log x)=x) (ends : ExponentialEndpoints exp) :
    ∃ r : E,1<r ∧ r^160000=rho ∧ 2557*(160000000:E)⁻¹<log r ∧
      6*82400*log r<(aPlus:E) := by
  let r := exp (log rho*(160000:E)⁻¹)
  have one := OrderedRing.zero_lt_one (R:=E)
  have ten : (0:E)<10 := by grind only
  have a160 : (0:E)<160000 := by grind only
  have a1000 : (0:E)<1000 := by grind only
  have aD : (0:E)<160000000 := by grind only
  have a515 : (0:E)<515 := by grind only
  have a500 : (0:E)<500 := by grind only
  have rho0 : (0:E)<rho := OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr ten)
  have logR : log r=log rho*(160000:E)⁻¹ := he.log_exp _
  have c := Field.mul_inv_cancel (Preorder.ne_of_gt a160)
  have d := Field.mul_inv_cancel (Preorder.ne_of_gt a1000)
  have e := Field.mul_inv_cancel (Preorder.ne_of_gt aD)
  have i515 := Field.mul_inv_cancel (Preorder.ne_of_gt a515)
  have i500 := Field.mul_inv_cancel (Preorder.ne_of_gt a500)
  have pi := Field.IsOrdered.inv_pos_iff.mpr a160
  have power : r^160000=rho := by
    unfold r
    rw [pow_exp exp ha]
    have x : ((160000:Nat):E)*(log (rho:E)*(160000:E)⁻¹)=log rho := by
      simp only [Semiring.natCast_eq_ofNat 160000]
      grind only
    rw [x,inv _ rho0]
  have lo := exp_endpoint_lt_log log exp h he inv rho (2557*(1000:E)⁻¹) rho0 ends.rad_low
  have pr := OrderedRing.mul_lt_mul_of_pos_right lo pi
  have lr : (2557:E)*(160000000:E)⁻¹<log r := by rw [logR]; grind only
  have rr : 1<r := by
    by_cases r1 : 1<r
    · exact r1
    · have rle : r≤1 := by grind only
      have bad := h.monotone r 1 (he.exp_pos _) rle
      rw [h.one] at bad
      have pl : 0<(2557:E)*(160000000:E)⁻¹ := OrderedRing.mul_pos (by grind only)
        (Field.IsOrdered.inv_pos_iff.mpr aD)
      grind only
  have hi := log_lt_exp_endpoint log exp h he inv rho (1317*(515:E)⁻¹) rho0 ends.rad_high
  have hh := OrderedRing.mul_lt_mul_of_pos_right hi pi
  have aC : (0:E)<6*82400 := by grind only
  have kk := OrderedRing.mul_lt_mul_of_pos_left hh aC
  have ident : (6*82400:E)*(1317*(515:E)⁻¹*(160000:E)⁻¹)=aPlus := by
    unfold aPlus
    grind only
  rw [ident,←logR] at kk
  exact ⟨r,rr,power,lr,kk⟩

structure ChosenBounds (m K R S2 : Nat) (x r : E) (log : E→E) : Prop where
  xlow : x₀<x
  ceiling : CeilingPacket m K R S2 x
  geometry : Bounds m K R S2 x
  radius_one : 1<r
  radius_pow : r^160000=rho
  log_radius_low : 2557*(160000000:E)⁻¹<log r
  log_radius_high : 6*82400*log r<aPlus
  logK : log (11100:E)<47*(5:E)⁻¹
  logN : log (66600:E)<56*(5:E)⁻¹
  log_width : log (widthScale:E)<3269*(1000:E)⁻¹
  log20 : log (20:E)≤3
  logM : log (13300:E)≤10
  logX : log (x₀:E)≤2

theorem choose_all_nominal_parameters (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (ha : ExpLaws exp) (inv : ∀ x,0<x→exp (log x)=x) (ends : ExponentialEndpoints exp)
    (ceil : CeilNat (E:=E)) (m : Nat) (mh : 13300≤m) (t : E) (ht : (750:E)≤t) :
    ∃ K R S2 : Nat,∃ scale : E,ChosenBounds m K R S2 (log t) scale log := by
  let x := log t
  have one := OrderedRing.zero_lt_one (R:=E)
  have tp : 0<t := Preorder.lt_of_lt_of_le (by grind only) ht
  have tj := Preorder.lt_of_lt_of_le ends.scale_x ht
  have xp : (x₀:E)<x := exp_endpoint_lt_log log exp h he inv t x₀ tp tj
  have c := exact_geometric_constants (E:=E)
  have x0 := Preorder.lt_trans c.x0_pos xp
  obtain ⟨K,R,S2,round⟩ := choose_round_data ceil m x (by omega) x0
  have geom := derive_750_geometry m K R S2 x mh xp round
  obtain ⟨r,r1,rpow,rLo,rHi⟩ := radius_scale_package log exp h he ha inv ends
  have w0 : (0:E)<widthScale := by
    unfold widthScale
    have two : (0:E)<2 := by grind only
    have w := OrderedRing.mul_pos c.sp_pos (Field.IsOrdered.inv_pos_iff.mpr c.x0_pos)
    have v := c.r0_pos
    exact OrderedRing.mul_pos (OrderedRing.mul_pos c.c0_pos (Field.IsOrdered.inv_pos_iff.mpr two))
      (by grind only)
  have L (a b : E) (a0 : 0<a) (e : a<exp b) : log a<b :=
    log_lt_exp_endpoint log exp h he inv a b a0 e
  exact ⟨K,R,S2,r,xp,round,geom,r1,rpow,rLo,rHi,
    L _ _ (by grind only) ends.logK,L _ _ (by grind only) ends.logN,L _ _ w0 ends.width,
    Preorder.le_of_lt (L _ _ (by grind only) ends.log20),Preorder.le_of_lt (L _ _ (by grind only) ends.logM),
    Preorder.le_of_lt (L _ _ c.x0_pos ends.logX)⟩

#print axioms log_lt_exp_endpoint
#print axioms exp_endpoint_lt_log
#print axioms choose_round_data
#print axioms radius_scale_package
#print axioms choose_all_nominal_parameters

end CubicNominalParameters750
