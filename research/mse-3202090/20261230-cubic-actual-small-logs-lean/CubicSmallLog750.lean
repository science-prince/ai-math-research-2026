
namespace CubicSmallLog750
open Lean.Grind Std CubicFiniteMagnitude CubicMagnitudeLimit CubicConcreteLogAlgebra CubicLogFactorial
attribute [local instance] Lean.Grind.Semiring.natCast
variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def c1 : E := 500001*(500000:E)⁻¹
def c2 : E := 1000001*(1000000:E)⁻¹
def inv749 : E := (749:E)⁻¹
def delta : E := 601*(200:E)⁻¹

structure LogDisc (mag : F→E) (log : F→F) : Prop where
  bound : ∀ z,mag z<1→mag (log (1+z))≤mag z*(1-mag z)⁻¹

structure Endpoints : Prop where
  c1_pos : (0:E)<c1
  c2_pos : (0:E)<c2
  delta_pos : (0:E)<delta
  inv749_small : (inv749:E)<1
  inv_t : (c1:E)*(750:E)⁻¹<inv749
  ell : (3:E)*c1<delta*(1-inv749)
  cz : (c2:E)*(750:E)⁻¹<1
  lambda : (3:E)*c2<4*(1-c2*(750:E)⁻¹)

theorem exact_small_log_endpoints : Endpoints (E:=E) := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have p200 : (0:E)<200 := by grind only
  have p749 : (0:E)<749 := by grind only
  have p750 : (0:E)<750 := by grind only
  have p500000 : (0:E)<500000 := by grind only
  have p1000000 : (0:E)<1000000 := by grind only
  have i200 := Field.mul_inv_cancel (Preorder.ne_of_gt p200)
  have i749 := Field.mul_inv_cancel (Preorder.ne_of_gt p749)
  have i750 := Field.mul_inv_cancel (Preorder.ne_of_gt p750)
  have i500000 := Field.mul_inv_cancel (Preorder.ne_of_gt p500000)
  have i1000000 := Field.mul_inv_cancel (Preorder.ne_of_gt p1000000)
  constructor <;> simp only [c1,c2,delta,inv749] <;> grind only

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem magnitude_two (mag : F→E) (hm : Magnitude mag) : mag (2:F)=2 := by
  simpa only [Semiring.natCast_eq_ofNat] using hm.naturals 2

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem magnitude_three (mag : F→E) (hm : Magnitude mag) : mag (3:F)=3 := by
  simpa only [Semiring.natCast_eq_ofNat] using hm.naturals 3

theorem mag_sub_bound (mag : F→E) (hm : Magnitude mag) (x y : F) : mag (x-y)≤mag x+mag y := by
  have h := hm.sum_le x (-y)
  rw [mag_neg mag hm] at h
  simpa only [Ring.sub_eq_add_neg] using h

theorem ell_modulus_750 (mag : F→E) (hm : Magnitude mag) (log : F→F) (d : LogDisc mag log)
    (t : E) (t750 : (750:E)≤t) (s x : F) (hs : mag s=1)
    (invX : (mag x)⁻¹<(c1:E)*t⁻¹) :
    mag (smallEll log s x)<delta*t⁻¹ := by
  let w : E := (mag x)⁻¹
  let a : F := s*x⁻¹
  let f : E := w*(1-w)⁻¹
  let ep := exact_small_log_endpoints (E:=E)
  have h0 : mag a=w := by unfold a w; rw [hm.multiply,hs,hm.inverse,Semiring.one_mul]
  have w0 : 0≤w := by rw [←h0]; exact hm.nonnegative _
  have one := OrderedRing.zero_lt_one (R:=E)
  have p750 : (0:E)<750 := by grind only
  have t0 := Preorder.lt_of_lt_of_le p750 t750
  have u1 := OrderedRing.mul_le_mul_of_nonneg_left (inv_le_inv t 750 p750 t750)
    (Preorder.le_of_lt ep.c1_pos)
  have u2 := Preorder.lt_of_le_of_lt u1 ep.inv_t
  have w749 := Preorder.lt_trans invX u2
  have w1 := Preorder.lt_trans w749 ep.inv749_small
  have za : mag a<1 := by rwa [h0]
  have zb : mag (-a)<1 := by rwa [mag_neg mag hm,h0]
  have b1 := d.bound a za
  have b2 := d.bound (-a) zb
  rw [h0] at b1
  rw [mag_neg mag hm,h0] at b2
  change mag (log (1+s*x⁻¹))≤f at b1
  have b2' : mag (log (1-s*x⁻¹))≤f := by
    simpa only [a,f,Ring.sub_eq_add_neg] using b2
  have two : (0:E)<2 := by grind only
  have three : (0:E)<3 := by grind only
  have normB := mag_sub_bound mag hm (2*log (1-s*x⁻¹)) (log (1+s*x⁻¹))
  rw [hm.multiply,magnitude_two mag hm] at normB
  have p := OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left b2' (Preorder.le_of_lt two)) b1
  have sum : mag (smallEll log s x)≤3*f := by unfold smallEll; grind only
  have wInv0 : 0<1-(inv749:E) := by have h := ep.inv749_small; grind only
  have wi : (1-w)⁻¹≤(1-(inv749:E))⁻¹ := inv_le_inv _ _ wInv0 (by grind only)
  have cPos := OrderedRing.mul_pos ep.c1_pos (Field.IsOrdered.inv_pos_iff.mpr t0)
  have lp := OrderedRing.mul_le_mul_of_nonneg_left wi w0
  have rp := OrderedRing.mul_lt_mul_of_pos_right invX (Field.IsOrdered.inv_pos_iff.mpr wInv0)
  have bound : 3*f < 3*((c1:E)*t⁻¹)*(1-inv749)⁻¹ := by
    have t := OrderedRing.mul_lt_mul_of_pos_left (Preorder.lt_of_le_of_lt lp rp) three
    unfold f
    grind only
  have q : 3*((c1:E)*t⁻¹)*(1-inv749)⁻¹<delta*t⁻¹ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right wInv0).mp
    have i := Field.inv_mul_cancel (Preorder.ne_of_gt wInv0)
    have e := OrderedRing.mul_lt_mul_of_pos_right ep.ell (Field.IsOrdered.inv_pos_iff.mpr t0)
    have l : (3*((c1:E)*t⁻¹)*(1-inv749)⁻¹)*(1-inv749)=(3*c1)*t⁻¹ := by
      calc
        _ = ((3*c1)*t⁻¹)*((1-inv749)⁻¹*(1-inv749)) := by grind only
        _ = _ := by rw [i,Semiring.mul_one]
    have r : (delta:E)*t⁻¹*(1-inv749)=delta*(1-inv749)*t⁻¹ := by grind only
    rwa [l,r]
  exact Preorder.lt_trans (Preorder.lt_of_le_of_lt sum bound) q

theorem lambda_modulus_750 (mag : F→E) (hm : Magnitude mag) (log : F→F) (d : LogDisc mag log)
    (t P : E) (t0 : 0<t) (P0 : 0<P) (pBig : (750:E)*t≤P)
    (p x c : F) (hp : P<mag p) (hx : mag x<(c2:E)*t)
    (hc : mag c<t*P⁻¹) :
    mag (smallLambda log p x c)<5*t*P⁻¹ := by
  let ep := exact_small_log_endpoints (E:=E)
  let a : F := x*p⁻¹
  let w : E := mag a
  let threshold : E := c2*(750:E)⁻¹
  let f : E := w*(1-w)⁻¹
  have one := OrderedRing.zero_lt_one (R:=E)
  have p750 : (0:E)<750 := by grind only
  have p2 := Preorder.lt_trans P0 hp
  have w0 : 0≤w := hm.nonnegative _
  have magA : w=mag x*(mag p)⁻¹ := by unfold w a; rw [hm.multiply,hm.inverse]
  have pI := inv_le_inv (mag p) P P0 (Preorder.le_of_lt hp)
  have b1 := OrderedRing.mul_le_mul_of_nonneg_left pI (hm.nonnegative x)
  have b2 := OrderedRing.mul_lt_mul_of_pos_right hx (Field.IsOrdered.inv_pos_iff.mpr P0)
  have wBound : w<(c2:E)*t*P⁻¹ := by rw [magA]; exact Preorder.lt_of_le_of_lt b1 b2
  have wi : t*P⁻¹≤(750:E)⁻¹ := by
    have pt : t≤P*(750:E)⁻¹ :=
      (Field.IsOrdered.le_mul_inv_iff_mul_le t P p750).mpr
        (by simpa only [CommSemiring.mul_comm t 750] using pBig)
    have inv := Field.mul_inv_cancel (Preorder.ne_of_gt P0)
    have b := OrderedRing.mul_le_mul_of_nonneg_right pt
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr P0))
    have simplify : P*(750:E)⁻¹*P⁻¹=(750:E)⁻¹ := by
      calc
        _ = (750:E)⁻¹*(P*P⁻¹) := by grind only
        _ = _ := by rw [inv,Semiring.mul_one]
    rwa [simplify] at b
  have wThr : w<threshold := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left wi (Preorder.le_of_lt ep.c2_pos)
    have e : (c2:E)*t*P⁻¹=c2*(t*P⁻¹) := by grind only
    rw [←e] at h
    exact Preorder.lt_of_lt_of_le wBound h
  have th1 : threshold<1 := ep.cz
  have w1 := Preorder.lt_trans wThr th1
  have a1 : mag (-a)<1 := by rw [mag_neg mag hm]; exact w1
  have l := d.bound (-a) a1
  rw [mag_neg mag hm] at l
  have lc : mag (log (1-x*p⁻¹))≤f := by
    simpa only [a,w,f,Ring.sub_eq_add_neg] using l
  have lth : 0<1-threshold := by grind only
  have wI : (1-w)⁻¹≤(1-threshold)⁻¹ := inv_le_inv _ _ lth (by grind only)
  have v1 := OrderedRing.mul_le_mul_of_nonneg_left wI w0
  have v2 := OrderedRing.mul_lt_mul_of_pos_right wBound (Field.IsOrdered.inv_pos_iff.mpr lth)
  have three : (0:E)<3 := by grind only
  have prodB := OrderedRing.mul_lt_mul_of_pos_left (Preorder.lt_of_le_of_lt v1 v2) three
  have high : 3*((c2:E)*t*P⁻¹*(1-threshold)⁻¹)<4*t*P⁻¹ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right lth).mp
    have cl := Field.inv_mul_cancel (Preorder.ne_of_gt lth)
    have g := OrderedRing.mul_lt_mul_of_pos_right ep.lambda (OrderedRing.mul_pos t0
      (Field.IsOrdered.inv_pos_iff.mpr P0))
    change 3*c2*(t*P⁻¹)<4*(1-threshold)*(t*P⁻¹) at g
    have z : 3*((c2:E)*t*P⁻¹*(1-threshold)⁻¹)*(1-threshold)=3*c2*(t*P⁻¹) := by
      calc
        _ = (3*c2*(t*P⁻¹))*((1-threshold)⁻¹*(1-threshold)) := by grind only
        _ = _ := by rw [cl,Semiring.mul_one]
    have zz : (4:E)*t*P⁻¹*(1-threshold)=4*(1-threshold)*(t*P⁻¹) := by grind only
    rwa [z,zz]
  have small := Preorder.lt_trans prodB high
  have wBound := OrderedAdd.add_lt_add small hc
  have norm := hm.sum_le (3*log (1-x*p⁻¹)) c
  rw [hm.multiply,magnitude_three mag hm] at norm
  have lpos := OrderedRing.mul_le_mul_of_nonneg_left lc (Preorder.le_of_lt three)
  have le := OrderedAdd.add_le_add lpos (IsPreorder.le_refl (mag c))
  dsimp only [smallLambda]
  have out := Preorder.lt_of_le_of_lt (IsPreorder.le_trans _ _ _ norm le) wBound
  change _ <4*t*P⁻¹+t*P⁻¹ at out
  grind only

#print axioms exact_small_log_endpoints
#print axioms magnitude_two
#print axioms magnitude_three
#print axioms mag_sub_bound
#print axioms ell_modulus_750
#print axioms lambda_modulus_750

end CubicSmallLog750
