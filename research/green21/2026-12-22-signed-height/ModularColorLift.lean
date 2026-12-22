import Std

namespace ModularColorLift
def plus (a : Int) : Int := max a 0
def minus (a : Int) : Int := max (-a) 0
def P (a b c : Int) : Int := plus a + plus b + plus c
def N (a b c : Int) : Int := minus a + minus b + minus c
def S (a b c : Int) : Int := a + b + c
def L (a b c : Int) : Int := P a b c + N a b c
def B (a b c : Int) : Int := L a b c - 1
def W (a b c x y z : Int) : Int := a*x + b*y + c*z
def cell (p m x : Int) : Int := (m*x)/p
def target (a b c j : Int) : Int :=
  (j * S a b c - N a b c + B a b c) / B a b c
def shift (a b c p x : Int) : Int :=
  S a b c * x - p * target a b c (cell p (B a b c) x)

private theorem signed_bound (a r p : Int) (hr : 0 < r) (hp : r < p) :
    -(minus a * p) ≤ a*r ∧ a*r ≤ plus a*p ∧
      (a ≠ 0 → -(minus a*p) < a*r ∧ a*r < plus a*p) := by
  rcases Int.lt_trichotomy a 0 with h | h | h
  · have lm := Int.mul_lt_mul_of_neg_left hp h
    have rp := Int.mul_neg_of_neg_of_pos h hr
    have hn : minus a = -a := by unfold minus; omega
    have hpos : plus a = 0 := by unfold plus; omega
    rw [hn,hpos, Int.neg_mul, Int.neg_neg,Int.zero_mul]
    exact ⟨Int.le_of_lt lm, Int.le_of_lt rp, fun _ => ⟨lm,rp⟩⟩
  · subst a
    simp [plus,minus]
  · have lm := Int.mul_pos h hr
    have rp := Int.mul_lt_mul_of_pos_left hp h
    have hn : minus a = 0 := by unfold minus; omega
    have hpos : plus a = a := by unfold plus; omega
    rw [hn,hpos,Int.zero_mul,Int.neg_zero]
    exact ⟨Int.le_of_lt lm, Int.le_of_lt rp, fun _ => ⟨lm,rp⟩⟩

private theorem signed_bounds (a b c x y z p : Int)
    (hs : S a b c ≠ 0)
    (hx : 0 < x ∧ x < p) (hy : 0 < y ∧ y < p) (hz : 0 < z ∧ z < p) :
    -(N a b c*p) < W a b c x y z ∧ W a b c x y z < P a b c*p := by
  obtain ⟨lx,ux,sx⟩ := signed_bound a x p hx.1 hx.2
  obtain ⟨ly,uy,sy⟩ := signed_bound b y p hy.1 hy.2
  obtain ⟨lz,uz,sz⟩ := signed_bound c z p hz.1 hz.2
  simp only [S] at hs
  simp only [N,P,W, Int.add_mul]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by omega
      have hstrict := sz hc
      omega
    · have hstrict := sy hb
      omega
  · have hstrict := sx ha
    omega

private theorem residue_bounds {p m x : Int} (hp : 0 < p)
    (hm : ¬ p ∣ m*x) : 0 < (m*x)%p ∧ (m*x)%p < p := by
  have h0 := Int.emod_nonneg (m*x) (Int.ne_of_gt hp)
  have hn : (m*x)%p ≠ 0 := fun h => hm (Int.dvd_of_emod_eq_zero h)
  exact ⟨by omega, Int.emod_lt_of_pos _ hp⟩

private theorem anchor_unique {a b c p x y z q : Int}
    (hp : 0 < p) (hm : 0 < B a b c) (hs : S a b c ≠ 0)
    (hx : ¬ p ∣ B a b c*x) (hy : ¬ p ∣ B a b c*y) (hz : ¬ p ∣ B a b c*z)
    (hxy : cell p (B a b c) x = cell p (B a b c) y)
    (hxz : cell p (B a b c) x = cell p (B a b c) z)
    (he : W a b c x y z = p*q) :
    target a b c (cell p (B a b c) x) = q := by
  let m := B a b c
  let j := cell p m x
  have hx' : (m*x)%p = m*x - p*j := by simp [Int.emod_def,j,cell]
  have hy' : (m*y)%p = m*y - p*j := by
    rw [Int.emod_def]
    have hj : m*y/p = j := hxy.symm
    rw [hj]
  have hz' : (m*z)%p = m*z - p*j := by
    rw [Int.emod_def]
    have hj : m*z/p = j := hxz.symm
    rw [hj]
  obtain ⟨lo, hi⟩ := signed_bounds a b c ((m*x)%p) ((m*y)%p) ((m*z)%p) p hs
    (residue_bounds hp hx) (residue_bounds hp hy) (residue_bounds hp hz)
  have iden : W a b c ((m*x)%p) ((m*y)%p) ((m*z)%p) = (m*q - j*S a b c)*p := by
    rw [hx',hy',hz']
    have hh : W a b c (m*x - p*j) (m*y - p*j) (m*z - p*j) =
        m * W a b c x y z - p*j*S a b c := by
      unfold W S
      grind
    rw [hh, he]
    grind
  rw [iden,← Int.neg_mul] at lo
  rw [iden] at hi
  have lo' := Int.lt_of_mul_lt_mul_right lo (Int.le_of_lt hp)
  have hi' := Int.lt_of_mul_lt_mul_right hi (Int.le_of_lt hp)
  have Pdef : P a b c = m+1-N a b c := by simp [m,B,L]
  have hu : q*m ≤ j*S a b c - N a b c + m := by
    rw [Int.mul_comm q m]
    omega
  have hv : j*S a b c - N a b c + m < (q+1)*m := by
    rw [Int.add_mul,Int.one_mul, Int.mul_comm q m]
    omega
  have hm' : 0 < m := hm
  have h1 : q ≤ (j*S a b c - N a b c + m)/m := (Int.le_ediv_iff_mul_le hm').mpr hu
  have h2 : (j*S a b c - N a b c + m)/m < q+1 := Int.ediv_lt_of_lt_mul hm' hv
  change (j*S a b c - N a b c + m)/m = q
  omega

theorem exact_lift {a b c p x y z q : Int}
    (hp : 0 < p) (hm : 0 < B a b c) (hs : S a b c ≠ 0)
    (hx : ¬ p ∣ B a b c*x) (hy : ¬ p ∣ B a b c*y) (hz : ¬ p ∣ B a b c*z)
    (hxy : cell p (B a b c) x = cell p (B a b c) y)
    (hxz : cell p (B a b c) x = cell p (B a b c) z)
    (he : W a b c x y z = p*q) :
    W a b c (shift a b c p x) (shift a b c p y) (shift a b c p z) = 0 := by
  have hq := anchor_unique hp hm hs hx hy hz hxy hxz he
  unfold shift
  rw [← hxy,← hxz,hq]
  have h : W a b c (S a b c*x-p*q) (S a b c*y-p*q) (S a b c*z-p*q) =
    S a b c * W a b c x y z - p*q*S a b c := by
    unfold W S
    grind
  rw [h,he]
  grind

def UnitRep (p : Int) := {x : Int // 0 < x ∧ x < p ∧ p.gcd x = 1}

private theorem unit_cancel {x t p : Int} (hu : p.gcd x = 1) (h : p ∣ t*x) :
    p ∣ t := by
  rw [Int.mul_comm] at h
  have q := (Int.dvd_gcd_mul_iff_dvd_mul).mpr h
  simpa [hu] using q

private theorem small_not_dvd {x p : Int} (hx : 0 < x) (hp : x < p) : ¬ p ∣ x := by
  intro h
  have xp : x.natAbs < p.natAbs := by
    have l := Int.natAbs_of_nonneg (Int.le_of_lt hx)
    have r := Int.natAbs_of_nonneg (Int.le_of_lt (Int.lt_trans hx hp))
    omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h xp
  omega

private theorem shift_nonzero {a b c p : Int} (hs : ¬ p ∣ S a b c) (x : UnitRep p) :
    shift a b c p x.val ≠ 0 := by
  intro e
  apply hs
  apply unit_cancel x.property.2.2
  unfold shift at e
  exact ⟨target a b c (cell p (B a b c) x.val), by omega⟩

private theorem band_bound {m p x : Int} (hm : 0 < m) (hx : 0 < x) (hxp : x < p) :
    0 ≤ cell p m x ∧ cell p m x < m := by
  have hp := Int.lt_trans hx hxp
  exact ⟨Int.ediv_nonneg (Int.le_of_lt (Int.mul_pos hm hx)) (Int.le_of_lt hp),
    Int.ediv_lt_of_lt_mul hp (Int.mul_lt_mul_of_pos_left hxp hm)⟩

theorem lift_coloring {a b c p : Int} (hp : 0 < p) (hm : 0 < B a b c)
    (hs : ¬ p ∣ S a b c) {C : Nat}
    (chi : Int → Fin C)
    (hchi : ∀ x y z : Int, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      chi x = chi y → chi x = chi z → W a b c x y z ≠ 0) :
    ∃ col : UnitRep p → Fin (B a b c).toNat × Fin C,
      ∀ x y z, col x = col y → col x = col z → ¬ p ∣ W a b c x.val y.val z.val := by
  let m := B a b c
  by_cases big : m < p
  · let band (x : UnitRep p) : Fin m.toNat :=
      ⟨(cell p m x.val).toNat, (Int.toNat_lt (band_bound hm x.property.1 x.property.2.1).1).mpr (by
        rw [Int.toNat_of_nonneg (Int.le_of_lt hm)]
        exact (band_bound hm x.property.1 x.property.2.1).2)⟩
    let col (x : UnitRep p) := (band x, chi (shift a b c p x.val))
    refine ⟨col, ?_⟩
    intro x y z hxy hxz hD
    obtain ⟨q,hq⟩ := hD
    have xy : cell p m x.val = cell p m y.val := by
      have h := congrArg (fun k => (k.1.val : Int)) hxy
      change ((cell p m x.val).toNat : Int) = ((cell p m y.val).toNat : Int) at h
      rw [Int.toNat_of_nonneg (band_bound hm x.property.1 x.property.2.1).1,
          Int.toNat_of_nonneg (band_bound hm y.property.1 y.property.2.1).1] at h
      exact h
    have xz : cell p m x.val = cell p m z.val := by
      have h := congrArg (fun k => (k.1.val : Int)) hxz
      change ((cell p m x.val).toNat : Int) = ((cell p m z.val).toNat : Int) at h
      rw [Int.toNat_of_nonneg (band_bound hm x.property.1 x.property.2.1).1,
          Int.toNat_of_nonneg (band_bound hm z.property.1 z.property.2.1).1] at h
      exact h
    have hn (v : UnitRep p) : ¬ p ∣ m*v.val :=
      fun h => small_not_dvd hm big (unit_cancel v.property.2.2 h)
    have s0 : S a b c ≠ 0 := fun h => hs (h ▸ Int.dvd_zero p)
    have e := exact_lift hp hm s0 (hn x) (hn y) (hn z) xy xz hq
    exact hchi _ _ _ (shift_nonzero hs x) (shift_nonzero hs y) (shift_nonzero hs z)
      (congrArg Prod.snd hxy) (congrArg Prod.snd hxz) e
  · let band (x : UnitRep p) : Fin m.toNat :=
        ⟨x.val.toNat, (Int.toNat_lt (Int.le_of_lt x.property.1)).mpr (by
          rw [Int.toNat_of_nonneg (Int.le_of_lt hm)]
          have h := x.property.2.1
          omega)⟩
    let col (x : UnitRep p) := (band x, chi 1)
    refine ⟨col, ?_⟩
    intro x y z hxy hxz hD
    have xy : x.val = y.val := by
      have h := congrArg (fun k => (k.1.val : Int)) hxy
      change (x.val.toNat : Int) = (y.val.toNat : Int) at h
      rw [Int.toNat_of_nonneg (Int.le_of_lt x.property.1),
          Int.toNat_of_nonneg (Int.le_of_lt y.property.1)] at h
      exact h
    have xz : x.val = z.val := by
      have h := congrArg (fun k => (k.1.val : Int)) hxz
      change (x.val.toNat : Int) = (z.val.toNat : Int) at h
      rw [Int.toNat_of_nonneg (Int.le_of_lt x.property.1),
          Int.toNat_of_nonneg (Int.le_of_lt z.property.1)] at h
      exact h
    apply hs
    apply unit_cancel x.property.2.2
    rw [← xy,← xz] at hD
    have e : W a b c x.val x.val x.val = S a b c * x.val := by
      simp [W,S,Int.add_mul]
    rw [← e]
    exact hD

#print axioms exact_lift
#print axioms lift_coloring
def val2 (x : Int) : Nat :=
  if h : x ≠ 0 ∧ x % 2 = 0 then val2 (x/2) + 1 else 0
termination_by x.natAbs
decreasing_by
  rw [Int.natAbs_ediv_of_dvd (Int.dvd_of_emod_eq_zero h.2)]
  exact Nat.div_lt_self (Int.natAbs_pos.mpr h.1) (by decide : 1 < (2:Int).natAbs)

theorem factor_val2 (x : Int) (hx : x ≠ 0) :
    ∃ u : Int, u % 2 = 1 ∧ x = 2 ^ val2 x * u := by
  rw [val2]
  split
  next h =>
    have splitX := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h.2)
    have neD : x/2 ≠ 0 := by intro h0; rw [h0,Int.zero_mul] at splitX; omega
    obtain ⟨u,hu,he⟩ := factor_val2 (x/2) neD
    refine ⟨u,hu, ?_⟩
    rw [Int.pow_succ]
    grind
  next h =>
    have ho : x % 2 = 1 := by omega
    exact ⟨x,ho,by simp⟩
termination_by x.natAbs
decreasing_by
  have heven : x % 2 = 0 := by omega
  rw [Int.natAbs_ediv_of_dvd (Int.dvd_of_emod_eq_zero heven)]
  exact Nat.div_lt_self (Int.natAbs_pos.mpr hx) (by decide : 1 < (2:Int).natAbs)

private theorem pow_tail {a b : Nat} (h : a < b) :
    ∃ d : Int, (2:Int)^b = 2^a*(2*d) := by
  obtain ⟨r,hr⟩ : ∃ r : Nat, b = a+(r+1) := ⟨b-a-1, by omega⟩
  refine ⟨2^r, ?_⟩
  rw [hr, Int.pow_add,Int.pow_succ, Int.mul_comm (2^r) 2]

private theorem unique_min {a b c : Nat} {u v w : Int}
    (hab : a < b) (hac : a < c) (hu : u % 2 = 1) :
    2^a*u+2^b*v+2^c*w ≠ (0:Int) := by
  intro h
  obtain ⟨d,hd⟩ := pow_tail hab
  obtain ⟨e,he⟩ := pow_tail hac
  rw [hd,he] at h
  have hfact : (2:Int)^a * (u+2*(d*v+e*w)) = 0 := by grind
  have hn : (2:Int)^a ≠ 0 := Int.pow_ne_zero (by decide)
  have gz := (Int.mul_eq_zero.mp hfact).resolve_left hn
  omega

theorem three_distinct_powers {a b c : Nat} {u v w : Int}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hw : w % 2 = 1) :
    2^a*u+2^b*v+2^c*w ≠ (0:Int) := by
  have hmin : (a < b ∧ a < c) ∨ (b < a ∧ b < c) ∨ (c < a ∧ c < b) := by omega
  rcases hmin with h | h | h
  · exact unique_min h.1 h.2 hu
  · intro h0
    exact unique_min (v:=u) (w:=w) h.1 h.2 hv (by omega)
  · intro h0
    exact unique_min (v:=u) (w:=v) h.1 h.2 hw (by omega)

def triChi (x : Int) : Fin 3 := ⟨(val2 x)%3, Nat.mod_lt _ (by decide)⟩

theorem tri_124 (x y z : Int) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : triChi x = triChi y) (hxz : triChi x = triChi z) : W 1 (-2) 4 x y z ≠ 0 := by
  obtain ⟨u,hu,hxu⟩ := factor_val2 x hx
  obtain ⟨v,hv,hyv⟩ := factor_val2 y hy
  obtain ⟨w,hw,hzw⟩ := factor_val2 z hz
  have axy := congrArg Fin.val hxy
  have axz := congrArg Fin.val hxz
  change val2 x % 3 = val2 y % 3 at axy
  change val2 x % 3 = val2 z % 3 at axz
  have ne1 : val2 x ≠ val2 y+1 := by omega
  have ne2 : val2 x ≠ val2 z+2 := by omega
  have ne3 : val2 y+1 ≠ val2 z+2 := by omega
  have hn : (-v)%2 = 1 := by omega
  have hno := three_distinct_powers ne1 ne2 ne3 hu hn hw
  intro he
  apply hno
  rw [Int.pow_add (m:=val2 z),Int.pow_succ]
  unfold W at he
  rw [hxu,hyv,hzw] at he
  grind

theorem upper_124 (p : Int) (hp : 0 < p) (hs : ¬ p ∣ 3) :
    ∃ col : UnitRep p → Fin 6 × Fin 3,
      ∀ x y z, col x = col y → col x = col z → ¬ p ∣ W 1 (-2) 4 x.val y.val z.val := by
  have h := lift_coloring (a:=1) (b:= -2) (c:=4) hp (by decide) (by simpa [S] using hs)
    triChi tri_124
  exact h

private theorem piece (u p r q : Int) (h : u = r + p*q) (h0 : 0 ≤ r) (h1 : r < p) :
    u % p = r := by
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

def positiveHeight (p m : Int) : Int := m + (-2*m)%p + (4*m)%p
theorem height_lower_bound {p m : Int} (hp : 5 ≤ p) (hodd : p % 2 = 1)
    (hm : 0 < m) (hmp : m < p) : 3*(p/4+1) ≤ positiveHeight p m := by
  unfold positiveHeight
  by_cases h0 : 4*m < p
  · rw [piece (-2*m) p (p-2*m) (-1) (by omega) (by omega) (by omega)]
    rw [Int.emod_eq_of_lt (show 0 ≤ 4*m by omega) h0]
    omega
  · by_cases h1 : 2*m < p
    · rw [piece (-2*m) p (p-2*m) (-1) (by omega) (by omega) (by omega)]
      rw [piece (4*m) p (4*m-p) 1 (by omega) (by omega) (by omega)]
      omega
    · by_cases h2 : 4*m < 3*p
      · rw [piece (-2*m) p (2*p-2*m) (-2) (by omega) (by omega) (by omega)]
        rw [piece (4*m) p (4*m-2*p) 2 (by omega) (by omega) (by omega)]
        omega
      · rw [piece (-2*m) p (2*p-2*m) (-2) (by omega) (by omega) (by omega)]
        rw [piece (4*m) p (4*m-3*p) 3 (by omega) (by omega) (by omega)]
        omega

theorem height_attains {p : Int} (hp : 5 ≤ p) (hodd : p % 2 = 1) :
    positiveHeight p (p/4+1) = 3*(p/4+1) := by
  unfold positiveHeight
  rw [piece (-2*(p/4+1)) p (p-2*(p/4+1)) (-1) (by omega) (by omega) (by omega)]
  rw [piece (4*(p/4+1)) p (4*(p/4+1)-p) 1 (by omega) (by omega) (by omega)]
  omega

theorem hard_gate_124 {p m : Int} (hp : 13 ≤ p) (hodd : p % 2 = 1)
    (hm : 0 < m) (hmp : m < p) : 9 < positiveHeight p m := by
  have h := height_lower_bound (by omega) hodd hm hmp
  omega

#print axioms factor_val2
#print axioms three_distinct_powers
#print axioms tri_124
#print axioms upper_124
#print axioms height_lower_bound
#print axioms height_attains
#print axioms hard_gate_124

def band124 (p x : Int) : Fin 5 :=
  if 5*x < p then 0 else if 25*x < 12*p then 1 else
  if 25*x < 13*p then 2 else if 5*x < 4*p then 3 else 4

def cuts124 (i : Fin 5) : Int × Int :=
  if i = 0 then (0,5) else if i = 1 then (5,12) else
  if i = 2 then (12,13) else if i = 3 then (13,20) else (20,25)

def goal124 (i : Fin 5) : Int :=
  if i = 0 then 0 else if i = 1 then 1 else if i = 3 then 2 else 3

private theorem cut_bounds {p x : Int} (hx : 0 < x) (hxp : x < p) :
    (cuts124 (band124 p x)).1*p ≤ 25*x ∧ 25*x < (cuts124 (band124 p x)).2*p := by
  unfold band124
  split <;> try (simp [cuts124]; omega)
  split <;> try (simp [cuts124]; omega)
  split <;> try (simp [cuts124]; omega)
  split <;> (simp [cuts124]; omega)

private theorem quotient124 {p x y z q : Int} {j : Fin 5} (hp : 0 < p)
    (hx : 0 < x ∧ x < p) (hy : 0 < y ∧ y < p) (hz : 0 < z ∧ z < p)
    (ix : band124 p x = j) (iy : band124 p y = j) (iz : band124 p z = j)
    (he : W 1 (-2) 4 x y z = p*q) :
    j ≠ 2 ∧ q = goal124 j := by
  have bx := cut_bounds hx.1 hx.2
  have byy := cut_bounds hy.1 hy.2
  have bz := cut_bounds hz.1 hz.2
  rw [ix] at bx; rw [iy] at byy; rw [iz] at bz
  let u := (cuts124 j).1
  let v := (cuts124 j).2
  change u*p ≤ 25*x ∧ 25*x < v*p at bx
  change u*p ≤ 25*y ∧ 25*y < v*p at byy
  change u*p ≤ 25*z ∧ 25*z < v*p at bz
  have hscale : 25*W 1 (-2) 4 x y z = (25*q)*p := by rw [he]; grind
  have hlo : (5*u-2*v)*p < (25*q)*p := by
    rw [← hscale]; simp only [W,Int.one_mul,Int.sub_mul,Int.mul_assoc]
    rw [Int.mul_comm (25:Int) (x + -2*y + 4*z)]
    simp only [Int.add_mul]
    have ej : (-2*y)*25 = -2*(25*y) := by grind
    have ek : (4*z)*25 = 4*(25*z) := by grind
    rw [ej,ek,Int.mul_comm x 25]
    omega
  have hhi : (25*q)*p < (5*v-2*u)*p := by
    rw [← hscale]; simp only [W,Int.one_mul,Int.sub_mul,Int.mul_assoc]
    rw [Int.mul_comm (25:Int) (x + -2*y + 4*z)]
    simp only [Int.add_mul]
    have ej : (-2*y)*25 = -2*(25*y) := by grind
    have ek : (4*z)*25 = 4*(25*z) := by grind
    rw [ej,ek,Int.mul_comm x 25]
    omega
  have low := Int.lt_of_mul_lt_mul_right hlo (Int.le_of_lt hp)
  have high := Int.lt_of_mul_lt_mul_right hhi (Int.le_of_lt hp)
  dsimp [u,v] at low high
  have allj : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  have jf := allj j
  rcases jf with rfl | rfl | rfl | rfl | rfl <;> simp [cuts124,goal124] at low high ⊢ <;> omega

def tag124 (j : Fin 5) (k : Fin 3) : Fin 13 :=
  if j = 0 then ⟨k.val, by omega⟩ else
  if j = 1 then ⟨3+k.val, by omega⟩ else
  if j = 2 then 6 else
  if j = 3 then ⟨7+k.val, by omega⟩ else ⟨10+k.val, by omega⟩

theorem tag_decode : ∀ i j : Fin 5, ∀ k l : Fin 3, tag124 i k = tag124 j l →
    i = j ∧ (i ≠ 2 → k = l) := by decide

def shift124 (p x : Int) : Int :=
  3*x - p*goal124 (band124 p x)

theorem thirteen_124 (p : Int) (hp : 0 < p) (hs : ¬ p ∣ 3) :
    ∃ col : UnitRep p → Fin 13,
      ∀ x y z, col x = col y → col x = col z → ¬ p ∣ W 1 (-2) 4 x.val y.val z.val := by
  let col (x : UnitRep p) := tag124 (band124 p x.val) (triChi (shift124 p x.val))
  refine ⟨col, ?_⟩
  intro x y z hxy hxz hd
  obtain ⟨dy,cy⟩ := tag_decode _ _ _ _ hxy
  obtain ⟨dz,cz⟩ := tag_decode _ _ _ _ hxz
  obtain ⟨q,he⟩ := hd
  obtain ⟨hne,eq⟩ := quotient124 hp
    ⟨x.property.1,x.property.2.1⟩ ⟨y.property.1,y.property.2.1⟩
    ⟨z.property.1,z.property.2.1⟩ rfl dy.symm dz.symm he
  have nz (t : UnitRep p) : shift124 p t.val ≠ 0 := by
    intro h
    apply hs
    apply unit_cancel t.property.2.2
    exact ⟨goal124 (band124 p t.val), by unfold shift124 at h; omega⟩
  apply tri_124 _ _ _ (nz x) (nz y) (nz z) (cy hne) (cz hne)
  unfold shift124
  rw [← dy,← dz,← eq]
  unfold W at he ⊢
  omega

theorem a_five_band_obstruction :
    (cell 31 5 15 = 2 ∧ cell 31 5 18 = 2 ∧ cell 31 5 13 = 2 ∧
      W 1 (-2) 4 15 18 13 = 31) ∧
    (cell 31 5 16 = 2 ∧ cell 31 5 13 = 2 ∧ cell 31 5 18 = 2 ∧
      W 1 (-2) 4 16 13 18 = 62) := by decide

#print axioms quotient124
#print axioms tag_decode
#print axioms thirteen_124
#print axioms a_five_band_obstruction

private theorem forced_three_pattern :
    ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → b ≠ d → c ≠ d → d = a := by
  intro a b c d ab ac bc bd cd
  have ab' : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have ac' : a.val ≠ c.val := fun h => ac (Fin.ext h)
  have bc' : b.val ≠ c.val := fun h => bc (Fin.ext h)
  have bd' : b.val ≠ d.val := fun h => bd (Fin.ext h)
  have cd' : c.val ≠ d.val := fun h => cd (Fin.ext h)
  apply Fin.ext
  omega

theorem three_chain_period (f : Nat → Fin 3)
    (h1 : ∀ n, f n ≠ f (n+1))
    (h2 : ∀ n, f n ≠ f (n+2)) :
    ∀ n, f n = f (n%3) := by
  have h3 (n : Nat) : f (n+3) = f n :=
    forced_three_pattern _ _ _ _ (h1 n) (h2 n) (h1 (n+1)) (h2 (n+1)) (h1 (n+2))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 3
    · rw [Nat.mod_eq_of_lt h]
    · have e : n-3+3=n := by omega
      have hr := h3 (n-3)
      rw [e] at hr
      have hm : (n-3)%3 = n%3 := by omega
      exact hr.trans ((ih (n-3) (by omega)).trans (congrArg f hm))

private theorem gcd_remainder (p a : Int) : p.gcd (a%p) = p.gcd a := by
  apply Int.gcd_right_eq_iff.mpr
  intro d hd
  rw [Int.emod_def]
  constructor
  · intro h
    have h' := Int.dvd_add h (Int.dvd_trans hd (Int.dvd_mul_right p (a/p)))
    have e : a - p*(a/p) + p*(a/p) = a := by omega
    rwa [e] at h'
  · intro h
    exact Int.dvd_sub h (Int.dvd_trans hd (Int.dvd_mul_right p (a/p)))

private theorem gcd_neg_two {p : Int} (hodd : p % 2 = 1) : p.gcd (-2) = 1 := by
  have e : ((-2:Int).natAbs) = 2 := by decide
  have d := Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_right p (-2))
  rw [Int.natAbs_natCast,e] at d
  have hle := Nat.le_of_dvd (by decide : 0 < 2) d
  have hz : p.gcd (-2) ≠ 0 := by
    intro h
    rw [h] at d
    exact (by decide : ¬ 0 ∣ (2:Nat)) d
  have ht : p.gcd (-2) ≠ 2 := by
    intro h
    have dv := Int.gcd_dvd_left p (-2)
    rw [h] at dv
    have d' := Int.dvd_iff_emod_eq_zero.mp dv
    omega
  omega

def orbitRep (p : Int) (hp : 1 < p) (hcop : p.gcd (-2) = 1) (n : Nat) : UnitRep p :=
  let u := (-2:Int)^n % p
  have hg : p.gcd u = 1 :=
    (gcd_remainder p ((-2:Int)^n)).trans (Int.gcd_pow_right_of_gcd_eq_one hcop)
  have hn : u ≠ 0 := by
    intro h0
    rw [h0, Int.gcd_zero] at hg
    have q := Int.natAbs_of_nonneg (show 0 ≤ p by omega)
    omega
  ⟨u, by
    have nz := Int.emod_nonneg ((-2:Int)^n) (by omega : p ≠ 0)
    change 0 < u ∧ u < p ∧ p.gcd u = 1
    exact ⟨by change 0 ≤ u at nz; omega, Int.emod_lt_of_pos _ (by omega), hg⟩⟩

theorem no_three_of_return {p : Int} (hp : 1 < p) (hodd : p % 2 = 1)
    {t : Nat} (hrt : (-2:Int)^t % p = 1) (hmod : t % 3 ≠ 0) :
    ¬ ∃ col : UnitRep p → Fin 3,
       ∀ x y z, col x = col y → col x = col z → ¬ p ∣ W 1 (-2) 4 x.val y.val z.val := by
  rintro ⟨col, hc⟩
  let U := orbitRep p hp (gcd_neg_two hodd)
  let f (n : Nat) := col (U n)
  have h1 : ∀ n, f n ≠ f (n+1) := by
    intro n h
    have he : (U (n+1)).val % p = (-2*(U n).val) % p := by
      change (((-2:Int)^(n+1))%p)%p = (-2*(((-2:Int)^n)%p))%p
      rw [Int.emod_emod,Int.pow_succ,Int.mul_comm ((-2:Int)^n)]
      rw [Int.mul_emod (-2) ((-2:Int)^n) p,
        Int.mul_emod (-2) (((-2:Int)^n)%p) p, Int.emod_emod]
    have hd := Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp he)
    have e : W 1 (-2) 4 (U (n+1)).val (U n).val (U n).val =
        (U (n+1)).val - -2*(U n).val := by unfold W; omega
    rw [← e] at hd
    exact hc _ _ _ h.symm h.symm hd
  have h2 : ∀ n, f n ≠ f (n+2) := by
    intro n h
    have he : (4*(U n).val) % p = (U (n+2)).val % p := by
      change (4*(((-2:Int)^n)%p))%p = (((-2:Int)^(n+2))%p)%p
      rw [Int.emod_emod,Int.pow_add]
      change _ = (((-2:Int)^n)*4)%p
      rw [Int.mul_comm ((-2:Int)^n), Int.mul_emod 4 (((-2:Int)^n)%p) p,
        Int.mul_emod 4 ((-2:Int)^n) p, Int.emod_emod]
    have hd := Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp he)
    have e : W 1 (-2) 4 (U (n+2)).val (U (n+2)).val (U n).val =
        4*(U n).val - (U (n+2)).val := by unfold W; omega
    rw [← e] at hd
    exact hc _ _ _ rfl h.symm hd
  have ut : U t = U 0 := by
    apply Subtype.ext
    change (-2:Int)^t%p = (-2:Int)^0%p
    rw [Int.pow_zero,Int.emod_eq_of_lt (show (0:Int) ≤ 1 by decide) hp]
    exact hrt
  have f0 : f t = f 0 := congrArg col ut
  have hm := three_chain_period f h1 h2 t
  have cases : t%3=1 ∨ t%3=2 := by omega
  rcases cases with h | h <;> rw [h] at hm
  · exact h1 0 (f0.symm.trans hm)
  · exact h2 0 (f0.symm.trans hm)

theorem no_three_17 : ¬ ∃ col : UnitRep 17 → Fin 3,
       ∀ x y z, col x = col y → col x = col z → ¬ (17:Int) ∣ W 1 (-2) 4 x.val y.val z.val :=
  no_three_of_return (t:=16) (by decide) (by decide) (by decide) (by decide)

#print axioms three_chain_period
#print axioms no_three_of_return
#print axioms no_three_17

theorem coefficient_guard_124 (p : Int) (hp : 13 ≤ p) :
    ∀ i j k : Bool, (i || j || k) = true →
      ¬ p ∣ ((if i then 1 else 0) + (if j then -2 else 0) + (if k then 4 else 0) : Int) := by
  intro i j k h
  let v : Int := (if i then 1 else 0) + (if j then -2 else 0) + (if k then 4 else 0)
  have vNZ : v ≠ 0 := by
    cases i <;> cases j <;> cases k <;> simp [v] at h ⊢ <;> decide
  have vsmall : v.natAbs ≤ 5 := by cases i <;> cases j <;> cases k <;> decide
  intro hd
  have hp' := Int.natAbs_of_nonneg (show 0 ≤ p by omega)
  exact vNZ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

def eqBandTriple (p m j x y z : Int) : Prop :=
  cell p m x = j ∧ cell p m y = j ∧ cell p m z = j

theorem equal_band_sharpness31 :
    ∀ m : Fin 5,
      let M : Int := (m.val : Int) + 1
      let j : Int := if m = 4 then 2 else 0
      let (x,y,z) := if m = 4 then (15,18,13) else if m = 3 then (5,1,7) else (1,1,8)
      let (x',y',z') := if m = 4 then (16,13,18) else (2,3,1)
      eqBandTriple 31 M j x y z ∧ eqBandTriple 31 M j x' y' z' ∧
        W 1 (-2) 4 x y z = 31 ∧ W 1 (-2) 4 x' y' z' = (if m = 4 then 62 else 0) := by
  unfold eqBandTriple
  decide

#print axioms coefficient_guard_124
#print axioms equal_band_sharpness31

end ModularColorLift
