import Gaps
namespace Gap7

/-- The polynomial is displayed after removing the common scaling t. -/
theorem weakExpansion (x t w h r : Int) (ht : t≠0)
    (e : (x+t*(h+r))^7+(x+t*w)^7=x^7+(x+t*(w+h))^7) :
    ∃ A B : Int, 7*r*x^6+21*t*(r*(r+2*h)-2*w*h)*x^5+7*t^2*A+t^6*B=0 := by
  let C (j : Nat) := (h+r)^j+w^j-(w+h)^j
  refine ⟨5*C 3*x^4+5*t*C 4*x^3+3*t^2*C 5*x^2+t^3*C 6*x,C 7,?_⟩
  apply Int.eq_of_mul_eq_mul_left ht
  dsimp only [C]
  grind

theorem smallCoprime (q t : Nat) (hq : small q) (ht : ¬q ∣ t) : q.Coprime t := by
  have a : t%q≠0 := fun e => ht (Nat.dvd_of_mod_eq_zero e)
  have v : 0<q := by unfold small at hq;omega
  have k := Nat.mod_lt t v
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
  rcases hq with rfl|rfl|rfl
  · have h : t%2=1 := by omega
    rw [h];decide
  · have h : t%3=1 ∨ t%3=2 := by omega
    rcases h with h|h <;> rw [h] <;> decide
  · have h : t%7=1 ∨ t%7=2 ∨ t%7=3 ∨ t%7=4 ∨ t%7=5 ∨ t%7=6 := by omega
    rcases h with h|h|h|h|h|h <;> rw [h] <;> decide

theorem denominator (x t w h r : Nat) (ht : 0<t) (co : t.Coprime x)
    (e : (x+t*(h+r))^7+(x+t*w)^7=x^7+(x+t*(w+h))^7)
    (m : 42 ∣ t*r) : 6*t ∣ r := by
  have ei := congrArg (fun n : Nat => (n:Int)) e
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at ei
  obtain ⟨A,B,E⟩ := weakExpansion x t w h r (by omega) ei
  have base : t ∣ r := by
    apply (co.pow_right 6).dvd_of_dvd_mul_right
    by_cases k : 7 ∣ t
    · obtain ⟨z,hz⟩ := k
      have zi : (t:Int)=7*z := by omega
      rw [← Int.natCast_dvd_natCast,Int.natCast_mul,Int.natCast_pow]
      apply (Int.mul_dvd_mul_iff_left (by decide : (7:Int)≠0)).mp
      refine ⟨-3*(r*(r+2*(h:Int))-2*w*h)*x^5-t*A-z*(t:Int)^4*B,?_⟩
      rw [zi] at E ⊢; clear e ei m co ht; grind
    · apply (smallCoprime 7 t (by decide) k).symm.dvd_of_dvd_mul_left
      rw [← Int.natCast_dvd_natCast]
      simp only [Int.natCast_mul,Int.natCast_pow]; change (t:Int) ∣ 7*((r:Int)*(x:Int)^6)
      refine ⟨-21*(r*(r+2*(h:Int))-2*w*h)*x^5-7*t*A-(t:Int)^5*B,?_⟩
      clear e ei m co ht; grind
  obtain ⟨k,hk⟩ := base
  have ki : (r:Int)=(t:Int)*k := by rw [hk,Int.natCast_mul]
  have lin : ∃ V : Int, 7*k*(x:Int)^6=42*w*h*(x:Int)^5+(t:Int)*V := by
    refine ⟨-21*k*(r+2*(h:Int))*x^5-7*A-(t:Int)^4*B,?_⟩
    apply Int.eq_of_mul_eq_mul_left (by omega : (t:Int) ≠ 0)
    rw [ki] at E ⊢; clear e ei m co ht; grind
  obtain ⟨V,H⟩ := lin
  have part (q : Nat) (hq : q=2 ∨ q=3) : q ∣ k := by
    have q42 : q ∣ 42 := by rcases hq with rfl|rfl <;> decide
    have q7 : q.Coprime 7 := by rcases hq with rfl|rfl <;> decide
    by_cases qt : q ∣ t
    · have qx : q.Coprime x := by
        have gd := Nat.gcd_dvd_gcd_of_dvd_left x qt
        rw [Nat.coprime_iff_gcd_eq_one.mp co] at gd
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one gd)
      apply q7.dvd_of_dvd_mul_left
      apply (qx.pow_right 6).dvd_of_dvd_mul_right
      rw [← Int.natCast_dvd_natCast]
      simp only [Int.natCast_mul,Int.natCast_pow]; change (q:Int) ∣ 7*k*(x:Int)^6
      rw [H]
      apply Int.dvd_add
      · have z : (q:Int) ∣ 42 := by rcases hq with rfl|rfl <;> decide
        exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left z) )
      · exact Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr qt)
    · have qc := smallCoprime q t (by unfold small;omega) qt
      rw [hk] at m
      exact qc.dvd_of_dvd_mul_left (qc.dvd_of_dvd_mul_left (Nat.dvd_trans q42 m))
  have sk : 6 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3)
    (part 2 (by decide)) (part 3 (by decide))
  rw [hk,Nat.mul_comm 6]
  exact (Nat.mul_dvd_mul_iff_left ht).mpr sk

theorem phiLow (x z : Nat) (hz : 0<z) : 7*x^6 < Phi x z := by
  have m : 0<z^6 := Nat.pow_pos hz
  unfold Phi
  omega

theorem phiUpper (x z : Nat) : Phi x z ≤ 7*(x+z)^6 := by
  have p : 7*(x+z)^6 = Phi x z +
      (21*x^5*z+70*x^4*z^2+105*x^3*z^3+84*x^2*z^4+35*x*z^5+6*z^6) := by
    unfold Phi
    grind
  omega

theorem six (x z : Nat) : (x+z)^6 ≤ x^6+6*z*(x+z)^5 := by
  have p : x^6+6*z*(x+z)^5 =
      (x+z)^6+(15*x^4*z^2+40*x^3*z^3+45*x^2*z^4+24*x*z^5+5*z^6) := by grind
  omega

theorem high (x t w g h : Nat)
    (hg : 0<g) (ht : 0<t) (hh : 6*t+h ≤ g)
    (hw : g≤w)
    (e : (x+t*g)^7+(x+t*w)^7=x^7+(x+t*(w+h))^7) :
    x+t*(w+h)<2*w^2 := by
  have dt : D x (t*g) = D (x+t*w) (t*h) := by
    rw [Nat.mul_add,← Nat.add_assoc x (t*w) (t*h),binomial x (t*g),binomial (x+t*w) (t*h)] at e
    omega
  let d := x+t*(w+h)
  have lo : g*x^6<h*d^6 := by
    have tr : 0<t*7 := Nat.mul_pos ht (by decide)
    apply (Nat.mul_lt_mul_left tr).mp
    calc
      t*7*(g*x^6) = t*g*(7*x^6) := by grind
      _ < D x (t*g) := Nat.mul_lt_mul_of_pos_left
        (phiLow _ _ (Nat.mul_pos ht hg)) (Nat.mul_pos ht hg)
      _ = D (x+t*w) (t*h) := dt
      _ ≤ t*h*(7*((x+t*w)+t*h)^6) := Nat.mul_le_mul_left _ (phiUpper _ _)
      _ = t*7*(h*d^6) := by unfold d; grind
  have wd : 0<w := by omega
  have dp : 0<d := Nat.lt_of_lt_of_le (Nat.mul_pos ht (by omega : 0<w+h))
    (Nat.le_add_left _ x)
  have v : 6*t*(d*d^5) < 6*t*((g*(w+h))*d^5) := by
    have low := Nat.mul_le_mul_right (d^6) hh
    rw [Nat.add_mul] at low
    have up : g*d^6 ≤ g*x^6+6*t*((g*(w+h))*d^5) := by
      calc
        g*d^6 ≤ g*(x^6+6*(t*(w+h))*d^5) := Nat.mul_le_mul_left _ (six x (t*(w+h)))
        _ = g*x^6 + 6*t*((g*(w+h))*d^5) := by grind
    rw [Nat.mul_comm d (d^5),← Nat.pow_succ]
    change 6*t*d^6 < 6*t*(g*(w+h)*d^5)
    omega
  have u := (Nat.mul_lt_mul_right (Nat.pow_pos dp)).mp
    ((Nat.mul_lt_mul_left (Nat.mul_pos (by decide : 0<6) ht)).mp v)
  have f : g*(w+h)≤2*w^2 := by
    calc g*(w+h) ≤ w*(w+w) := Nat.mul_le_mul hw (by omega)
         _ = 2*w^2 := by grind
  exact Nat.lt_of_lt_of_le u f

theorem rayBounds (x t w h r : Nat) (ht : 0<t) (hh : 0<h) (hr : 0<r)
    (hw : h+r≤w) (co : t.Coprime x)
    (e : (x+t*(h+r))^7+(x+t*w)^7=x^7+(x+t*(w+h))^7) :
    6*t ∣ r ∧ x+t*(w+h)<2*w^2 := by
  have ca : x<x+t*(h+r) := Nat.lt_add_of_pos_right (Nat.mul_pos ht (by omega))
  have ab : x+t*(h+r)≤x+t*w := Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) x
  have bd : x+t*w<x+t*(w+h) := by
    rw [Nat.mul_add,← Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos ht hh)
  have z := (nested _ _ _ _ ca ab bd e).2.1
  have m : 42 ∣ t*r := by
    rw [Nat.mul_add t h r,Nat.mul_add t w h] at z
    omega
  have a := denominator x t w h r ht co e m
  have f := Nat.le_of_dvd hr a
  exact ⟨a,high x t w (h+r) h (by omega) ht (by omega) hw e⟩

/-- Direct form for the original four bases and any divisor of the three gaps
    that is coprime to the least base. No upper bound on any parameter. -/
theorem height (c a b d t : Nat) (hca : c<a) (hab : a≤b) (hbd : b<d)
    (ht : 0<t) (co : t.Coprime c)
    (ta : t ∣ a-c) (tb : t ∣ b-c) (td : t ∣ d-b)
    (e : a^7+b^7=c^7+d^7) :
    6*t^2 ∣ (a-c)-(d-b) ∧ d*t^2 < 2*(b-c)^2 := by
  obtain ⟨g,ug⟩ := ta
  obtain ⟨w,uw⟩ := tb
  obtain ⟨h,uh⟩ := td
  have z := (nested c a b d hca hab hbd e).1
  have hh : 0<h := by
    apply Nat.lt_of_not_ge; intro hh
    have h0 : h=0 := by omega
    rw [h0,Nat.mul_zero] at uh
    omega
  have hw : g≤w := Nat.le_of_mul_le_mul_left (by omega) ht
  have hg : h<g := (Nat.mul_lt_mul_left ht).mp (by omega)
  let r := g-h
  have rg : h+r=g := by unfold r;omega
  have ur : (a-c)-(d-b)=t*r := by
    have v : t*(h+r)=t*g := by rw [rg]
    rw [Nat.mul_add] at v
    omega
  have de : c+t*(w+h)=d := by rw [Nat.mul_add];omega
  have E : (c+t*(h+r))^7+(c+t*w)^7=c^7+(c+t*(w+h))^7 := by
    rw [rg,de,show c+t*g=a by omega,show c+t*w=b by omega]
    exact e
  have br := rayBounds c t w h r ht hh (by unfold r;omega) (by omega) co E
  rw [de] at br
  constructor
  · rw [ur,show 6*t^2=t*(6*t) by grind]
    exact (Nat.mul_dvd_mul_iff_left ht).mpr br.1
  · rw [uw,show 2*(t*w)^2=2*w^2*t^2 by grind]
    exact Nat.mul_lt_mul_of_pos_right br.2 (Nat.pow_pos ht)

#print axioms denominator
#print axioms rayBounds
#print axioms height
end Gap7
