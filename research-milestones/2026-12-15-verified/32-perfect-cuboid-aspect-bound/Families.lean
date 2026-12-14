/-
  An unbounded family satisfying every preliminary H2 sieve
  and failing the geometric band. Uses Aspect.lean, no other dependency.
-/
import Aspect

namespace Pass32
set_option maxHeartbeats 1400000

def Small (Y : Nat) :=
  ∀ p i : Nat, 1<p → (∀ t : Nat, t ∣ p → t=1 ∨ t=p) →
      p^i ∣ Y → (p^i)^10 ≤ Y^6

theorem split (p i a b : Nat) (pr : ∀ t : Nat, t ∣ p → t=1 ∨ t=p)
    (cp : a.Coprime b) (hv : p^i ∣ a*b) : p^i ∣ a ∨ p^i ∣ b := by
  by_cases e : p ∣ a
  · have q : Nat.Coprime p b := Nat.Coprime.coprime_dvd_left e cp
    exact Or.inl ((q.pow_left i).dvd_of_dvd_mul_right hv)
  have c := pr (p.gcd a) (Nat.gcd_dvd_left p a)
  have q : Nat.Coprime p a := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    exact c.resolve_right (fun h => e (h ▸ Nat.gcd_dvd_right p a))
  exact Or.inr ((q.pow_left i).dvd_of_dvd_mul_left hv)

theorem atomPower {m Y z : Nat} (yp : 0<Y) (mp : 0<m) (md : z ∣ m)
    (cap : m^2≤Y) : z^10 ≤ Y^6 := by
  have t := Nat.pow_le_pow_left (Nat.le_of_dvd mp md) 10
  have q := Nat.pow_le_pow_left cap 5
  rw [←Nat.pow_mul] at q
  exact Nat.le_trans t (Nat.le_trans q (Nat.pow_le_pow_right yp (by decide)))

theorem atoms (d A : Nat) (dp : 2≤d) (da : d≤A) (co : d.Coprime (A*(A+1))) :
    Small (d*(A*(A+1))) := by
  have ap : 0<A := by omega
  have yp : 0<d*(A*(A+1)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos ap (by omega))
  have cp : A.Coprime (A+1) := by
    have h:=Nat.dvd_sub (Nat.gcd_dvd_right A (A+1)) (Nat.gcd_dvd_left A (A+1))
    rw [show A+1-A=1 by omega] at h
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp h)
  have low : d≤A*(A+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have la : A+1 ≤ d*A := by
    have t:=Nat.mul_le_mul_right A dp;omega
  have u : (A+1)^2≤d*(A*(A+1)) := by
    rw [←Nat.mul_assoc, Nat.pow_two]
    exact Nat.mul_le_mul_right _ la
  intro p i _ pr h
  rcases split p i _ _ pr co h with q|q
  · exact atomPower yp (by omega) q (by rw [Nat.pow_two];exact Nat.mul_le_mul_left _ low)
  rcases split p i _ _ pr cp q with a|a
  · exact atomPower yp ap a (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) u)
  exact atomPower yp (by omega) a u

theorem multipleNear (d a : Nat) (hd : d ∣ 2*a+1) : Nat.Coprime d (a*(a+1)) := by
  have p : d.Coprime a := by
    have b:=Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left d a) hd)
      (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right d a) 2)
    rw [show 2*a+1-2*a=1 by omega] at b
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp b)
  have q : d.Coprime (a+1) := by
    have b:=Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right d (a+1)) 2)
      (Nat.dvd_trans (Nat.gcd_dvd_left d (a+1)) hd)
    rw [show 2*(a+1)-(2*a+1)=1 by omega] at b
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp b)
  exact p.mul_right q

theorem pair (X d : Nat) (dp : 2≤d) (odd : X%2=1) (z : d^2 ∣ X) (lo : 3*d^2≤X) :
    d ∣ X^2 ∧ 4 ∣ X^2/d-d ∧ Small ((X^2/d-d)/4) ∧
    Nat.gcd X ((X^2/d-d)/2) ∣ d := by
  obtain ⟨k,hk⟩:=z
  have e : X=d*(d*k) := by rw [hk,Nat.pow_two,Nat.mul_assoc]
  have dv : d ∣ X := ⟨d*k,e⟩
  have op : (d*k)%2=1 := by
    by_cases h : (d*k)%2=1
    · exact h
    have t : 2 ∣ d*k := by omega
    have t' := Nat.dvd_mul_left_of_dvd t d
    rw [←e] at t';omega
  let a:=(d*k)/2
  have ha : d*k=2*a+1 := by unfold a;omega
  have al : d≤a := by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ (by omega)
    rw [←Nat.pow_two]
    rw [ha] at e
    rw [Nat.mul_add,Nat.mul_one,show d*(2*a)=2*(d*a) by grind] at e
    have b : d≤d^2 := by have j:=Nat.mul_le_mul_left d (show 1≤d by omega);rw [Nat.mul_one,←Nat.pow_two] at j;exact j
    omega
  have e1 : X^2/d=X*(d*k) := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [Nat.mul_assoc, Nat.mul_comm (d*k),←e,←Nat.pow_two]
  have eq : X^2/d=d+4*(d*(a*(a+1))) := by
    rw [e1,e,ha];grind
  have sub : X^2/d-d=4*(d*(a*(a+1))) := by omega
  refine ⟨by rw [Nat.pow_two];exact Nat.dvd_mul_right_of_dvd dv X,⟨_,sub⟩,?_,?_⟩
  · rw [sub,Nat.mul_div_cancel_left _ (by decide)]
    exact atoms d a dp al (multipleNear _ _ ⟨k,ha.symm⟩)
  · let g:= X.gcd ((X^2/d-d)/2)
    have c : g ∣ X^2/d := by rw [e1];exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
    have b : g ∣ X^2/d-d := by
      have a0:=Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right X ((X^2/d-d)/2)) 2
      rw [show 2*((X^2/d-d)/2)=X^2/d-d by omega] at a0
      exact a0
    have h:= Nat.dvd_sub c b
    rw [show X^2/d-(X^2/d-d)=d by omega] at h
    exact h

#print axioms pair
end Pass32

namespace Pass32
set_option maxHeartbeats 1400000

def base := 30525313

def param (n : Nat) := base^(n+2)

theorem clean (n : Nat) : Small (base^n) := by
  have c : Nat.Coprime 3497 8729 := by decide
  have p:=c.pow n n
  intro q i _ pr h
  have e : base^n=3497^n*8729^n := by rw [←Nat.mul_pow];rfl
  rw [e] at h
  have l (a : Nat) (ap : 0<a) (v : a^10≤base^6) (r : q^i ∣ a^n) :
      (q^i)^10≤(base^n)^6 := by
    have z:=Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pow_pos ap) r) 10
    have w:=Nat.pow_le_pow_left v n
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 10,Nat.mul_comm 6,Nat.pow_mul,Nat.pow_mul] at w
    exact Nat.le_trans z w
  rcases split q i _ _ pr p h with d|d
  · exact l 3497 (by decide) (by decide) d
  exact l 8729 (by decide) (by decide) d

def Passes (X d e f : Nat) : Prop :=
    X%2=1 ∧ 0<f ∧ f<e ∧ e≤d ∧ d<X ∧ e^2<2*f^2 ∧
    d ∣ X^2 ∧ e ∣ X^2 ∧ f ∣ X^2 ∧
    (let u := X^2/d-d
     let v := X^2/e-e
     4 ∣ u ∧ 4 ∣ v ∧ Nat.gcd (Nat.gcd X (u/2)) (v/2)=1 ∧
     (∀ Y : Nat, Y=X ∨ Y=u/4 ∨ Y=v/4 →
       ∀ p i Q : Nat, 1<p → (∀ t : Nat, t ∣ p → t=1 ∨ t=p) →
         0<i → Y=p^i*Q → ¬p ∣ Q → (p^i)^10<68*Y^6))

theorem smallOK (Y : Nat) (q : Small Y) :
    ∀ p i Q : Nat, 1<p → (∀ t : Nat, t ∣ p → t=1 ∨ t=p) →
      0<i → Y=p^i*Q → ¬p ∣ Q → (p^i)^10<68*Y^6 := by
  intro p i Q pp pr _ e _
  have t:=q p i pp pr ⟨Q,e⟩
  have w:= Nat.pow_pos (Nat.pow_pos (show 0<p by omega) (n:=i)) (n:=10)
  omega

theorem odd (n : Nat) : (param n)%2=1 := by
  unfold param
  rw [Nat.pow_mod,show base%2=1 by decide,Nat.one_pow]

theorem divBase (d n : Nat) (dv : d^2 ∣ base^2) : d^2 ∣ param n := by
  unfold param;rw [Nat.pow_add]
  exact Nat.dvd_mul_left_of_dvd dv _

theorem high (n : Nat) : 931794733747969 ≤ param n :=
  Nat.pow_le_pow_right (by decide : 0<base) (by omega : 2≤n+2)

theorem fullFilter (n : Nat) : Passes (param n) 377 301 269 := by
  have l:=high n
  obtain ⟨a,u,s,g⟩:=pair (param n) 377 (by decide) (odd n)
     (divBase _ n (by decide)) (by omega)
  obtain ⟨b,v,t,h⟩:=pair (param n) 301 (by decide) (odd n)
     (divBase _ n (by decide)) (by omega)
  have f : 269 ∣ (param n)^2 := by
    have r:=Nat.dvd_trans (by decide : 269 ∣ 269^2) (divBase 269 n (by decide))
    rw [Nat.pow_two];exact Nat.dvd_mul_right_of_dvd r _
  refine ⟨odd n,by decide,by decide,by decide,by omega,by decide,a,b,f,u,v,?_,?_⟩
  · let X:=param n
    let A:=(X^2/377-377)/2
    let B:=(X^2/301-301)/2
    let D:=(X.gcd A).gcd B
    have i : D ∣ X.gcd A := Nat.gcd_dvd_left _ _
    have j : D ∣ X.gcd B := Nat.dvd_gcd (Nat.dvd_trans i (Nat.gcd_dvd_left _ _))
       (Nat.gcd_dvd_right _ _)
    have k := Nat.dvd_gcd (Nat.dvd_trans i g) (Nat.dvd_trans j h)
    exact Nat.dvd_one.mp k
  · intro Y hy
    rcases hy with hx|hx|hx <;> subst Y
    · exact smallOK _ (clean _)
    · exact smallOK _ s
    · exact smallOK _ t

theorem failsLower (n : Nat) : (14*269)^23 < 5^23*(param n)^8 := by
  have a:=Nat.pow_le_pow_left (high n) 8
  exact Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left (5^23) a)

theorem strictIncrease (n : Nat) : param n < param (n+1) := by
  apply Nat.pow_lt_pow_right (by decide : 1<base)
  omega

#print axioms fullFilter
#print axioms failsLower
end Pass32

namespace Pass32
set_option maxHeartbeats 1100000

def Tri (X d e f : Nat) :=
  (X^2/d-d)^2+(X^2/e-e)^2=(X^2/f-f)^2

/-- Check the conjunction collects exactly H2's premises, apart from
the equality under test. -/
theorem audit : Shape32.H2 ↔ ∀ X d e f, Passes X d e f → ¬Tri X d e f := by
  constructor
  · intro q X d e f p
    obtain ⟨x0,hf,he,hd,hx,lf,da,db,dc,ha,hb,hp,hs⟩:=p
    exact q X d e f x0 hf he hd hx lf da db dc ha hb hp hs
  · intro q X d e f x0 hf he hd hx lf da db dc
    dsimp only
    intro ha hb hp hs
    exact q X d e f ⟨x0,hf,he,hd,hx,lf,da,db,dc,ha,hb,hp,hs⟩

/-- This specific choice also survives the positive-coefficient and
square-discriminant checks for the reciprocal triangle quadratic. -/
theorem auxiliary :
    (301*269)^2+(377*269)^2=(377*301)^2+3963546001 ∧
    (377^2+301^2)*(377^2-269^2)*(301^2-269^2)=17209440^2 := by decide

/-- Infinitely many distinct tuples meet all the hypotheses of H2 but
violate the new geometric band, so none give triangles. -/
theorem separation (n : Nat) :
    param n < param (n+1) ∧ Passes (param n) 377 301 269 ∧
      ¬Shape32.Band (param n) 377 269 ((param n)^2/377-377) ((param n)^2/301-301) ∧
      ¬Tri (param n) 377 301 269 := by
  have fail : ¬Shape32.Band (param n) 377 269 ((param n)^2/377-377) ((param n)^2/301-301) :=
    fun b => Nat.lt_asymm (failsLower n) b.1
  refine ⟨strictIncrease n, fullFilter n, fail,?_⟩
  obtain ⟨_,hf,he,hd,hx,_,da,db,dc,ha,hb,_,_⟩:=fullFilter n
  exact fun eq => fail (Shape32.triangle _ _ _ _ hf he hd hx da db dc
    (Nat.dvd_trans (by decide : 2 ∣ 4) ha)
    (Nat.dvd_trans (by decide : 2 ∣ 4) hb) eq)

#print axioms audit
#print axioms separation
end Pass32
