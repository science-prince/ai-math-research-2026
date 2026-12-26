import WiderH2AdaptiveDevCore

namespace WiderFibFiveCyclotomicV3Draft

def positive (p : ℕ) : Prop := p%5=1 ∨ p%5=4
instance (p : ℕ) : Decidable (positive p) := by unfold positive; infer_instance

private theorem fifthPowers {R : Type*} [CommRing R] (u w : R)
    (hu : u^2+u=1) (hw : w^2=u*w-1) :
    w^4=u-w ∧ w^5=1 ∧ w^2+w^3= -u-1 := by
  have hua : u^2-1= -u := by
    calc
      u^2-1 = u^2-(u^2+u) := congrArg (fun x : R => u^2-x) hu.symm
      _ = -u := by ring
  have h3 : w^3= -(u*w)-u := by
    calc
      w^3 = w^2*w := pow_succ w 2
      _ = (u*w-1)*w := congrArg (fun x : R => x*w) hw
      _ = u*w^2-w := by ring
      _ = (u^2-1)*w-u := by rw [hw]; ring
      _ = -(u*w)-u := by rw [hua]; ring
  have h4 : w^4=u-w := by
    calc
      w^4 = w^3*w := pow_succ w 3
      _ = -(u*w^2)-u*w := by rw [h3]; ring
      _ = -(u^2+u)*w+u := by rw [hw]; ring
      _ = u-w := by rw [hu]; ring
  refine ⟨h4,?_,?_⟩
  · calc
      w^5=w^4*w := pow_succ w 4
      _=u*w-w^2 := by rw [h4]; ring
      _=1 := by rw [hw]; ring
  · rw [h3,hw]; ring

private theorem reducedPow {R : Type*} [CommRing R] {w : R}
    (h : w^5=1) (j : ℕ) : w^j=w^(j%5) := by
  calc
    w^j=w^(j%5+5*(j/5)) := congrArg (fun n : ℕ => w^n) (Nat.mod_add_div j 5).symm
    _=w^(j%5) := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem rootFiveFrobenius {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] (hp : p.Prime) (hp5 : 5<p)
    (u w : R) (hu : u^2+u=1) (hw : w^2=u*w-1) :
    (1+2*u)^p = if positive p then 1+2*u else -(1+2*u) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h4,h5,hs⟩ := fifthPowers u w hu hw
  have hu0 : u=w+w^4 := by rw [h4]; ring
  have q0 : p%5 ≠ 0 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : (5:ℕ).Prime) hp).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
  have hpower : u^p = w^(p%5)+w^((4*(p%5))%5) := by
    calc
      u^p = (w+w^4)^p := congrArg (fun z : R => z^p) hu0
      _ = w^p+(w^4)^p := add_pow_char w (w^4) p
      _ = w^(p%5)+(w^4)^(p%5) := by
        rw [reducedPow h5 p]
        have h55 : (w^4)^5=1 := by
          rw [← pow_mul, Nat.mul_comm 4 5, pow_mul,h5,one_pow]
        rw [reducedPow h55 p]
      _ = _ := by rw [← pow_mul, reducedPow h5 (4*(p%5))]
  have hUs : u^p = if positive p then u else -u-1 := by
    rw [hpower]
    rcases hmod with h1 | h2 | h3 | h4p
    · have ht : positive p := Or.inl h1
      simpa only [h1,if_pos ht,pow_one] using hu0.symm
    · have ht : ¬positive p := by unfold positive; omega
      simpa only [h2,if_neg ht] using hs
    · have ht : ¬positive p := by unfold positive; omega
      simpa only [h3,if_neg ht] using (add_comm (w^3) (w^2)).trans hs
    · have ht : positive p := Or.inr h4p
      rw [h4p,if_pos ht,show (4:ℕ)*4%5=1 by decide,pow_one]
      exact (add_comm (w^4) w).trans hu0.symm
  have ht : (2:R)^p=2 := by
    calc
      (2:R)^p=(1+1)^p := congrArg (fun t : R => t^p) (one_add_one_eq_two.symm)
      _=2 := by rw [add_pow_char (1:R) 1 p,one_pow,one_add_one_eq_two]
  rw [add_pow_char (1:R) (2*u) p,one_pow,mul_pow,ht,hUs]
  by_cases h : positive p
  · simp only [if_pos h]
  · simp only [if_neg h]
    ring

private instance liftCharP (R : Type*) [CommRing R] (a b : R)
    (p : ℕ) [CharP R p] : CharP (QuadraticAlgebra R a b) p where
  cast_eq_zero_iff n := by
    change ((⟨(n:R),0⟩:QuadraticAlgebra R a b)=⟨0,0⟩) ↔ p∣n
    constructor
    · intro h
      exact (CharP.cast_eq_zero_iff R p n).mp (congrArg QuadraticAlgebra.re h)
    · intro h
      exact QuadraticAlgebra.ext ((CharP.cast_eq_zero_iff R p n).mpr h) rfl

private theorem basisSquare (R : Type*) [CommRing R] (a b : R) :
    (⟨0,1⟩ : QuadraticAlgebra R a b)^2 = ⟨a,b⟩ := by
  rw [pow_two,QuadraticAlgebra.mk_mul_mk]
  apply QuadraticAlgebra.ext <;> simp

theorem eulerFiveWithoutReciprocity {p : ℕ} (hp : p.Prime) (hp5 : 5<p) :
    (5:ZMod p)^(p/2) = if positive p then 1 else -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let K := ZMod p
  let U := QuadraticAlgebra K (1:K) (-1:K)
  let u0 : U := ⟨0,1⟩
  let T := QuadraticAlgebra U (-1:U) u0
  let w : T := ⟨0,1⟩
  let g : U →+* T := algebraMap U T
  let f : K →+* U := algebraMap K U
  let C : K →+* T := g.comp f
  let u : T := g u0
  let d : T := 1+2*u
  let chi : K := (5:K)^(p/2)
  let s : K := if positive p then 1 else -1
  have hu0 : u0^2+u0=1 := by
    have hx : u0^2=(⟨1,-1⟩:U) := basisSquare K (1:K) (-1)
    rw [hx]
    exact QuadraticAlgebra.ext (show (1:K)+0=1 from add_zero _)
      (show (-1:K)+1=0 from neg_add_cancel _)
  have hu : u^2+u=1 := by
    simpa only [u,map_add,map_pow,map_one] using congrArg g hu0
  have hw : w^2=u*w-1 := by
    have hws : w^2=(⟨-1,u0⟩:T) := basisSquare U (-1:U) u0
    have hprod : u*w=(⟨0,u0⟩:T) := by
      change ((⟨u0,0⟩:T)*⟨0,1⟩)=⟨0,u0⟩
      rw [QuadraticAlgebra.mk_mul_mk]
      apply QuadraticAlgebra.ext <;> simp
    rw [hws,hprod]
    exact QuadraticAlgebra.ext (show (-1:U)=0-1 from (zero_sub (1:U)).symm)
      (show u0=u0-0 from (sub_zero u0).symm)
  have d2 : d^2=C 5 := by
    calc
      d^2=4*(u^2+u)+1 := by dsimp only [d]; ring
      _=C 5 := by rw [hu,map_ofNat]; ring
  have pOdd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hP : d^p=C chi*d := by
    calc
      d^p=d^(2*(p/2)+1) := congrArg (fun j : ℕ => d^j) (by omega)
      _=(d^2)^(p/2)*d := by rw [pow_succ,pow_mul]
      _=C chi*d := by rw [d2]; dsimp only [chi]; rw [map_pow]
  have hQ : d^p=C s*d := by
    have ht := rootFiveFrobenius hp hp5 u w hu hw
    by_cases hs : positive p
    · simpa only [d,s,if_pos hs,map_one,one_mul] using ht
    · simpa only [d,s,if_neg hs,map_neg,map_one,neg_one_mul] using ht
  have dm : d*d=C 5 := (pow_two d).symm.trans d2
  have he : C chi*C 5=C s*C 5 := by
    calc
      C chi*C 5=(C chi*d)*d := by rw [mul_assoc,dm]
      _=d^p*d := by rw [hP]
      _=(C s*d)*d := by rw [hQ]
      _=C s*C 5 := by rw [mul_assoc,dm]
  have hC : Function.Injective C := by
    intro a b h
    exact QuadraticAlgebra.algebraMap_injective
      (QuadraticAlgebra.algebraMap_injective (show g (f a)=g (f b) from h))
  have he0 : chi*5=s*5 := hC (by simpa only [map_mul] using he)
  have h5 : (5:K)≠0 := by
    intro h
    have h5d := (ZMod.natCast_eq_zero_iff 5 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0<5) h5d
    omega
  exact mul_right_cancel₀ h5 he0

#print axioms rootFiveFrobenius
#print axioms eulerFiveWithoutReciprocity
end WiderFibFiveCyclotomicV3Draft
