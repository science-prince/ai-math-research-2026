import Cubic590FullAnalytic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/- Exact extracted proofs (unchanged bodies) as auxiliary replays only.
   R2 source: lefttosolve2/open-math-agents, 90911ccf1ea6ca3b6e274ce5bb3db5267db3344e.
   R3 source: lefttosolve2/open-math-agents, f95665cffb41a1df7339fb7e8b39c790b3473124.
   Retain their authorship. This copies the official proposition but does not certify the missing finite gate. -/
namespace DeeperCubicKnown
theorem powDiv {a n : Nat} (hn : 0 < n) : a ∣ a^n := by
  have e := Nat.pow_dvd_pow a (show 1≤n from hn)
  rw [Nat.pow_one] at e
  exact e

theorem splitPrime {p x : Nat} (a : p.Prime)  (u : p ∣ x^2-1) :
    p ∣ x-1 ∨ p ∣ x+1 := by
  have calc1 : (x-1)*(x+1)=x^2-1 := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.pow_two]
    omega
  exact a.dvd_mul.mp (by rw [calc1];exact u)

theorem splitLeft {p q n t : Nat} (a : p.Prime) (h : q < p) (hq : 0<q)
    (hn : 1 < n) (eqn : p^n-p = q*t^2-q) :
    p ∣ t-1 ∨ p ∣ t+1 := by
  have e : p ∣ q*(t^2-1) := by
    rw [Nat.mul_sub,Nat.mul_one,←eqn]
    exact Nat.dvd_sub (powDiv (by omega)) (Nat.dvd_refl _)
  exact splitPrime a ((a.dvd_mul.mp e).resolve_left fun b =>
    Nat.not_le_of_lt h (Nat.le_of_dvd hq b))

theorem intSign {p t : Nat} (p1 : 1≤t) (g : p ∣ t-1 ∨ p ∣ t+1) :
    ∃ h e : Int, e*e=1 ∧ (t : Int)=p*h+e := by
  rcases g with ⟨u,e⟩ | ⟨u,e⟩
  · refine ⟨u,1,rfl,?_⟩
    have z : t = p*u+1 := by omega
    rw [z,Int.natCast_add,Int.natCast_mul]
    rfl
  · refine ⟨u,-1,by decide,?_⟩
    have z := congrArg (fun n : Nat => (n : Int)) e
    rw [Int.natCast_add,Int.natCast_mul] at z
    omega

theorem noSquareGap {p q a b : Nat} (d : q < p) (hq : 3 ≤ q) (ha : p ≤ a)
    (e : a*a = b*b+(p-q)) : False := by
  have l := Nat.mul_self_lt_mul_self_iff.mp (show b*b<a*a by omega)
  have u := Nat.mul_le_mul_right a (show b+1 ≤ a from l)
  have v := Nat.mul_le_mul_left b (show b ≤ a by omega)
  rw [Nat.add_mul,Nat.one_mul] at u
  omega

theorem noTwo {p q t : Nat} (hq : 3 ≤ q) (ht : q ≤ t)
    (eqn : p^2=q*t^2+(p-q)) (k : p ∣ t-1 ∨ p ∣ t+1) : False := by
  have b : p ≤ t+1 := by
    rcases k with k|k
    · have := Nat.le_of_dvd (show 0<t-1 by omega) k
      omega
    · exact Nat.le_of_dvd (by omega) k
  have u := Nat.mul_self_le_mul_self b
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at u
  have v := Nat.mul_le_mul_right (t*t) hq
  have w := Nat.mul_le_mul_left t ht
  have x := Nat.mul_le_mul_right t hq
  rw [Nat.mul_comm q] at x
  rw [Nat.pow_two,Nat.pow_two] at eqn
  omega

theorem identity (p q h e t : Int) (he : e*e=1) (ht : t=p*h+e) (hp : 0<p)
    (hw : p^3-p = q*t^2-q) : p*(p-q*h^2)=1+2*(e*q*h) := by
  apply Int.eq_of_mul_eq_mul_left (a:=p) (by omega)
  grind only

theorem sqIdentity (p q h e k : Int) (he : e*e=1) (hk : p*k=1+2*(e*q*h))
    (hu : k=p-q*h^2) : (p*k-1)*(p*k-1)=4*q*(p-k) := by
  rw [show p*k-1=2*(e*q*h) by omega]
  grind only

theorem small (p q k : Int) (hq : 0<q) (hp : q<p)
    (h : (p*k-1)*(p*k-1)=4*q*(p-k)) : -1 ≤ k ∧ k ≤ 1 := by
  by_cases pos : 2 ≤ k
  · have H := Int.mul_le_mul_of_nonneg_left pos (show 0≤p by omega)
    rw [Int.mul_comm p 2] at H
    have U := Int.mul_le_mul_of_nonneg_left (show 2*(p-k) ≤ p*k-1 by omega) (show 0≤2*q by omega)
    have V := Int.mul_lt_mul_of_pos_right (show 2*q < p*k-1 by omega) (show 0<p*k-1 by omega)
    rw [show 2*q*(2*(p-k))=4*q*(p-k) by grind only] at U
    omega
  · by_cases neg : k ≤ -2
    · have H := Int.mul_le_mul_of_nonneg_left neg (show 0≤p-2 by omega)
      rw [show (p-2)*k = p*k-2*k by grind only, show (p-2)*(-2)=4-2*p by grind only] at H
      have U := Int.mul_le_mul_of_nonneg_left (show 2*(p-k)-3 ≤ 1-p*k by omega) (show 0≤2*p+1 by omega)
      have V := Int.mul_le_mul_of_nonneg_right (show 2*p+1 ≤ 1-p*k by omega) (show 0≤1-p*k by omega)
      have W := Int.mul_le_mul_of_nonneg_right (show 4*q≤4*(p-1) by omega) (show 0≤p-k by omega)
      rw [show (1-p*k)*(1-p*k)=(p*k-1)*(p*k-1) by grind only] at V
      rw [show (2*p+1)*(2*(p-k)-3)=4*(p-1)*(p-k)-6*k-3 by grind only] at U
      omega
    · omega

theorem signs (p q h e t : Int) (he : e*e=1) (ht : t=p*h+e) (hp : q<p) (hq : 0<q)
    (hw : p^3-p = q*t^2-q) : p=4*q+1 ∨ p=4*q-1 := by
  have a := identity p q h e t he ht (by omega) hw
  have b := sqIdentity p q h e _ he a rfl
  have nz : p-q*h^2 ≠ 0 := by
    intro f
    rw [f, Int.mul_zero] at a
    omega
  have w := small p q _ hq hp b
  by_cases pos : p-q*h^2=1
  · rw [pos, Int.mul_one, Int.mul_comm (4*q)] at b
    have := Int.eq_of_mul_eq_mul_left (show p-1≠0 by omega) b
    omega
  · rw [show p-q*h^2 = -1 by omega] at b
    have u : (p+1)*(p+1)=(p+1)*(4*q) := by grind only
    have := Int.eq_of_mul_eq_mul_left (show p+1≠0 by omega) u
    omega
theorem divisor (q w : Int) (hq : 3≤q) (eqn : q*w=9) : q=3 ∨ q=9 := by
  have h : 0<w := by
    by_cases bad : w≤0
    · have H := Int.mul_le_mul_of_nonneg_left bad (show 0≤q by omega)
      rw [Int.mul_zero] at H
      omega
    · omega
  have H := Int.mul_le_mul_of_nonneg_right hq (show 0≤w by omega)
  have cases : w=1 ∨ w=2 ∨ w=3 := by omega
  rcases cases with a|a|a <;> rw [a, Int.mul_comm] at eqn <;> omega

theorem classify (p q h e t u : Int) (he : e*e=1) (ht : t=p*h+e) (hp : q<p)
    (hq : 3≤q) (div : t=q^2*u)
    (hw : p^3-p = q*t^2-q) : p=13 ∧ q=3 ∧ t^2=729 := by
  have S := signs p q h e t he ht hp (by omega) hw
  have B : ∃ s : Int, p=4*q+s ∧ s*s=1 := by
    rcases S with f|f
    · exact ⟨1,f,rfl⟩
    · exact ⟨-1,by omega,by decide⟩
  obtain ⟨s,ps,ss⟩ := B
  have v : q*(q^3*u^2-64*q-48*s)=9 := by
    apply Int.eq_of_mul_eq_mul_left (a:=q) (by omega)
    rw [ps,div] at hw
    clear S ht he hp ps div
    grind only
  have eq := divisor q _ hq v
  rcases eq with eq|eq
  case inr =>
    subst q
    have fs : s=1 ∨ s= -1 := by omega
    have g : 729*u^2 = 577+48*s := by grind only
    omega
  case inl =>
    clear ps
    subst q
    rcases S with f|f
    · have a : p=13 := by omega
      subst p
      exact ⟨rfl,rfl,by grind only⟩
    · have a : p=11 := by omega
      subst p
      rw [div] at hw
      have g : 81*u^2=441 := by grind only
      omega

theorem oddExp (p q h e : Int) (d : Nat) (he : e*e=1) (ht : q^(2+d)=p*h+e)
    (hp : q<p) (hq : 3≤q) (hw : p^3-p = q^((2+d)*2+1)-q) :
    p=13 ∧ q=3 ∧ (2+d)*2+1=7 := by
  rw [Int.pow_add, Int.pow_mul, Int.pow_one, Int.mul_comm] at hw
  have A := classify p q h e _ (q^d) he ht hp hq (Int.pow_add q 2 d) hw
  refine ⟨A.1,A.2.1,?_⟩
  have T := A.2.2
  rw [← Int.pow_mul, A.2.1, show (729:Int)=3^6 by decide] at T
  by_cases lt : (2+d)*2 < 6
  · have := Int.pow_lt_pow_of_lt (show 1<(3:Int) by decide) lt
    omega
  by_cases gt : 6 < (2+d)*2
  · have := Int.pow_lt_pow_of_lt (show 1<(3:Int) by decide) gt
    omega
  omega


theorem oddSq {p : Nat} (h : Odd p) : p^2%8=1 := by
  obtain ⟨s,u⟩ := h
  rw [Nat.pow_two, Nat.mul_mod]
  have e : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rcases e with e|e|e|e <;> rw [e] <;> decide

theorem evenResidue {p q s d : Nat} (op : Odd p) (oq : Odd q) (hp : q<p)
    (eqn : p^(2*s+1)=q^(2*d)+(p-q)) : q%8=1 := by
  have e (x j : Nat) (o : Odd x) : x^(2*j)%8=1 := by
    rw [Nat.pow_mul,Nat.pow_mod,oddSq o,Nat.one_pow]
  have f : p^(2*s+1)%8 = p%8 := by
    rw [Nat.pow_succ,Nat.mul_mod,e _ _ op,Nat.one_mul,Nat.mod_mod]
  have y := e _ d oq
  rw [eqn] at f
  omega


end DeeperCubicKnown

namespace DeeperExactCubicH1
open DeeperCubicKnown
def H1 : Prop :=
  ∀ q m : ℕ, q.Prime → Odd q → 14 ≤ m → Nat.Coprime 3 m → m%6 ≠ 1 →
    let p := Nat.nthRoot 3 (q^m)+1
    p.Prime → Odd p → q < p →
    (9 ≤ q → q^4 ≤ 4*p) →
    (∃ e k : ℤ, (e = 1 ∨ e = -1) ∧
      8*(p : ℤ)-8*e+4*q+3*e*q^2+4*q^3 = (q : ℤ)^4*k) →
    (∀ a b : ℕ, 0 < a → 0 < b → m = a*b+1 →
      p ≤ (q^a+1)^b.totient ∧ q^a*m < (a*q^a+1)*(3*b.totient)) →
    p^3 < q^m + p*q^(m/2) → p ∣ q^m+(p-q) →
    ¬ p^3 ≡ p-q [MOD q^(m/2)]

theorem local_test {p q n m : ℕ} (cp : p.Coprime q) (qp : q < p)
    (hn : 1 < n) (hq : 0 < q) :
    p^n = q^m+(p-q) ↔
    q^m < p^n ∧ p^n < q^m + p^(n/2)*q^(m/2) ∧
    p^(n/2) ∣ q^m+(p-q) ∧ p^n ≡ p-q [MOD q^(m/2)] := by
  have gap : p-q < p^(n/2)*q^(m/2) := by
    have a := Nat.le_self_pow (by omega : n/2 ≠ 0) p
    have b := Nat.le_mul_of_pos_right (p^(n/2)) (pow_pos hq (m/2))
    omega
  have pz : p^n ≡ 0 [MOD p^(n/2)] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  have qz : q^m ≡ 0 [MOD q^(m/2)] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  have add : q^m+(p-q) ≡ p-q [MOD q^(m/2)] := by
    simpa only [zero_add] using qz.add_right (p-q)
  constructor
  · intro e
    exact ⟨by omega,by omega,by rw [← e]; exact pow_dvd_pow _ (by omega),e.symm ▸ add⟩
  · rintro ⟨lo,hi,d,h⟩
    have both := (Nat.modEq_and_modEq_iff_modEq_mul
      ((cp.pow_left (n/2)).pow_right (m/2))).mp
      ⟨pz.trans (Nat.modEq_zero_iff_dvd.mpr d).symm,h.trans add.symm⟩
    rcases lt_trichotomy (p^n) (q^m+(p-q)) with lt|eq|gt
    · have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
        ((Nat.modEq_iff_dvd' lt.le).mp both)
      omega
    · exact eq
    · have le := Nat.le_of_dvd (Nat.sub_pos_of_lt gt)
        ((Nat.modEq_iff_dvd' gt.le).mp both.symm)
      omega


/-- Only the remaining certified numerical exclusion is assumed. This is
    the exact all-phase interface used by the 1,920 compiled finite lanes. -/
def FiniteGridClosed : Prop :=
  ∀ j p m : ℕ, j<8557458 → (25+24*j).Prime → (m%6=2 ∨ m%6=4) →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem exp_odd_excluded {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (oq : Odd q) (qp : q<p) (hm : 14≤m) (odd : m%2≠0)
    (eqn : p^3=q^m+(p-q)) : False := by
  have q3 : 3≤q := by
    have := hq.two_le
    obtain ⟨t,ht⟩ := oq
    omega
  let d := m/2
  have hd : 2≤d := by unfold d; omega
  have rm : m=2*d+1 := by unfold d; omega
  rw [rm] at eqn
  have u : q^(2*d+1)=q*(q^d)^2 := by
    rw [Nat.pow_succ,Nat.mul_comm 2,Nat.pow_mul,Nat.mul_comm]
  have eqn2 := eqn
  rw [u] at eqn2
  have g := splitLeft (n:=3) (t:=q^d) hp qp hq.pos (by decide) (by omega)
  have hpos : 1≤q^d := Nat.succ_le_of_lt (Nat.pow_pos hq.pos)
  obtain ⟨k,e,he,ht⟩ := intSign hpos g
  rw [Int.natCast_pow] at ht
  have em : (p : Int)^3-p=(q : Int)^(2*d+1)-q := by
    have r := congrArg (fun x : ℕ => (x : ℤ)) eqn
    rw [Int.natCast_pow,Int.natCast_add,Int.natCast_pow,
      Int.natCast_sub (show q≤p by omega)] at r
    omega
  obtain ⟨l,hld⟩ := Nat.exists_eq_add_of_le hd
  rw [hld] at ht em
  rw [Nat.mul_comm 2 (2+l)] at em
  obtain ⟨_,_,m7⟩ := oddExp p q k e l he ht (by omega) (by omega) em
  omega

theorem even_base_grid {p q m : ℕ} (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (even : m%2=0) (eqn : p^3=q^m+(p-q)) :
    ∃ j : ℕ, q=25+24*j := by
  have hm : m=2*(m/2) := by omega
  have eqn2 : p^(2*1+1)=q^(2*(m/2))+(p-q) := by rw [←hm]; exact eqn
  have q8 : q%8=1 := evenResidue op oq qp eqn2
  have qnot : ¬ 3∣q := by
    intro hd
    have v := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp hd
    omega
  have qcases : q%3=1 ∨ q%3=2 := by omega
  have sq3 : q^2%3=1 := by
    rw [Nat.pow_mod]
    rcases qcases with h|h <;> rw [h] <;> decide
  have pow3 : q^m%3=1 := by
    rw [hm,Nat.pow_mul,Nat.pow_mod,sq3,Nat.one_pow]
  have cube3 : p^3%3=p%3 := by
    nth_rw 1 [Nat.pow_mod]
    have v : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
    rcases v with h|h|h <;> rw [h] <;> decide
  have e := congrArg (fun n : ℕ => n%3) (show p^3+q=q^m+p by omega)
  change (p^3+q)%3=(q^m+p)%3 at e
  rw [Nat.add_mod (p^3) q 3,Nat.add_mod (q^m) p 3,cube3,pow3] at e
  have q3 : q%3=1 := by omega
  have q24 : q%24=1 := by omega
  exact ⟨q/24-1,by have := hq.two_le; omega⟩

theorem no_cubic_of_finite (finite : FiniteGridClosed) {p q m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (hm : 14≤m) (cop : Nat.Coprime 3 m) :
    p^3≠q^m+(p-q) := by
  intro eqn
  by_cases ev : m%2=0
  · obtain ⟨j,hj⟩ := even_base_grid hq op oq qp ev eqn
    have upper := Cubic590FullAnalytic.q_upper_even_590 p q m hp hq oq qp hm ev eqn
    have cut : j<8557458 := by omega
    have d : ¬ 3 ∣ m := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd).mp cop
    have classm : m%6=2 ∨ m%6=4 := by omega
    exact finite j p m cut (hj ▸ hq) classm (by rw [←hj]; omega)
  · exact exp_odd_excluded hp hq oq qp hm ev eqn

theorem exactH1_of_finite (finite : FiniteGridClosed) : H1 := by
  intro q m hq oq hm cop _ p hp op qp _ _ _ sz dp res
  have pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr qp.ne.symm
  have root : Nat.nthRoot 3 (q^m)<p := by dsimp [p]; omega
  have lo := (Nat.nthRoot_lt_iff (a:=q^m) (b:=p) (by decide : 3≠0)).mp root
  have e := (local_test pq qp (by decide : 1<3) hq.pos (m:=m)).mpr
    ⟨lo,by simpa using sz,by simpa using dp,res⟩
  exact no_cubic_of_finite finite hp hq op oq qp hm cop e

#print axioms exp_odd_excluded
#print axioms even_base_grid
#print axioms no_cubic_of_finite
#print axioms exactH1_of_finite
end DeeperExactCubicH1
