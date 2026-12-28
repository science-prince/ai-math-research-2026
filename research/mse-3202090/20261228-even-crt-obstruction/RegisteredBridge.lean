import Lean

namespace CubicRegisteredBridge

theorem modDvd (a b n : Nat) (h : a%n=b%n) : (n:Int)∣(a:Int)-b := by
  have ha := congrArg (fun x : Nat => (x:Int)) (Nat.mod_add_div a n)
  have hb := congrArg (fun x : Nat => (x:Int)) (Nat.mod_add_div b n)
  simp only [Int.natCast_add,Int.natCast_mul] at ha hb
  rw [h] at ha
  refine ⟨((a/n:Nat):Int)-((b/n:Nat):Int),?_⟩
  grind

theorem localImpliesEq (p q m : Nat) (qp : q<p) (hq : 0<q) (hpq : p.Coprime q)
    (lo : q^m<p^3) (hi : p^3<q^m+p*q^(m/2))
    (dp : p∣q^m+(p-q)) (dq : p^3%q^(m/2)=(p-q)%q^(m/2)) :
    p^3+q=q^m+p := by
  let n := q^(m/2)
  let delta := ((p^3:Nat):Int)-((q^m+(p-q):Nat):Int)
  have dp' : (p:Int)∣delta := by
    have a : p∣p^3 := ⟨p^2,by grind⟩
    exact Int.dvd_sub (Int.natCast_dvd_natCast.mpr a) (Int.natCast_dvd_natCast.mpr dp)
  have dq' : (n:Int)∣delta := by
    have d1 := modDvd (p^3) (p-q) n dq
    have d2 : n∣q^m := Nat.pow_dvd_pow q (by omega)
    have B := Int.dvd_sub d1 (Int.natCast_dvd_natCast.mpr d2)
    have e : delta=((p^3:Nat):Int)-((p-q:Nat):Int)-((q^m:Nat):Int) := by
      unfold delta
      rw [Int.natCast_add]
      grind
    rw [e]
    exact B
  have h0 := (hpq.pow_right (m/2)).mul_dvd_of_dvd_of_dvd
    (Int.ofNat_dvd_left.mp dp') (Int.ofNat_dvd_left.mp dq')
  have hpN : p≤p*n := by
    have z : 1≤n := Nat.pow_pos hq
    simpa using Nat.mul_le_mul_left p z
  have large : delta.natAbs<p*n := by unfold delta n at *; omega
  by_cases f : p^3+q=q^m+p
  · exact f
  have nz : delta≠0 := by
    intro e
    apply f
    unfold delta at e
    omega
  exact False.elim ((Nat.not_le_of_lt large) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) h0))

theorem classOfEven (m : Nat) (e : m%2=0) (h : ¬3∣m) : m%6=2∨m%6=4 := by
  have h3 : m%3≠0 := by
    intro z
    exact h (Nat.dvd_iff_mod_eq_zero.mpr z)
  omega

#print axioms modDvd
#print axioms localImpliesEq
#print axioms classOfEven

end CubicRegisteredBridge

namespace CubicEven

theorem cube_mod_three (a : Nat) : a^3%3 = a%3 := by
  rw [Nat.pow_mod]
  have ha : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  rcases ha with h|h|h <;> rw [h] <;> decide

theorem square_mod_three (a : Nat) (ha : a%3 ≠ 0) : a^2%3 = 1 := by
  rw [Nat.pow_mod]
  have h : a%3 = 1 ∨ a%3 = 2 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem oddSquare_mod_eight (a : Nat) (ha : a%2 = 1) : a^2%8 = 1 := by
  rw [Nat.pow_mod]
  have h8 : (a%8)%2 = 1 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 8)).trans ha
  have h : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem evenPower_mod_three (q s : Nat) (hq : q%3 ≠ 0) :
    q^(2*s)%3 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, square_mod_three q hq, Nat.one_pow]

theorem evenPower_mod_eight (q s : Nat) (hq : q%2 = 1) :
    q^(2*s)%8 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, oddSquare_mod_eight q hq, Nat.one_pow]

theorem oddCube_mod_eight (p : Nat) (hp : p%2 = 1) :
    p^3%8 = p%8 := by
  rw [show 3=2+1 by decide, Nat.pow_succ, Nat.mul_mod, oddSquare_mod_eight p hp]
  simp only [Nat.one_mul, Nat.mod_mod]

theorem even_requires_q_one_mod24 (p q s : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hqn : q%3 ≠ 0) (he : p^3+q = q^(2*s)+p) : q%24=1 := by
  have h3 := congrArg (· % 3) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), cube_mod_three, evenPower_mod_three q s hqn] at h3
  have a3 : q%3=1 := by omega
  have h8 := congrArg (· % 8) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), oddCube_mod_eight p hp, evenPower_mod_eight q s hq] at h8
  have a8 : q%8=1 := by omega
  rw [← Nat.mod_mod_of_dvd q (by decide : 3 ∣ 24)] at a3
  rw [← Nat.mod_mod_of_dvd q (by decide : 8 ∣ 24)] at a8
  omega

theorem even_requires_q_one_mod24_of_prime (p q s : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hprimediv : 3 ∣ q → q=3) (he : p^3+q = q^(2*s)+p) : q%24=1 := by
  have h8 := congrArg (· % 8) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), oddCube_mod_eight p hp, evenPower_mod_eight q s hq] at h8
  have a8 : q%8=1 := by omega
  have hqn : q%3 ≠ 0 := by
    intro hz
    have h := hprimediv (Nat.dvd_iff_mod_eq_zero.mpr hz)
    rw [h] at a8
    contradiction
  exact even_requires_q_one_mod24 p q s hp hq hqn he

theorem twoPower_not_zero_mod3 (d : Nat) :
    2^d%3=1 ∨ 2^d%3=2 := by
  induction d with
  | zero => exact Or.inl (by decide)
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h|h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h])

theorem fermat_shape_excluded (p q s d : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hprimediv : 3 ∣ q → q=3) (he : p^3+q=q^(2*s)+p) (shape : q=2^d+1) : False := by
  have h := even_requires_q_one_mod24_of_prime p q s hp hq hprimediv he
  have h3 := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 24)
  rw [h] at h3
  have a3 : q%3=1 := h3.symm
  rw [shape, Nat.add_mod] at a3
  rcases twoPower_not_zero_mod3 d with H|H <;> rw [H] at a3 <;> contradiction

#print axioms even_requires_q_one_mod24_of_prime
#print axioms fermat_shape_excluded

end CubicEven
namespace OddCubic

theorem identity (p q h e t : Int) (he : e*e=1) (ht : t=p*h+e) (hp : 0<p)
    (hw : p^3-p = q*t^2-q) : p*(p-q*h^2)=1+2*(e*q*h) := by
  apply Int.eq_of_mul_eq_mul_left (a:=p) (by omega)
  grind

theorem sqIdentity (p q h e k : Int) (he : e*e=1) (hk : p*k=1+2*(e*q*h))
    (hu : k=p-q*h^2) : (p*k-1)*(p*k-1)=4*q*(p-k) := by
  rw [show p*k-1=2*(e*q*h) by omega]
  grind

theorem small (p q k : Int) (hq : 0<q) (hp : q<p)
    (h : (p*k-1)*(p*k-1)=4*q*(p-k)) : -1 ≤ k ∧ k ≤ 1 := by
  by_cases pos : 2 ≤ k
  · have H := Int.mul_le_mul_of_nonneg_left pos (show 0≤p by omega)
    rw [Int.mul_comm p 2] at H
    have U := Int.mul_le_mul_of_nonneg_left (show 2*(p-k) ≤ p*k-1 by omega) (show 0≤2*q by omega)
    have V := Int.mul_lt_mul_of_pos_right (show 2*q < p*k-1 by omega) (show 0<p*k-1 by omega)
    rw [show 2*q*(2*(p-k))=4*q*(p-k) by grind] at U
    omega
  · by_cases neg : k ≤ -2
    · have H := Int.mul_le_mul_of_nonneg_left neg (show 0≤p-2 by omega)
      rw [show (p-2)*k = p*k-2*k by grind, show (p-2)*(-2)=4-2*p by grind] at H
      have U := Int.mul_le_mul_of_nonneg_left (show 2*(p-k)-3 ≤ 1-p*k by omega) (show 0≤2*p+1 by omega)
      have V := Int.mul_le_mul_of_nonneg_right (show 2*p+1 ≤ 1-p*k by omega) (show 0≤1-p*k by omega)
      have W := Int.mul_le_mul_of_nonneg_right (show 4*q≤4*(p-1) by omega) (show 0≤p-k by omega)
      rw [show (1-p*k)*(1-p*k)=(p*k-1)*(p*k-1) by grind] at V
      rw [show (2*p+1)*(2*(p-k)-3)=4*(p-1)*(p-k)-6*k-3 by grind] at U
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
    have u : (p+1)*(p+1)=(p+1)*(4*q) := by grind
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
    grind
  have eq := divisor q _ hq v
  rcases eq with eq|eq
  case inr =>
    subst q
    have fs : s=1 ∨ s= -1 := by omega
    have g : 729*u^2 = 577+48*s := by grind
    omega
  case inl =>
    clear ps
    subst q
    rcases S with f|f
    · have a : p=13 := by omega
      subst p
      exact ⟨rfl,rfl,by grind⟩
    · have a : p=11 := by omega
      subst p
      rw [div] at hw
      have g : 81*u^2=441 := by grind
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
end OddCubic

namespace CubicOddExact

theorem only_seven (p q : Int) (m : Nat) (hq : 3≤q) (hqp : q<p)
    (hnot : ¬p∣q) (hprime : ∀ a b : Int, p∣a*b → p∣a ∨ p∣b)
    (hm : m%2=1) (hm5 : 5≤m) (eq : p^3-p = q^m-q) :
    p=13 ∧ q=3 ∧ m=7 := by
  let d := m/2-2
  have hd : m=(2+d)*2+1 := by unfold d; omega
  let t := q^(2+d)
  have te : p^3-p=q*t^2-q := by
    rw [hd,Int.pow_add,Int.pow_mul,Int.pow_one,Int.mul_comm] at eq
    exact eq
  have v : q*((t-1)*(t+1))=p*(p^2-1) := by grind
  have pv : p ∣ q*((t-1)*(t+1)) := ⟨p^2-1,v⟩
  have pp := (hprime q ((t-1)*(t+1)) pv).resolve_left hnot
  rcases hprime (t-1) (t+1) pp with ⟨h,hh⟩ | ⟨h,hh⟩
  · have e : t=p*h+1 := by omega
    rw [hd]
    exact OddCubic.oddExp p q h 1 d (by decide) e hqp hq (hd ▸ eq)
  · have e : t=p*h+(-1) := by omega
    rw [hd]
    exact OddCubic.oddExp p q h (-1) d (by decide) e hqp hq (hd ▸ eq)
#print axioms only_seven
end CubicOddExact

namespace CubicRegisteredBridge

theorem remainingExactCases (p q m : Nat) (q3 : 3≤q) (qp : q<p)
    (hm : 14≤m) (m3 : ¬3∣m) (pOdd : p%2=1) (qOdd : q%2=1)
    (pC : p.Coprime q) (q3Prime : 3∣q → q=3)
    (primeP : ∀ a b : Int, (p:Int)∣a*b → (p:Int)∣a ∨ (p:Int)∣b)
    (hFinite : m≤110 → (m%6=2∨m%6=4) → p^3+q≠q^m+p)
    (lo : q^m<p^3) (hi : p^3<q^m+p*q^(m/2)) (dp : p∣q^m+(p-q))
    (dq : p^3%q^(m/2)=(p-q)%q^(m/2)) :
    110<m ∧ (m%6=2∨m%6=4) ∧ q%24=1 ∧ p^3+q=q^m+p := by
  have eq := localImpliesEq p q m qp (by omega) pC lo hi dp dq
  have even : m%2=0 := by
    by_cases odd : m%2=1
    · have notD : ¬(p:Int)∣(q:Int) := by
        intro hd
        have l := Nat.le_of_dvd (show 0<q by omega) (Int.natCast_dvd_natCast.mp hd)
        omega
      have eqI : (p:Int)^3-p=(q:Int)^m-q := by
        have E := congrArg (fun n : Nat => (n:Int)) eq
        simp only [Int.natCast_add,Int.natCast_pow] at E
        omega
      have H := CubicOddExact.only_seven (p:Int) (q:Int) m (by omega) (by omega)
        notD primeP odd (by omega) eqI
      omega
    · omega
  have res := classOfEven m even m3
  have ml : 110<m := by
    by_cases h : m≤110
    · exact False.elim (hFinite h res eq)
    · omega
  have E : p^3+q=q^(2*(m/2))+p := by
    have M : m=2*(m/2) := by omega
    exact eq.trans (congrArg (fun k=>q^k+p) M)
  exact ⟨ml,res,CubicEven.even_requires_q_one_mod24_of_prime p q (m/2) pOdd qOdd q3Prime E,eq⟩

#print axioms remainingExactCases

end CubicRegisteredBridge
