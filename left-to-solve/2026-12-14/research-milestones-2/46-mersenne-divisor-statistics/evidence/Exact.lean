import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
notation "ℕ" => Nat
def Odd (a : Nat) := ∃ k, a = 2 * k + 1
namespace Nat
def Prime (p : Nat) := 1 < p ∧ ∀ n, n∣p → n=1 ∨ n=p
theorem Prime.pos {p : Nat} (a : p.Prime) : 0<p := by have := a.1; omega
theorem Prime.one_lt {p : Nat} (a : p.Prime) : 1<p := a.1
theorem Prime.dvd_mul {p a b : Nat} (h : Prime p) : p ∣ a*b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro e
    rcases h.2 _ (gcd_dvd_left p a) with u | u
    · exact .inr ((coprime_iff_gcd_eq_one.mpr u).dvd_of_dvd_mul_left e)
    · exact .inl (u ▸ gcd_dvd_right p a)
  · rintro (e|e)
    · exact Nat.dvd_mul_right_of_dvd e b
    · exact Nat.dvd_mul_left_of_dvd e a
theorem Prime.dvd_of_dvd_pow {p m n : Nat} (a : p.Prime) (h : p ∣ m ^ n) : p ∣ m := by
  induction n with
  | zero =>
    rw [Nat.pow_zero] at h
    have := Nat.le_of_dvd (show 0<1 by decide) h
    have := a.one_lt
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    exact (a.dvd_mul.mp h).elim ih id
theorem Prime.eq_one_or_self_of_dvd {p : ℕ} (pp : p.Prime) (m : ℕ) (hm : m ∣ p) :
    m = 1 ∨ m = p := pp.2 m hm
theorem exists_prime_and_dvd {n : ℕ} (hn : n ≠ 1) : ∃ p, Prime p ∧ p ∣ n := by
  have two : Prime 2 := by
    refine ⟨by decide,?_⟩
    intro u d
    have := Nat.le_of_dvd (by decide) d
    have := Nat.pos_of_dvd_of_pos d (by decide)
    omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n; exact ⟨2,two,Nat.dvd_zero _⟩
    by_cases h : n.Prime
    · exact ⟨n,h,Nat.dvd_refl _⟩
    apply Classical.byContradiction; intro no; apply h; refine ⟨by omega,?_⟩
    intro u d
    by_cases u1 : u=1
    · exact .inl u1
    have := Nat.le_of_dvd (show 0<n by omega) d
    by_cases e : n=u
    · exact .inr e.symm
    obtain ⟨p,pp,hp⟩ := ih u (by omega) u1
    exact False.elim (no ⟨p,pp,Nat.dvd_trans hp d⟩)
end Nat

def OMA.R_mo_111422_R1.H2 : Prop :=
  ∀ p : ℕ, p.Prime → 200000 < p → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ (2 ^ p - 1).Prime →
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p - 1 ∧ ¬ p ^ 2 ∣ q - 1



/-!
# MO 111422 R1.H2: a quadratic moment and a concentration gap

Source: https://mathoverflow.net/questions/111422, in particular Gjergji
Zaimi's local obstruction, and @timehub-uk's R1 reduction.

Write M = 2^p - 1, T = number of positive divisors, G = number that
are 1 mod p², and E = sum of (d-1)² over the divisors d. The two
proposed tasks refer only to divisor statistics, not to prime witnesses.
They are proved jointly equivalent to the exact target, which stays open.

Every failure of the residue condition has a second exceptional prime.
A repeated exceptional prime bounds G/T by 1/3. Three distinct simple
ones give disjoint Boolean cubes with at most three hits per eight.
With just two, both simple, G/T = 1/2 and E cannot vanish mod p³:
the two nonzero first-order slopes are opposites and their squares
add, while the complementary divisor count is prime to p. Thus the
small-count branch has just a quadratic nonvanishing test; in the
larger branch one needs a quantitative bound only when E vanishes.
-/

namespace OMA.R_mo_111422_R1_H2_R1

/-- For at most five positive divisors, the quadratic sum has
insufficient p-adic divisibility. -/
def H1 : Prop :=
  ∀ p : Nat, p.Prime → 200000<p → p^2∣2^(p-1)-1 → ¬(2^p-1).Prime →
    let m := 2^p-1
    let D := (List.range (m+1)).filter (fun x => decide (x∣m))
    D.length ≤ 5 → ¬p^3∣(D.map (fun x => (x-1)^2)).sum

/-- With more divisors, vanishing mod p³ forces a strong upper
bound on the proportion in the identity class mod p². -/
def H2 : Prop :=
  ∀ p : Nat, p.Prime → 200000<p → p^2∣2^(p-1)-1 → ¬(2^p-1).Prime →
    let m := 2^p-1
    let D := (List.range (m+1)).filter (fun x => decide (x∣m))
    6 ≤ D.length → p^3∣(D.map (fun x => (x-1)^2)).sum →
      8*(D.map (fun x => if p^2∣x-1 then 1 else 0)).sum ≤ 3*D.length



theorem minimal {F : Nat → Prop} (m : Nat) (fm : F m) :
    ∃ r : Nat, r≤m ∧ F r ∧ ∀ k, F k → r≤k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∀ k, F k → m≤k
    · exact ⟨m,Nat.le_refl _,fm,h⟩
    · apply Classical.byContradiction
      intro no
      apply h
      intro k fk
      by_cases rel : m≤k
      · exact rel
      obtain ⟨r,e,f,g⟩ := ih k (by omega) fk
      exact (no ⟨r,by omega,f,g⟩).elim


theorem eqSub {a b p : Nat} (h : b≤a) : a%p=b%p ↔ p∣a-b := by
  rw [←Int.natCast_dvd_natCast,Int.natCast_sub h,Int.dvd_iff_emod_eq_zero,
    ←Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.natCast_emod,←Int.natCast_emod,
    Int.natCast_inj]

theorem modCancel {a b x p : Nat} (hp : p.Prime) (nx : ¬p∣x)
    (eq : a*x%p=b*x%p) : a%p=b%p := by
  have one {i j : Nat} (h : j≤i) (e : i*x%p=j*x%p) : i%p=j%p := by
    rw [eqSub (Nat.mul_le_mul_right _ h),←Nat.sub_mul] at e
    exact (eqSub h).mpr ((hp.dvd_mul.mp e).resolve_right nx)
  by_cases h : b≤a
  · exact one h eq
  · exact (one (by omega) eq.symm).symm

theorem fermat {p x : Nat} (hp : p.Prime) (nx : ¬p∣x) :
    x^(p-1)%p=1 := by
  let f := fun i : Nat => i*x%p
  let L := List.range' 1 (p-1)
  have rg (a) : a∈L ↔ 1≤a ∧ a<p := by
    rw [List.mem_range']
    constructor
    · rintro ⟨i,hi,hi'⟩
      omega
    · intro ea
      exact ⟨a-1,by omega,by omega⟩
  have small {i} (hi : i∈L) : ¬p∣i := by
    intro d
    have := (rg i).mp hi
    have := Nat.le_of_dvd (by omega) d
    omega
  have sub : L.map f ⊆ L := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have nz : i*x%p≠0 := fun u => (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero u)).elim (small hi) nx
    exact (rg _).mpr ⟨Nat.pos_of_ne_zero nz,Nat.mod_lt _ hp.pos⟩
  have nd : L.Nodup := List.nodup_range'
  have nd2 : (L.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb n e
    have t : a%p=b%p := modCancel hp nx e
    rw [Nat.mod_eq_of_lt ((rg a).mp ha).2,Nat.mod_eq_of_lt ((rg b).mp hb).2] at t
    exact n t
  have per : (L.map f).Perm L := by
    apply (List.perm_ext_iff_of_nodup nd2 nd).mpr
    intro a
    refine ⟨fun h => sub h,?_⟩
    intro ha
    apply Classical.byContradiction
    intro hb
    have n := List.nodup_cons.mpr ⟨hb,nd2⟩
    have u := n.length_le_of_subset (show a::L.map f ⊆ L by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact ha
      · exact sub h)
    rw [List.length_cons,List.length_map] at u
    omega
  have prod {s t : List Nat} (u : s.Perm t) : s.prod=t.prod := by
    induction u with
    | nil => rfl
    | cons _ _ ih => rw [List.prod_cons,List.prod_cons,ih]
    | swap => rw [List.prod_cons,List.prod_cons,List.prod_cons,List.prod_cons,Nat.mul_left_comm]
    | trans _ _ ih jh => exact ih.trans jh
  have mapProd (l : List Nat) : (l.map f).prod%p = x^l.length*l.prod%p := by
    induction l with
    | nil => rw [List.map_nil,List.prod_nil,List.length_nil,Nat.pow_zero,Nat.mul_one]
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,List.prod_cons,Nat.pow_succ]
      change (a*x%p)*_%p=_
      rw [Nat.mod_mul_mod,Nat.mul_mod,ih,Nat.mul_mod_mod,Nat.mod_mul_mod]
      congr 1
      grind only
  have clean (l : List Nat) (d : l ⊆ L) : ¬p∣l.prod := by
    induction l with
    | nil =>
      rw [List.prod_nil]
      intro h
      have := Nat.le_of_dvd (by decide) h
      have := hp.one_lt
      omega
    | cons a l ih =>
      intro h
      rw [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with da|dl
      · exact small (d (List.mem_cons.mpr (.inl rfl))) da
      · exact ih (fun _ hh => d (List.mem_cons.mpr (.inr hh))) dl
  have u := mapProd L
  rw [prod per,show L.length=p-1 from List.length_range'] at u
  have t := modCancel hp (clean L (fun _ v => v))
    (show x^(p-1)*L.prod%p=1*L.prod%p by rw [Nat.one_mul,u])
  rw [Nat.mod_eq_of_lt hp.one_lt] at t
  exact t


theorem fermatSub {p x : Nat} (hp : p.Prime) (nx : ¬p∣x) (xp : 1≤x) :
    p∣x^(p-1)-1 := by
  apply (eqSub (Nat.pow_pos xp)).mp
  rw [fermat hp nx,Nat.mod_eq_of_lt hp.one_lt]



theorem periodPrime {a x k : Nat} (ha : a.Prime) (hk : k.Prime) (xp : 1≤x)
    (new : ¬ a∣x-1) (old : a∣x^k-1) : k ∣ a-1 := by
  have nx : ¬a∣x := by
    intro d
    have u := Nat.pow_dvd_pow x (show 1≤k by have := hk.one_lt;omega)
    rw [Nat.pow_one] at u
    have := Nat.le_of_dvd (by decide)
      ((Nat.dvd_sub_iff_right (Nat.pow_pos xp) (Nat.dvd_trans d u)).mp old)
    have := ha.one_lt
    omega
  obtain ⟨i,_,⟨ip,di⟩,first⟩ := minimal (F:=fun j => 0<j ∧ a∣x^j-1) k ⟨hk.pos,old⟩
  have period (n : Nat) (dn : a∣x^n-1) : i∣n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases z : n=0
      · rw [z];exact Nat.dvd_zero _
      have lb := first n ⟨by omega,dn⟩
      have yr : 1≤x^(n-i) := Nat.pow_pos xp
      have g := Nat.dvd_mul_right_of_dvd di (x^(n-i))
      rw [Nat.sub_mul,←Nat.pow_add,Nat.add_sub_of_le lb,Nat.one_mul] at g
      have yx : x^(n-i)≤x^n := Nat.pow_le_pow_right xp (Nat.sub_le ..)
      have f := Nat.dvd_sub dn g
      rw [show x^n-1-(x^n-x^(n-i))=x^(n-i)-1 by omega] at f
      have j := Nat.dvd_add (Nat.dvd_refl i) (ih (n-i) (by omega) f)
      rwa [Nat.add_sub_of_le lb] at j
  rcases hk.eq_one_or_self_of_dvd i (period k old) with ei|ei
  · rw [ei,Nat.pow_one] at di
    exact (new di).elim
  · rw [←ei]; exact period _ (fermatSub ha nx xp)



theorem extract {r n : Nat} (hr : 1<r) (hn : 0<n) :
    ∃ e d : Nat, n=r^e*d ∧ ¬r∣d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : r∣n
    · obtain ⟨m,rfl⟩ := v
      have hm : 0<m := by
        by_cases u : m=0
        · rw [u,Nat.mul_zero] at hn
          omega
        omega
      obtain ⟨e,d,h,g⟩ := ih m
        (by have := Nat.mul_lt_mul_of_pos_right hr hm; rw [Nat.one_mul] at this;exact this) hm
      exact ⟨e+1,d,by rw [h,Nat.pow_succ,Nat.mul_comm (r^e) r,Nat.mul_assoc],g⟩
    · exact ⟨0,n,by rw [Nat.pow_zero,Nat.one_mul],v⟩

theorem allFactorsOne (m d : Nat) (dp : 0<d)
    (g : ∀ a : Nat, a.Prime → a∣d → m∣a-1) : m∣d-1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases e : d=1
    · rw [e]; exact Nat.dvd_zero _
    obtain ⟨a,pa,da⟩ := Nat.exists_prime_and_dvd e
    have ma := g a pa da
    obtain ⟨s,rfl⟩ := da
    have sp : 0<s := by
      by_cases u : s=0
      · rw [u,Nat.mul_zero] at dp
        omega
      omega
    have ds := ih s (by
      have := Nat.mul_lt_mul_of_pos_right pa.one_lt sp
      rw [Nat.one_mul] at this
      exact this) sp (fun i pi di => g i pi (Nat.dvd_mul_left_of_dvd di a))
    have u := Nat.dvd_add (Nat.dvd_mul_right_of_dvd ma s) ds
    rw [Nat.sub_mul,Nat.one_mul,show a*s-s+(s-1)=a*s-1 by
      have := Nat.mul_le_mul_right s (show 1≤a by have := pa.one_lt;omega)
      rw [Nat.one_mul] at this
      omega] at u
    exact u



theorem shifted {p n a : Nat} (hp : p.Prime)
    (n0 : 0<n) (w : n=2^p-1) (da : a∣n) : p∣a-1 := by
  apply allFactorsOne _ _ (Nat.pos_of_dvd_of_pos da n0)
  intro q hq d
  have no : ¬ q∣2-1 := by
    intro y;have := Nat.le_of_dvd (by decide) y;have := hq.one_lt;omega
  exact periodPrime hq hp (by decide) no (w ▸ Nat.dvd_trans d da)

theorem posN {p : Nat} (hp : 1<p) : 0<2^p-1 := by
  have := Nat.le_self_pow (show p≠0 by omega) 2
  omega

theorem wieferich {p : Nat} (hp : p.Prime) (w : p^2∣2^(p-1)-1) :
    p^2∣2^p-1-1 := by
  have := hp.one_lt
  have low : 0<2^(p-1) := Nat.pow_pos (by decide)
  have g := Nat.dvd_mul_right_of_dvd w 2
  rw [show 2^p-1-1=(2^(p-1)-1)*2 by
    rw [Nat.sub_mul,Nat.one_mul,←Nat.pow_succ,show (p-1).succ=p by omega];omega]
  exact g

theorem complement {a b m : Nat} (ap : 1≤a) (bp : 1≤b) (d : m∣a*b-1) :
    m∣a-1 ↔ m∣b-1 := by
  have u {x y : Nat} (xp : 1≤x) (yp : 1≤y) (dx : m∣x-1) (g : m∣x*y-1) :
      m∣y-1 := by
    have w := Nat.dvd_sub g (Nat.dvd_mul_right_of_dvd dx y)
    have xy := Nat.mul_le_mul_right y xp
    rw [Nat.one_mul] at xy
    rw [Nat.sub_mul,Nat.one_mul,show x*y-1-(x*y-y)=y-1 by omega] at w
    exact w
  exact ⟨fun h => u ap bp h d,fun h => u bp ap h (by rw [Nat.mul_comm];exact d)⟩


theorem residuePow {p q k : Nat} (hp : p.Prime) (hq : 1≤q)
    (pq : p∣q-1) (bad : ¬p^2∣q-1) (cap : 0<k) (kp : k<p) :
    ¬p^2∣q^k-1 := by
  obtain ⟨c,cc⟩ := pq
  have eq : q=1+p*c := by omega
  have g (n : Nat) : ∃ t : Nat, q^n=1+p*(n*c)+p^2*t := by
    induction n with
    | zero => exact ⟨0,by rw [Nat.pow_zero];grind only⟩
    | succ n ih =>
      obtain ⟨t,et⟩ := ih
      refine ⟨t+n*c*c+p*t*c,?_⟩
      rw [Nat.pow_succ,et,eq]
      grind only
  obtain ⟨t,h⟩ := g k
  rw [h,Nat.add_assoc 1,Nat.add_sub_cancel_left,Nat.dvd_add_left (Nat.dvd_mul_right _ _),
    Nat.pow_two]
  intro f
  rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos f) with d|d
  · have := Nat.le_of_dvd cap d;omega
  · apply bad;rw [cc,Nat.pow_two];exact Nat.mul_dvd_mul_left _ d

theorem seek {p m a : Nat} (ap : 0<a) (am : a∣m) (bad : ¬p^2∣a-1) :
    ∃ q : Nat, q.Prime ∧ q∣a ∧ q∣m ∧ ¬p^2∣q-1 := by
  apply Classical.byContradiction
  intro x
  apply bad
  apply allFactorsOne _ _ ap
  exact fun q g d => Classical.byContradiction fun y => x ⟨q,g,d,Nat.dvd_trans d am,y⟩

theorem companion {p q : Nat} (hp : p.Prime) (w : p^2∣2^(p-1)-1)
    (hq : q.Prime) (dq : q∣2^p-1) (bad : ¬p^2∣q-1) :
    ∃ r : Nat, r.Prime ∧ r≠q ∧ r*q∣2^p-1 ∧ ¬p^2∣r-1 := by
  have n0 := posN hp.one_lt
  have ps := shifted hp n0 rfl dq
  obtain ⟨e,a,h,na⟩ := extract hq.one_lt n0
  have ep : 0<e := by
    by_cases t : e=0
    · rw [h,t,Nat.pow_zero,Nat.one_mul] at dq
      exact (na dq).elim
    omega
  have ap : 0<a := by
    by_cases t : a=0
    · rw [t,Nat.mul_zero] at h;omega
    omega
  have ek : e<p := by
    have z := Nat.pow_le_pow_left (show 2≤q from hq.one_lt) e
    have g := Nat.mul_le_mul_left (q^e) ap
    rw [Nat.mul_one] at g
    by_cases f : p≤e
    · have := Nat.pow_le_pow_right (by decide : 0<2) f;omega
    omega
  have dm := wieferich hp w
  rw [h] at dm
  have ba := mt (complement (Nat.pow_pos hq.pos) ap dm).mpr (residuePow hp hq.pos ps bad ep ek)
  have da : a∣2^p-1 := by rw [h];exact Nat.dvd_mul_left _ _
  obtain ⟨r,pr,ra,_,br⟩ := seek ap da ba
  have qe := Nat.pow_dvd_pow q (show 1≤e from ep)
  rw [Nat.pow_one] at qe
  refine ⟨r,pr,fun e => na (e ▸ ra),?_,br⟩
  rw [h,Nat.mul_comm r q]
  exact Nat.mul_dvd_mul qe ra

theorem smallPair {p : Nat} (hp : p.Prime) (w : p^2∣2^(p-1)-1) :
    (∃ q : Nat, q.Prime ∧ q∣2^p-1 ∧ ¬p^2∣q-1) ↔
    (∃ q r : Nat, q.Prime ∧ r.Prime ∧ q<r ∧ q^2<2^p-1 ∧ q*r∣2^p-1 ∧
      ¬p^2∣q-1 ∧ ¬p^2∣r-1) := by
  have g {a b : Nat} (pa : a.Prime) (ab : a<b) (d : a*b∣2^p-1) : a^2<2^p-1 := by
    rw [Nat.pow_two]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ab pa.pos)
      (Nat.le_of_dvd (posN hp.one_lt) d)
  constructor
  · rintro ⟨q,hq,dq,bq⟩
    obtain ⟨r,hr,ne,f,br⟩ := companion hp w hq dq bq
    by_cases lt : r<q
    · exact ⟨r,q,hr,hq,lt,g hr lt f,f,br,bq⟩
    · rw [Nat.mul_comm r q] at f
      exact ⟨q,r,hq,hr,by omega,g hq (by omega) f,f,bq,br⟩
  · rintro ⟨q,r,hq,_,_,_,f,bq,_⟩
    exact ⟨q,hq,Nat.dvd_trans (Nat.dvd_mul_right _ _) f,bq⟩
theorem noMarch {p q x k : Nat} (hp : p.Prime) (hq : q.Prime)
    (qM : q∣2^p-1) (bad : ¬p^2∣q-1) (xp : 1≤x)
    (gx : p^2∣x-1) (k0 : 0<k) (kp : k<p) : ¬p^2∣x*q^k-1 := by
  intro g
  exact residuePow hp hq.pos (shifted hp (posN hp.one_lt) rfl qM) bad k0 kp
    ((complement xp (Nat.pow_pos hq.pos) g).mp gx)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem exactSplit : H1 ∧ H2 ↔ OMA.R_mo_111422_R1.H2 := by
  let divs (n : Nat) := (List.range (n+1)).filter (fun a => decide (a∣n))
  let sumD (n : Nat) (f : Nat → Nat) := ((divs n).map f).sum
  let tau (n : Nat) := (divs n).length
  let chi (p x : Nat) := if p^2∣x-1 then 1 else 0
  let good (p n : Nat) := sumD n (chi p)
  let bad (p q : Nat) := q.Prime ∧ q∣2^p-1 ∧ ¬p^2∣q-1
  let energy (n : Nat) := sumD n (fun x => (x-1)^2)
  have divsEq (n : Nat) : divs n=(List.range (n+1)).filter (fun x => decide (x∣n)) := rfl
  have chiEq (p x : Nat) : chi p x=(if p^2∣x-1 then 1 else 0) := rfl
  have goodEq (p n : Nat) : good p n=sumD n (chi p) := rfl
  have energyEq (n : Nat) : energy n=sumD n (fun x => (x-1)^2) := rfl
  have divMem {n a : Nat} (hn : 0<n) : a∈divs n ↔ a∣n := by
    rw [divsEq,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h),h⟩⟩

  have divNd (n : Nat) : (divs n).Nodup := List.Pairwise.filter _ List.nodup_range

  have sumPerm {l t : List Nat} (u : l.Perm t) : l.sum=t.sum := by
    induction u with
    | nil => rfl
    | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
    | swap => rw [List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons,Nat.add_left_comm]
    | trans _ _ ih jh => exact ih.trans jh

  have sumAdd (n : Nat) (f g : Nat → Nat) :
      sumD n (fun a => f a+g a)=sumD n f+sumD n g := by
    unfold sumD
    generalize divs n = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
      omega

  have sumBound {n c : Nat} (f : Nat → Nat) (u : ∀ a, a∈divs n → f a≤c) :
      sumD n f ≤ c*tau n := by
    unfold sumD tau
    generalize divs n = l at *
    induction l with
    | nil => rw [List.length_nil,Nat.mul_zero]; exact Nat.le_refl _
    | cons a l ih =>
      have := ih (fun x h => u x (List.mem_cons.mpr (.inr h)))
      have := u a (List.mem_cons.mpr (.inl rfl))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega

  have sumConst {n c : Nat} (f : Nat → Nat) (u : ∀ a, a∈divs n → f a=c) :
      sumD n f = c*tau n := by
    unfold sumD tau
    generalize divs n = l at *
    induction l with
    | nil => rw [List.length_nil,Nat.mul_zero]; rfl
    | cons a l ih =>
      have := ih (fun x h => u x (List.mem_cons.mpr (.inr h)))
      have := u a (List.mem_cons.mpr (.inl rfl))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega

  have cop {a q : Nat} (hq : q.Prime) (z : ¬q∣a) : a.Coprime q := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right a q) with h|h
    · exact h
    · exact (z (h ▸ Nat.gcd_dvd_left a q)).elim

  have splitPower {q d : Nat} (hq : q.Prime) (dp : 0<d) (nd : ¬q∣d)
      (e : Nat) :
      (divs (q^(e+1)*d)).Perm (divs d ++ (divs (q^e*d)).map (fun a => a*q)) := by
    have m0 := Nat.mul_pos (Nat.pow_pos (n:=e) hq.pos) dp
    rw [Nat.pow_succ,Nat.mul_right_comm]
    have t0 := Nat.mul_pos m0 hq.pos
    have nd2 : ((divs (q^e*d)).map (fun a => a*q)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (divNd (q^e*d))
      exact fun h e => h (Nat.eq_of_mul_eq_mul_right hq.pos e)
    have ds : ∀ a∈divs d, ∀ b∈(divs (q^e*d)).map (fun a => a*q), a≠b := by
      intro a ha b hb eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
      rw [eq] at ha
      exact nd (Nat.dvd_trans (Nat.dvd_mul_left _ _) ((divMem dp).mp ha))
    apply (List.perm_ext_iff_of_nodup (divNd _) (List.nodup_append.mpr ⟨divNd _,nd2,ds⟩)).mpr
    intro a
    rw [divMem t0,List.mem_append,divMem dp,List.mem_map]
    constructor
    · intro h
      by_cases u : q∣a
      · obtain ⟨x,rfl⟩ := u
        rw [Nat.mul_comm q x] at h
        exact .inr ⟨x,(divMem m0).mpr ((Nat.mul_dvd_mul_iff_right hq.pos).mp h),Nat.mul_comm _ _⟩
      · have ne := (cop hq u).dvd_of_dvd_mul_right h
        exact .inl (((cop hq u).pow_right e).dvd_of_dvd_mul_left ne)
    · rintro (dd | ⟨x,hx,rfl⟩)
      · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd dd _) _
      · exact Nat.mul_dvd_mul ((divMem m0).mp hx) (Nat.dvd_refl _)

  have sumPower {q d : Nat} (hq : q.Prime) (dp : 0<d) (nd : ¬q∣d)
      (e : Nat) (f : Nat → Nat) :
      sumD (q^(e+1)*d) f = sumD d f + sumD (q^e*d) (fun a => f (a*q)) := by
    unfold sumD
    rw [sumPerm ((splitPower hq dp nd e).map f),List.map_append,List.sum_append,List.map_map]
    rfl

  have sumPrime {q d : Nat} (hq : q.Prime) (dp : 0<d) (nd : ¬q∣d)
      (f : Nat → Nat) :
      sumD (q*d) f = sumD d (fun a => f a+f (a*q)) := by
    have e := sumPower hq dp nd 0 f
    rw [Nat.pow_one,Nat.pow_zero,Nat.one_mul] at e
    exact e.trans (sumAdd _ _ _).symm

  have tauPower {q d : Nat} (hq : q.Prime) (dp : 0<d) (nd : ¬q∣d)
      (e : Nat) : tau (q^e*d)=(e+1)*tau d := by
    induction e with
    | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.one_mul]
    | succ e ih =>
      have g := (splitPower hq dp nd e).length_eq
      rw [List.length_append,List.length_map] at g
      change tau (q^(e+1)*d)=tau d+tau (q^e*d) at g
      rw [g,ih,Nat.succ_mul (e+1),Nat.add_comm]

  have tauPrime {q d : Nat} (hq : q.Prime) (dp : 0<d) (nd : ¬q∣d) :
      tau (q*d)=2*tau d := by
    have e := tauPower hq dp nd 1
    rw [Nat.pow_one] at e
    exact e

  have runExists {p q d e : Nat} (hp : p.Prime) (bq : bad p q)
      (dp : 0<d) (nd : ¬q∣d) (ep : e<p) (a : Nat) (ap : 0<a) :
      ∃ f : Nat → Nat, sumD (q^e*d) (fun x => chi p (x*a)) = sumD d f ∧
        ∀ x : Nat, 0<x → f x≤1 ∧ (0<f x → ∃ i : Nat, i≤e ∧ p^2∣x*a*q^i-1) := by
    induction e generalizing a with
    | zero =>
      refine ⟨fun x => chi p (x*a),by rw [Nat.pow_zero,Nat.one_mul],?_⟩
      intro x _
      dsimp only
      rw [chiEq]
      split
      · rename_i g
        exact ⟨Nat.le_refl _,fun _ => ⟨0,Nat.le_refl _,by rw [Nat.pow_zero,Nat.mul_one];exact g⟩⟩
      · omega
    | succ e ih =>
      obtain ⟨f,g,k⟩ := ih (by omega) (q*a) (Nat.mul_pos bq.1.pos ap)
      refine ⟨fun x => chi p (x*a)+f x,?_,?_⟩
      · rw [sumPower bq.1 dp nd e,sumAdd]
        have eq : (fun x : Nat => chi p (x*q*a))=(fun x => chi p (x*(q*a))) := by
          funext x;rw [Nat.mul_assoc]
        rw [eq,g]
      · intro x xp
        obtain ⟨small,hit⟩ := k x xp
        have up (u : 0<f x) : ∃ i : Nat, i≤e ∧ p^2∣x*a*q^(i+1)-1 := by
          obtain ⟨i,l,h⟩ := hit u
          exact ⟨i,l,by rw [show x*a*q^(i+1)=x*(q*a)*q^i by rw [Nat.pow_succ];grind only];exact h⟩
        dsimp only
        rw [chiEq]
        split
        · rename_i gx
          have z : f x=0 := by
            by_cases u : 0<f x
            · obtain ⟨i,l,h⟩ := up u
              exact (noMarch hp bq.1 bq.2.1 bq.2.2 (Nat.mul_pos xp ap) gx
                (by omega : 0<i+1) (by omega) h).elim
            omega
          exact ⟨by omega,fun _ => ⟨0,by omega,by rw [Nat.pow_zero,Nat.mul_one];exact gx⟩⟩
        · refine ⟨by omega,?_⟩
          intro h
          obtain ⟨i,l,u⟩ := up (by omega)
          exact ⟨i+1,by omega,u⟩
  have repeated {p q : Nat} (hp : p.Prime) (qbad : bad p q) (sq : q^2∣2^p-1) :
      3*good p (2^p-1) ≤ tau (2^p-1) := by
    have hq := qbad.1
    have n0 := posN hp.one_lt
    obtain ⟨e,d,h,nd⟩ := extract hq.one_lt n0
    have dp : 0<d := Nat.pos_of_dvd_of_pos (by rw [h];exact Nat.dvd_mul_left _ _) n0
    have e2 : 2≤e := by
      rw [h,Nat.pow_two] at sq
      by_cases z : 2≤e
      · exact z
      have ec : e=0 ∨ e=1 := by omega
      rcases ec with rfl|rfl
      · rw [Nat.pow_zero,Nat.one_mul] at sq
        exact (nd (Nat.dvd_trans (Nat.dvd_mul_right _ _) sq)).elim
      · rw [Nat.pow_one] at sq
        exact (nd (Nat.dvd_of_mul_dvd_mul_left hq.pos sq)).elim
    have ep : e<p := by
      have z := Nat.pow_le_pow_left (show 2≤q from hq.one_lt) e
      have g := Nat.mul_le_mul_left (q^e) dp
      rw [Nat.mul_one] at g
      by_cases f : p≤e
      · have := Nat.pow_le_pow_right (by decide : 0<2) f; omega
      omega
    obtain ⟨f,e1,sm⟩ := runExists hp qbad dp nd ep 1 (by decide)
    have eq1 : (fun x : Nat => chi p (x*1))=chi p := by funext x;rw [Nat.mul_one]
    have e2' : sumD (q^e*d) (chi p) = sumD d f := by rwa [eq1] at e1
    rw [goodEq,h,e2',tauPower hq dp nd e]
    have g := sumBound (n:=d) (c:=1) f
      (fun x u => (sm x (Nat.pos_of_dvd_of_pos ((divMem dp).mp u) dp)).1)
    have t := Nat.mul_le_mul_right (tau d) (show 3≤e+1 by omega)
    omega

  have mulGood {a b m : Nat} (ap : 1≤a) (bp : 1≤b) (ga : m∣a-1) (gb : m∣b-1) :
      m∣a*b-1 := by
    have u := Nat.dvd_add (Nat.dvd_mul_right_of_dvd ga b) gb
    have t := Nat.mul_le_mul_right b ap
    rw [Nat.one_mul] at t
    rw [Nat.sub_mul,Nat.one_mul,show a*b-b+(b-1)=a*b-1 by omega] at u
    exact u

  have adj {p q x : Nat} (hp : p.Prime) (bq : bad p q) (xp : 0<x) :
      chi p x + chi p (x*q)≤1 := by
    have g := noMarch hp bq.1 bq.2.1 bq.2.2 xp (k:=1)
    rw [Nat.pow_one] at g
    rw [chiEq,chiEq]
    split
    · rename_i h;rw [if_neg (g h (by decide) hp.one_lt)]; decide
    · split <;> omega

  have four {p q a b c d : Nat} (hp : p.Prime) (pg : 2<p) (bq : bad p q)
      (ap : 0<a) (bp : 0<b) (cp : 0<c) (dp : 0<d) (rel : a*b=c*d*q^2) :
      chi p a + chi p b + chi p c + chi p d ≤ 3 := by
    have w : p^2∣a-1 → p^2∣b-1 → p^2∣c-1 → p^2∣d-1 → False := by
      intro g h i j
      have z := mulGood ap bp g h
      rw [rel] at z
      exact noMarch hp bq.1 bq.2.1 bq.2.2 (Nat.mul_pos cp dp)
        (mulGood cp dp i j) (by decide) pg z
    rw [chiEq,chiEq,chiEq,chiEq]
    split <;> split <;> split <;> split <;> first | omega | exact (w ‹_› ‹_› ‹_› ‹_›).elim

  have combine (a b c d e f g h : Nat)
      (ab : a+b≤1) (ac : a+c≤1) (ae : a+e≤1)
      (bd : b+d≤1) (bf : b+f≤1) (cd : c+d≤1)
      (cg : c+g≤1) (ef : e+f≤1) (eg : e+g≤1)
      (dh : d+h≤1) (fh : f+h≤1) (gh : g+h≤1)
      (even : d+f+a+g≤3) (odd : b+h+c+e≤3) :
      a+b+(c+d)+(e+f+(g+h))≤3 := by
    by_cases ha : 0<a
    · by_cases hh : 0<h <;> omega
    by_cases hd : 0<d
    · by_cases he : 0<e <;> omega
    by_cases hf : 0<f
    · by_cases hc : 0<c <;> omega
    by_cases hg : 0<g
    · by_cases hb : 0<b <;> omega
    omega

  have cube {p q r s x : Nat} (hp : p.Prime) (pg : 2<p)
      (bq : bad p q) (br : bad p r) (bs : bad p s) (xp : 0<x) :
      chi p x + chi p (x*q) + (chi p (x*r) + chi p (x*r*q)) +
      (chi p (x*s) + chi p (x*s*q) + (chi p (x*s*r) + chi p (x*s*r*q))) ≤ 3 := by
    have q0 := bq.1.pos
    have r0 := br.1.pos
    have s0 := bs.1.pos
    have qx := Nat.mul_pos xp q0
    have rx := Nat.mul_pos xp r0
    have sx := Nat.mul_pos xp s0
    have qr := Nat.mul_pos rx q0
    have qs := Nat.mul_pos sx q0
    have rs := Nat.mul_pos sx r0
    apply combine
    · exact adj hp bq xp
    · exact adj hp br xp
    · exact adj hp bs xp
    · rw [Nat.mul_right_comm x r q]; exact adj hp br qx
    · rw [Nat.mul_right_comm x s q]; exact adj hp bs qx
    · exact adj hp bq rx
    · rw [Nat.mul_right_comm x s r]; exact adj hp bs rx
    · exact adj hp bq sx
    · exact adj hp br sx
    · rw [Nat.mul_right_comm (x*s) r q,Nat.mul_right_comm x s q,Nat.mul_right_comm (x*q) s r,
        Nat.mul_right_comm x q r]
      exact adj hp bs qr
    · rw [Nat.mul_right_comm (x*s) r q]; exact adj hp br qs
    · exact adj hp bq rs
    · exact four hp pg bq qr qs xp rs (by grind only)
    · exact four hp pg bq qx (Nat.mul_pos rs q0) rx sx (by grind only)

  have squareFreeSplit {q n : Nat} (n0 : 0<n) (dq : q∣n) (sq : ¬ q^2∣n) :
      ∃ m : Nat, 0<m ∧ n=q*m ∧ ¬q∣m := by
    obtain ⟨m,rfl⟩ := dq
    have mp : 0<m := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left _ _) n0
    exact ⟨m,mp,rfl,fun d => sq (by rw [Nat.pow_two];exact Nat.mul_dvd_mul (Nat.dvd_refl _) d)⟩

  have primeCancel {r q m : Nat} (pr : r.Prime) (pq : q.Prime) (rq : r≠q)
      (d : r∣q*m) : r∣m := by
    have nd : ¬r∣q := by
      intro g
      rcases pq.eq_one_or_self_of_dvd _ g with u|u
      · have := pr.one_lt;omega
      · exact rq u
    exact (pr.dvd_mul.mp d).resolve_left nd

  have pairSplit {p q r : Nat} (hp : p.Prime) (bq : bad p q) (br : bad p r)
      (rq : r≠q) (sq : ¬q^2∣2^p-1) (sr : ¬r^2∣2^p-1) :
      ∃ d : Nat, 0<d ∧ 2^p-1=q*(r*d) ∧ ¬q∣r*d ∧ ¬r∣d := by
    obtain ⟨m,mp,hq,nq⟩ := squareFreeSplit (posN hp.one_lt) bq.2.1 sq
    have rm := primeCancel br.1 bq.1 rq (show r∣q*m by rw [←hq];exact br.2.1)
    have sm : ¬r^2∣m := fun d => sr (by rw [hq];exact Nat.dvd_mul_left_of_dvd d _)
    obtain ⟨d,dp,hr,nr⟩ := squareFreeSplit mp rm sm
    subst m
    exact ⟨d,dp,hq,nq,nr⟩

  have three {p q r s : Nat} (hp : p.Prime) (pg : 2<p)
      (bq : bad p q) (br : bad p r) (bs : bad p s)
      (rq : r≠q) (sq : s≠q) (sr : s≠r)
      (nq : ¬q^2∣2^p-1) (nr : ¬r^2∣2^p-1) (ns : ¬s^2∣2^p-1) :
      8*good p (2^p-1) ≤ 3*tau (2^p-1) := by
    obtain ⟨m,mp,h,aq,ar⟩ := pairSplit hp bq br rq nq nr
    have sd := primeCancel bs.1 br.1 sr
      (primeCancel bs.1 bq.1 sq (show s∣q*(r*m) by rw [←h];exact bs.2.1))
    have sm : ¬s^2∣m := fun d => ns (by
      rw [h];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd d _) _)
    obtain ⟨d,dp,h1,as'⟩ := squareFreeSplit mp sd sm
    subst m
    have sp := Nat.mul_pos bs.1.pos dp
    have rp := Nat.mul_pos br.1.pos sp
    rw [goodEq,h,sumPrime bq.1 rp aq,sumPrime br.1 sp ar,sumPrime bs.1 dp as',
      tauPrime bq.1 rp aq,tauPrime br.1 sp ar,tauPrime bs.1 dp as']
    have bound := sumBound (n:=d) (c:=3)
      (fun x => chi p x + chi p (x*q) + (chi p (x*r) + chi p (x*r*q)) +
       (chi p (x*s) + chi p (x*s*q) + (chi p (x*s*r) + chi p (x*s*r*q))))
      (fun x u => cube hp pg bq br bs (Nat.pos_of_dvd_of_pos ((divMem dp).mp u) dp))
    omega

  have pairOnly {p q r : Nat} (hp : p.Prime) (w : p^2∣2^(p-1)-1)
      (bq : bad p q) (br : bad p r) (rq : r≠q)
      (nq : ¬q^2∣2^p-1) (nr : ¬r^2∣2^p-1)
      (only : ∀ s : Nat, bad p s → s=q ∨ s=r) :
      2*good p (2^p-1) = tau (2^p-1) := by
    obtain ⟨d,dp,h,aq,ar⟩ := pairSplit hp bq br rq nq nr
    have mpos := Nat.mul_pos br.1.pos dp
    have old (a : Nat) (ad : a∣d) : p^2∣a-1 := by
      apply Classical.byContradiction
      intro disagree
      have a0 := Nat.pos_of_dvd_of_pos ad dp
      have am : a∣2^p-1 := by
        rw [h];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd ad _) _
      obtain ⟨s,ps,da,sm,bs⟩ := seek a0 am disagree
      have sd := Nat.dvd_trans da ad
      rcases only s ⟨ps,sm,bs⟩ with rfl|rfl
      · exact aq (Nat.dvd_mul_left_of_dvd sd _)
      · exact ar sd
    have g := wieferich hp w
    rw [h,Nat.mul_left_comm q r,←Nat.mul_assoc] at g
    have grq := (complement (Nat.mul_pos br.1.pos bq.1.pos) dp g).mpr (old d (Nat.dvd_refl _))
    rw [goodEq,h,sumPrime bq.1 mpos aq,sumPrime br.1 dp ar,tauPrime bq.1 mpos aq,tauPrime br.1 dp ar]
    have all (x : Nat) (d0 : x∈divs d) :
        chi p x + chi p (x*q) + (chi p (x*r) + chi p (x*r*q)) = 2 := by
      have dx := (divMem dp).mp d0
      have xp := Nat.pos_of_dvd_of_pos dx dp
      have gx := old x dx
      have t := mulGood xp (Nat.mul_pos br.1.pos bq.1.pos) gx grq
      rw [←Nat.mul_assoc] at t
      have v := adj hp bq xp
      have z := adj hp br xp
      have u : chi p x=1 := if_pos gx
      have y : chi p (x*r*q)=1 := if_pos t
      omega
    rw [sumConst _ all]

  have witnessSpectrum {p : Nat} (hp : p.Prime) (pg : 2<p) (w : p^2∣2^(p-1)-1)
      (existsBad : ∃ q : Nat, bad p q) :
      (∃ q r : Nat, q<r ∧ bad p q ∧ bad p r ∧ ¬q^2∣2^p-1 ∧ ¬r^2∣2^p-1 ∧
        (∀ s : Nat, bad p s → s=q ∨ s=r) ∧ 2*good p (2^p-1) = tau (2^p-1)) ∨
        8*good p (2^p-1) ≤ 3*tau (2^p-1) := by
    by_cases sq : ∃ q : Nat, bad p q ∧ q^2∣2^p-1
    · obtain ⟨q,bq,dq⟩ := sq
      have := repeated hp bq dq
      exact .inr (by omega)
    obtain ⟨q,r,hq,hr,qr,_,d,nq,nr⟩ := (smallPair hp w).mp existsBad
    have bq : bad p q := ⟨hq,Nat.dvd_trans (Nat.dvd_mul_right _ _) d,nq⟩
    have br : bad p r := ⟨hr,Nat.dvd_trans (Nat.dvd_mul_left _ _) d,nr⟩
    have sf (s : Nat) (bs : bad p s) : ¬s^2∣2^p-1 := fun h => sq ⟨s,bs,h⟩
    by_cases more : ∃ s : Nat, bad p s ∧ s≠q ∧ s≠r
    · obtain ⟨s,bs,sq',sr⟩ := more
      exact .inr (three hp pg bq br bs (by omega) sq' sr (sf q bq) (sf r br) (sf s bs))
    have only (s : Nat) (bs : bad p s) : s=q ∨ s=r := by
      by_cases t : s=q
      · exact .inl t
      · exact .inr (Classical.byContradiction fun u => more ⟨s,bs,t,u⟩)
    exact .inl ⟨q,r,qr,bq,br,sf q bq,sf r br,only,
      pairOnly hp w bq br (by omega) (sf q bq) (sf r br) only⟩

  have criterion {p : Nat} (hp : p.Prime) (pg : 2<p) (w : p^2∣2^(p-1)-1) :
      (∃ q : Nat, q.Prime ∧ q∣2^p-1 ∧ ¬p^2∣q-1) ↔
      (2*good p (2^p-1) = tau (2^p-1) ∨ 8*good p (2^p-1) ≤ 3*tau (2^p-1)) := by
    constructor
    · intro h
      rcases witnessSpectrum hp pg w h with ⟨_,_,_,_,_,_,_,_,u⟩|u
      · exact .inl u
      · exact .inr u
    · intro h
      apply Classical.byContradiction
      intro no
      have n0 := posN hp.one_lt
      have old (a : Nat) (u : a∈divs (2^p-1)) : chi p a=1 := by
        have d := (divMem n0).mp u
        apply if_pos
        apply allFactorsOne _ _ (Nat.pos_of_dvd_of_pos d n0)
        intro q hq dq
        exact Classical.byContradiction fun z => no ⟨q,hq,Nat.dvd_trans dq d,z⟩
      have g : good p (2^p-1)=tau (2^p-1) := by
        rw [goodEq,sumConst _ old,Nat.one_mul]
      have t : 0<tau (2^p-1) := by
        have mem := (divMem n0).mpr (Nat.one_dvd _)
        unfold tau
        exact List.length_pos_iff.mpr (fun e => by rw [e] at mem;exact List.not_mem_nil mem)
      omega
  have tauUnit {p d : Nat} (hp : p.Prime) (pg : 2<p) (dm : d∣2^p-1) : ¬p∣tau d := by
    have n0 := posN hp.one_lt
    induction d using Nat.strongRecOn with
    | ind d ih =>
      have dp := Nat.pos_of_dvd_of_pos dm n0
      by_cases d1 : d=1
      · rw [d1,show tau 1=1 by rfl]
        intro h;have := Nat.le_of_dvd (by decide) h;omega
      obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd d1
      obtain ⟨e,m,he,nd⟩ := extract hq.one_lt dp
      have ep : 0<e := by
        by_cases h : e=0
        · rw [he,h,Nat.pow_zero,Nat.one_mul] at dq
          exact (nd dq).elim
        omega
      have mp : 0<m := Nat.pos_of_dvd_of_pos (by rw [he];exact Nat.dvd_mul_left _ _) dp
      have qm := Nat.dvd_trans dq dm
      have q4 : 4≤q := by
        have := hq.one_lt
        have := Nat.le_of_dvd (by omega) (shifted hp n0 rfl qm)
        omega
      have z := Nat.le_self_pow (show e≠0 by omega) q
      have mt : m<d := by
        rw [he]
        have := Nat.mul_lt_mul_of_pos_right (show 1<q^e by omega) mp
        rwa [Nat.one_mul] at this
      have nt := ih m mt (Nat.dvd_trans (by rw [he];exact Nat.dvd_mul_left _ _) dm)
      have small : e+1<p := by
        by_cases bad : p≤e+1
        · have b := Nat.pow_le_pow_right (by decide : 0<2) (show p≤2*e by omega)
          rw [Nat.pow_mul] at b
          have := Nat.pow_le_pow_left (show 2^2≤q from q4) e
          have := Nat.le_of_dvd n0 dm
          have md := Nat.mul_le_mul_left (q^e) mp
          rw [Nat.mul_one,←he] at md
          omega
        omega
      rw [he,tauPower hq mp nd e]
      intro dv
      have := Nat.le_of_dvd (by omega) ((hp.dvd_mul.mp dv).resolve_right nt)
      omega

  have sumShift {m n c : Nat} (f : Nat → Nat)
      (g : ∀ a, a∈divs n → ∃ z, f a=c+m*z) :
      ∃ z, sumD n f = tau n*c+m*z := by
    unfold sumD tau
    generalize divs n = l at *
    induction l with
    | nil => exact ⟨0,by rw [List.map_nil,List.sum_nil,List.length_nil];grind only⟩
    | cons a l ih =>
      obtain ⟨u,hu⟩ := g a (List.mem_cons.mpr (.inl rfl))
      obtain ⟨v,hv⟩ := ih (fun x h => g x (List.mem_cons.mpr (.inr h)))
      exact ⟨u+v,by rw [List.map_cons,List.sum_cons,List.length_cons,hu,hv];grind only⟩

  have shiftSquare {p a x : Nat} (ap : 1≤a) (xp : 1≤x)
      (pa : p∣a-1) (gx : p^2∣x-1) :
      ∃ t, (x*a-1)^2=(a-1)^2+p^3*t := by
    obtain ⟨c,hc⟩ := pa
    obtain ⟨z,hz⟩ := gx
    have eq : x*a-1=(a-1)+(x-1)*a := by
      have t := Nat.mul_le_mul_right a xp
      rw [Nat.one_mul] at t
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    exact ⟨2*c*z*a+p*z*z*a*a,by rw [eq,hc,hz];grind only⟩

  have squareUnit {p q r : Nat} (hp : p.Prime) (pg : 2<p)
      (bq : bad p q) (br : bad p r) (g : p^2∣r*q-1) :
      ¬p^3∣(q-1)^2+(r-1)^2 := by
    have qp := bq.1.pos
    have rp := br.1.pos
    have pm := posN hp.one_lt
    obtain ⟨u,hu⟩ := shifted hp pm rfl bq.2.1
    obtain ⟨v,hv⟩ := shifted hp pm rfl br.2.1
    have sum : p∣u+v := by
      have eq : r*q-1=p*(u+v)+p^2*(u*v) := by
        have t : r*q=1+(p*(u+v)+p^2*(u*v)) := by
          rw [show r=1+p*v by omega,show q=1+p*u by omega]
          grind only
        omega
      rw [eq,Nat.dvd_add_left (Nat.dvd_mul_right _ _),Nat.pow_two] at g
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos g
    intro dv
    rw [hu,hv,Nat.mul_pow,Nat.mul_pow,←Nat.mul_add,Nat.pow_succ p 2] at dv
    have ds := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) dv
    have tr := Nat.dvd_sub (Nat.dvd_mul_right_of_dvd sum (u+v)) ds
    rw [show (u+v)*(u+v)-(u^2+v^2)=2*(u*v) by
      rw [show (u+v)*(u+v)=(u^2+v^2)+2*(u*v) by grind only,Nat.add_sub_cancel_left]] at tr
    have ne : ¬p∣2 := by intro t;have := Nat.le_of_dvd (by decide) t;omega
    rcases hp.dvd_mul.mp ((hp.dvd_mul.mp tr).resolve_left ne) with d|d
    · apply bq.2.2;rw [hu,Nat.pow_two];exact Nat.mul_dvd_mul_left _ d
    · apply br.2.2;rw [hv,Nat.pow_two];exact Nat.mul_dvd_mul_left _ d

  have sparseEnergy {p q r : Nat} (hp : p.Prime) (pg : 2<p) (w : p^2∣2^(p-1)-1)
      (bq : bad p q) (br : bad p r) (rq : r≠q)
      (nq : ¬q^2∣2^p-1) (nr : ¬r^2∣2^p-1)
      (only : ∀ s : Nat, bad p s → s=q ∨ s=r) :
      ¬p^3∣energy (2^p-1) := by
    obtain ⟨d,dp,h,aq,ar⟩ := pairSplit hp bq br rq nq nr
    have mpos := Nat.mul_pos br.1.pos dp
    have dm : d∣2^p-1 := by rw [h];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _
    have old (a : Nat) (ad : a∣d) : p^2∣a-1 := by
      apply Classical.byContradiction
      intro disagree
      obtain ⟨s,ps,da,sm,bs⟩ := seek (Nat.pos_of_dvd_of_pos ad dp) (Nat.dvd_trans ad dm) disagree
      have sd := Nat.dvd_trans da ad
      rcases only s ⟨ps,sm,bs⟩ with rfl|rfl
      · exact aq (Nat.dvd_mul_left_of_dvd sd _)
      · exact ar sd
    have g := wieferich hp w
    rw [h,Nat.mul_left_comm q r,←Nat.mul_assoc] at g
    have rp := br.1.pos
    have qp := bq.1.pos
    have grq := (complement (Nat.mul_pos rp qp) dp g).mpr (old d (Nat.dvd_refl _))
    let u := (q-1)^2+(r-1)^2
    have unit : ¬p^3∣u := squareUnit hp pg bq br grq
    have n0 := posN hp.one_lt
    have square {a : Nat} (d : p^2∣a-1) : p^3∣(a-1)^2 := by
      have r := Nat.mul_dvd_mul d d
      rw [←Nat.pow_add,←Nat.pow_two] at r
      exact Nat.dvd_trans (Nat.pow_dvd_pow p (by decide : 3≤2+2)) r
    have group (x : Nat) (xd : x∈divs d) :
        ∃ z : Nat, (x-1)^2+(x*q-1)^2+((x*r-1)^2+(x*r*q-1)^2)=u+p^3*z := by
      have dx := (divMem dp).mp xd
      have gx := old x dx
      have xp := Nat.pos_of_dvd_of_pos dx dp
      have z := mulGood xp (Nat.mul_pos rp qp) gx grq
      rw [←Nat.mul_assoc] at z
      obtain ⟨a,ha⟩ := square gx
      obtain ⟨b,hb⟩ := shiftSquare qp xp (shifted hp n0 rfl bq.2.1) gx
      obtain ⟨c,hc⟩ := shiftSquare rp xp (shifted hp n0 rfl br.2.1) gx
      obtain ⟨e,he⟩ := square z
      refine ⟨a+b+c+e,?_⟩
      unfold u
      rw [ha,hb,hc,he]
      grind only
    rw [energyEq,h,sumPrime bq.1 mpos aq,sumPrime br.1 dp ar]
    obtain ⟨k,f⟩ := sumShift _ group
    rw [f,Nat.dvd_add_left (Nat.dvd_mul_right _ _)]
    intro hbad
    have c := (cop hp (tauUnit hp pg dm)).symm.pow_left 3
    exact unit (c.dvd_of_dvd_mul_left hbad)

  /- Exact dual test: a cubic defect of the divisor energy, or a witness
  among at least five eighths of the divisors. Either suffices; the first
  is necessary if fewer than five eighths are witnesses. -/
  have dual {p : Nat} (hp : p.Prime) (pg : 2<p) (w : p^2∣2^(p-1)-1) :
      (∃ q : Nat, q.Prime ∧ q∣2^p-1 ∧ ¬p^2∣q-1) ↔
      (¬p^3∣energy (2^p-1) ∨ 8*good p (2^p-1) ≤ 3*tau (2^p-1)) := by
    constructor
    · intro h
      rcases witnessSpectrum hp pg w h with ⟨q,r,qr,bq,br,nq,nr,only,_⟩|u
      · exact .inl (sparseEnergy hp pg w bq br (by omega) nq nr only)
      · exact .inr u
    · rintro (g|f)
      · apply Classical.byContradiction
        intro no
        apply g
        have n0 := posN hp.one_lt
        have all (x : Nat) (dx : x∈divs (2^p-1)) : ∃ z, (x-1)^2=0+p^3*z := by
          have d := (divMem n0).mp dx
          have y : p^2∣x-1 := by
            apply allFactorsOne _ _ (Nat.pos_of_dvd_of_pos d n0)
            exact fun r pr dr => Classical.byContradiction fun t =>
              no ⟨r,pr,Nat.dvd_trans dr d,t⟩
          obtain ⟨c,e⟩ := y
          exact ⟨p*c^2,by rw [e];grind only⟩
        obtain ⟨z,hz⟩ := sumShift _ all
        rw [energyEq,hz,Nat.mul_zero,Nat.zero_add]
        exact Nat.dvd_mul_right _ _
      · exact (criterion hp pg w).mpr (.inr f)

  have twoFixed {p : Nat} (hp : p.Prime) (w : p^2∣2^(p-1)-1) :
      2≤good p (2^p-1) := by
    have h {L : List Nat} {a b : Nat} (ha : a∈L) (hb : b∈L) (ne : a≠b)
        (fa : chi p a=1) (fb : chi p b=1) : 2≤(L.map (chi p)).sum := by
      have singleton (l : List Nat) (u : Nat) (m : u∈l) (g : chi p u=1) :
          1≤(l.map (chi p)).sum := by
        induction l with
        | nil => exact (List.not_mem_nil m).elim
        | cons v l ih =>
          rw [List.map_cons,List.sum_cons]
          rcases List.mem_cons.mp m with rfl|m
          · omega
          · have := ih m;omega
      induction L with
      | nil => exact (List.not_mem_nil ha).elim
      | cons v l ih =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp ha with rfl|ma
        · have := singleton l _ ((List.mem_cons.mp hb).resolve_left (Ne.symm ne)) fb
          omega
        rcases List.mem_cons.mp hb with rfl|mb
        · have := singleton l _ ma fa
          omega
        have := ih ma mb
        omega
    have n0 := posN hp.one_lt
    have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤p from hp.one_lt)
    exact h ((divMem n0).mpr (Nat.one_dvd _)) ((divMem n0).mpr (Nat.dvd_refl _))
      (by omega) (if_pos (Nat.dvd_zero _)) (if_pos (wieferich hp w))


  constructor
  · rintro ⟨a,b⟩ p hp big w c
    apply (dual hp (by omega) w).mpr
    by_cases h : p^3∣energy (2^p-1)
    · have t := mt (a p hp big w c) (fun z => z h)
      exact .inr (b p hp big w c (by omega) h)
    · exact .inl h
  · intro k
    constructor
    · intro p hp big w c m D t
      change tau (2^p-1) ≤ 5 at t
      have f := (dual hp (by omega) w).mp (k p hp big w c)
      exact f.resolve_right (by have := twoFixed hp w;omega)
    · intro p hp big w c _ _ _ g
      exact ((dual hp (by omega) w).mp (k p hp big w c)).resolve_left (fun z => z g)

theorem main : H1 → H2 → OMA.R_mo_111422_R1.H2 := fun a b => exactSplit.mp ⟨a,b⟩

end OMA.R_mo_111422_R1_H2_R1
#print axioms OMA.R_mo_111422_R1_H2_R1.exactSplit
#print axioms OMA.R_mo_111422_R1_H2_R1.main
