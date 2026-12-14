import Base
namespace F22


theorem minDiv {n : Nat} (hn : 1 < n) :
    ∃ d : Nat, 1 < d ∧ d ∣ n ∧ ∀ k, 1 < k → k ∣ d → k = d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases all : ∀ k, 1 < k → k ∣ n → k = n
    · exact ⟨n,hn,Nat.dvd_refl n,all⟩
    · apply Classical.byContradiction
      intro h
      apply all
      intro k hk hd
      have le := Nat.le_of_dvd (by omega : 0 < n) hd
      by_cases eq : k=n
      · exact eq
      · obtain ⟨d,dd,dn,hh⟩ := ih k (by omega) hk
        exact False.elim (h ⟨d,dd,Nat.dvd_trans dn hd,hh⟩)

theorem irr {p : Nat} (hp : 1 < p) (ir : ∀ k, 1 < k → k ∣ p → k = p) : Pr p := by
  refine ⟨hp, ?_⟩
  intro a b hd
  have le : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_right a (by omega)
  by_cases eq : Nat.gcd a p = 1
  · have e := Nat.Coprime.gcd_mul_left_cancel b (show Nat.Coprime a p from eq)
    rw [Nat.gcd_eq_right hd] at e
    exact Or.inr (e.symm ▸ Nat.gcd_dvd_left b p)
  · have e := ir _ (by omega) (Nat.gcd_dvd_right a p)
    have dvd := Nat.gcd_dvd_left a p
    rw [e] at dvd
    exact Or.inl dvd

theorem factor {n : Nat} (hn : 0 < n) : ∃ l : List Nat, AllPr l ∧ l.prod=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases eq : n=1
    · exact ⟨[],by simp [AllPr],eq.symm⟩
    obtain ⟨p,hp,⟨q,rfl⟩,h⟩ := minDiv (show 1<n by omega)
    have hq : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at hn; omega)
    have lt := Nat.mul_lt_mul_of_pos_right hp hq
    rw [Nat.one_mul] at lt
    obtain ⟨l,hl,he⟩ := ih q lt hq
    refine ⟨p::l,?_,by rw [List.prod_cons,he]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hh
    · exact irr hp h
    · exact hl x hh

end F22
namespace R19
open F22

theorem least (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ m, P m ∧ ∀ i, P i → m ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ i, P i → n ≤ i
    · exact ⟨n,hn,h⟩
    · apply Classical.byContradiction
      intro hn'
      apply h
      intro i hi
      by_cases e : n ≤ i
      · exact e
      · exact False.elim (hn' (ih i (by omega) hi))

theorem order {a p n : Nat} (hp : 1<p) (hn : 0<n) (h : a^n%p=1) :
    ∃ m, 0<m ∧ (∀ t, a^t%p=1 ↔ m ∣ t) := by
  obtain ⟨m,⟨hm,e⟩,lo⟩ := least (fun i => 0<i ∧ a^i%p=1) n ⟨hn,h⟩
  have per (t : Nat) : a^t%p=a^(t%m)%p := by
    conv =>
      lhs
      arg 1
      arg 2
      rw [←Nat.div_add_mod t m]
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (a^m),e,Nat.one_pow,Nat.mod_eq_of_lt hp,Nat.one_mul,Nat.mod_mod]
  refine ⟨m,hm,?_⟩
  intro t
  rw [per]
  constructor
  · intro ht
    by_cases eq : t%m=0
    · exact Nat.dvd_of_mod_eq_zero eq
    · have := lo (t%m) ⟨by omega,ht⟩
      have := Nat.mod_lt t hm
      omega
  · intro hd
    rw [Nat.mod_eq_zero_of_dvd hd,Nat.pow_zero,Nat.mod_eq_of_lt hp]

theorem primeDivisor {p d : Nat} (hp : Pr p) (hd : d ∣ p) (ht : 1<d) : d=p := by
  have ho := hp.1
  have le := Nat.le_of_dvd (by omega : 0<p) hd
  obtain ⟨k,hk⟩ := hd
  have hk' : 0<k := by
    by_cases e : k=0
    · rw [e,Nat.mul_zero] at hk; omega
    · omega
  rcases hp.2 d k (hk ▸ Nat.dvd_refl p) with l|l
  · have := Nat.le_of_dvd (by omega : 0<d) l; omega
  · have := Nat.le_of_dvd hk' l
    have ne := Nat.mul_lt_mul_of_pos_right ht hk'
    rw [Nat.one_mul] at ne
    omega

def M (k : Nat) : Nat := (5^k-1)/4

theorem rep (k : Nat) : 5^k = 4*M k+1 := by
  have h : 5^k%4=1 := by rw [Nat.pow_mod]; simp
  have e:=Nat.div_add_mod (5^k) 4
  rw [h] at e
  unfold M
  conv => rhs; rw [← e]
  rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  exact e.symm

theorem oddM (k : Nat) (h : k%2=1) : M k%2=1 := by
  have e : 5^k%8=5 := by
    rw [show k = 2*(k/2)+1 by omega,Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (5^2)]
    simp
  rw [rep] at e
  omega

theorem base {p k : Nat} (hp : Pr p) (hk : Pr k) (odd : k%2=1) (hd : p ∣ M k) :
    2*k ∣ p-1 := by
  have hp1 := hp.1
  have hk1 := hk.1
  have no2 : ¬ 2 ∣ p := by
    intro dv
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv hd)
    have := oddM k odd
    omega
  have e : 5^k % p = 1 := by
    obtain ⟨t,ht⟩ := hd
    rw [rep,ht,Nat.mul_left_comm,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hp1]
  have no5 : ¬ p ∣ 5 := by
    intro h
    rw [Nat.pow_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_pow (by omega),Nat.zero_mod] at e
    omega
  obtain ⟨m,hm,o⟩ := order hp1 (show 0<k by omega) e
  have nm : 1<m := by
    by_cases e1 : m=1
    · have er := (o 1).mpr (by simp [e1])
      rw [Nat.pow_one] at er
      have d : p ∣ 4 := by
        have := Nat.mod_add_div 5 p
        exact ⟨5/p,by omega⟩
      have two := (hp.2 2 2 d).elim id id
      have := Nat.le_of_dvd (by decide : 0<2) two
      omega
    · omega
  have md := (o (p-1)).mp (fermat hp no5)
  rw [primeDivisor hk ((o k).mp e) nm] at md
  have co : Nat.Coprime 2 k := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,odd]; exact Nat.gcd_one_left _
  apply co.mul_dvd_of_dvd_of_dvd _ md
  omega
#print axioms base

def Forces (N L : Nat) : Prop := ∀ p, Pr p → p ∣ N → L ∣ p-1

theorem factors {N L x : Nat} (hh : Forces N L) (hx : 0<x) (hd : x ∣ N) :
    L ∣ x-1 := by
  obtain ⟨l,hl,eq⟩ := factor hx
  subst x
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have hp1 := hp.1
    rw [List.prod_cons] at hd hx ⊢
    have pos : 0<l.prod := by
      by_cases e : l.prod=0
      · rw [e,Nat.mul_zero] at hx; omega
      · omega
    have h := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) pos (Nat.dvd_trans (Nat.dvd_mul_left _ _) hd)
    have he : p*l.prod-1 = (p-1)*l.prod+(l.prod-1) := by
      rw [Nat.sub_mul,Nat.one_mul]
      have := Nat.mul_le_mul_right l.prod (show 1≤p by omega)
      rw [Nat.one_mul] at this
      omega
    rw [he]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd
      (hh p hp (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)) _) h

theorem forced {N L n a : Nat} (hn : 0<n) (hr : a^n%N=1)
    (hx : ∀ d : Nat, 0<d → d ∣ n → ¬ L ∣ d → Nat.Coprime (a^d-1) N) :
    Forces N L := by
  intro p hp hd
  have hp1:=hp.1
  have e : a^n%p=1 := by rw [←Nat.mod_mod_of_dvd _ hd,hr,Nat.mod_eq_of_lt hp1]
  have ha : ¬p ∣ a := by
    intro h
    rw [Nat.pow_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_pow (by omega),Nat.zero_mod] at e
    omega
  obtain ⟨m,hm,o⟩ := order hp1 hn e
  suffices L ∣ m from Nat.dvd_trans this ((o _).mp (fermat hp ha))
  by_cases lm : L ∣ m
  · exact lm
  have h := hx m hm ((o _).mp e) lm
  have eq := (o m).mpr (Nat.dvd_refl m)
  have d : p ∣ a^m-1 := by
    have := Nat.mod_add_div (a^m) p
    exact ⟨(a^m)/p,by omega⟩
  have g := Nat.dvd_gcd d hd
  rw [h.gcd_eq_one] at g
  simp at g
  omega

def T (N L : Nat) := (N-1)/L-1
def S (N L : Nat) := (T N L)%L+1
def V (N L : Nat) := (T N L)/L

theorem recover {i j L N : Nat} (hL : 0<L) (hi : 0<i) (hj : 0<j)
    (h : N=(1+L*i)*(1+L*j)) (sz : N<L^3) :
    S N L = i+j ∧ V N L = i*j := by
  have e : N=1+L*(i+j+L*(i*j)) := by
    rw [h]
    simp only [Nat.mul_add,Nat.mul_one,
      Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  have lt : i*j<L := by
    by_cases h' : i*j<L
    · exact h'
    have hh := Nat.mul_le_mul_left L (Nat.mul_le_mul_left L (show L≤i*j by omega))
    have h0 := Nat.mul_le_mul_left L (show L*(i*j)≤i+j+L*(i*j) by omega)
    rw [show L^3=L*(L*L) by simp [Nat.pow_succ,Nat.mul_assoc]] at sz
    omega
  have su : i+j≤i*j+1 := by
    have h1 := Nat.mul_le_mul_right (j-1) (show 1≤i by omega)
    rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at h1
    have h2 := Nat.mul_le_mul_left i (show 1≤j by omega)
    rw [Nat.mul_one] at h2
    omega
  have t : T N L = i+j-1+L*(i*j) := by
    unfold T; rw [e,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hL]; omega
  unfold S V
  rw [t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : i+j-1<L),
      Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt (by omega : i+j-1<L)]
  omega

theorem square (i j : Nat) : ∃ r, (i+j)^2=4*(i*j)+r^2 := by
  have step (a b : Nat) : (a+(a+b))^2=4*(a*(a+b))+b^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm b a]
    omega
  rcases Nat.le_total i j with h|h
  · exact ⟨j-i,by simpa [Nat.add_sub_of_le h] using step i (j-i)⟩
  · exact ⟨i-j,by rw [Nat.add_comm,Nat.mul_comm i];simpa [Nat.add_sub_of_le h] using step j (i-j)⟩

theorem certificate {N L : Nat} (hN : 1<N) (hL : 0<L) (sz : N<L^3)
    (h : Forces N L) (no : ∀ r, (S N L)^2 ≠ 4*V N L + r^2) : Pr N := by
  apply irr hN
  intro x hx hd
  obtain ⟨y,hy⟩ := hd
  have yp : 0<y := by
    by_cases e : y=0
    · rw [e,Nat.mul_zero] at hy;omega
    · omega
  by_cases e : y=1
  · rw [e,Nat.mul_one] at hy; exact hy.symm
  obtain ⟨i,ei⟩ := factors h (show 0<x by omega) (show x ∣ N from ⟨y,hy⟩)
  obtain ⟨j,ej⟩ := factors h yp (show y ∣ N from ⟨x,hy.trans (Nat.mul_comm _ _)⟩)
  have hi : 0<i := by by_cases u : i=0; rw [u,Nat.mul_zero] at ei <;> omega;omega
  have hj : 0<j := by by_cases u : j=0; rw [u,Nat.mul_zero] at ej <;> omega;omega
  rw [show x=1+L*i by omega,show y=1+L*j by omega] at hy
  obtain ⟨s,v⟩ := recover hL hi hj hy sz
  obtain ⟨r,hr⟩ := square i j
  exact False.elim (no r (by rw [s,v];exact hr))
#print axioms certificate

theorem transfer {q d m : Nat} (hq : Pr q) (hm : ¬ q ∣ m) (e : Nat)
    (hd : q^e ∣ d*m) : q^e ∣ d := by
  induction e generalizing d with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ'] at hd ⊢
    obtain ⟨k,rfl⟩ := (hq.2 _ _ (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)).resolve_right hm
    rw [Nat.mul_assoc] at hd
    have hq1:=hq.1
    exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<q) hd))

theorem power {N q n a e : Nat} (hq : Pr q) (hn : 0<n) (hqdiv : q^e ∣ n)
    (hr : a^n%N=1) (ht : Nat.Coprime (a^(n/q)-1) N) : Forces N (q^e) := by
  apply forced hn hr
  intro d hd dn fail
  obtain ⟨m,em⟩ := dn
  have hp := hq.1
  have hm : q ∣ m := by
    by_cases e' : q ∣ m
    · exact e'
    · rw [em] at hqdiv
      exact False.elim (fail (transfer hq e' _ hqdiv))
  obtain ⟨s,es⟩ := hm
  have e1 : n/q=d*s := by
    rw [em,es,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by omega : 0<q)]
  rw [e1,Nat.pow_mul] at ht
  have sub (x t : Nat) : x-1 ∣ x^t-1 := by
    by_cases h : x=0
    · cases t <;> simp [h]
    have hx : 0<x := by omega
    induction t with
    | zero => simp
    | succ t ih =>
      have e2 : x^(t+1)-1 = x^t*(x-1)+(x^t-1) := by
        rw [Nat.pow_succ,Nat.mul_sub,Nat.mul_one]
        have le := Nat.mul_le_mul_left (x^t) (show 1≤x by omega)
        rw [Nat.mul_one] at le
        have := Nat.pow_pos (n:=t) hx
        omega
      rw [e2]
      exact Nat.dvd_add (Nat.dvd_mul_left _ _) ih
  exact ht.coprime_dvd_left (sub _ _)

theorem join {N l r : Nat} (hl : Forces N l) (hr : Forces N r) :
    Forces N (Nat.lcm l r) :=
  fun p hp hd => Nat.lcm_dvd (hl p hp hd) (hr p hp hd)

theorem finish {k L : Nat} (hk : Pr k) (odd : k%2=1)
    (h : Forces (M k) L) (sz : M k < (Nat.lcm (2*k) L)^3)
    (no : ∀ r, (S (M k) (Nat.lcm (2*k) L))^2 ≠ 4*V (M k) (Nat.lcm (2*k) L) + r^2) :
    Pr (M k) := by
  have hk1:=hk.1
  have hpow := Nat.pow_le_pow_right (by decide : 0<5) (show 2≤k by omega)
  rw [rep k] at hpow
  apply certificate (by omega) _ sz _ no
  · by_cases e : Nat.lcm (2*k) L=0
    · rw [e] at sz; simp at sz
    · omega
  · exact join (fun p hp hd => base hp hk odd hd) h

#print axioms power
#print axioms join
#print axioms finish

theorem rootcheck {N L : Nat} (hN : 1<N) (hh : Forces N L) (hs : N≤L*L) : Pr N := by
  apply irr hN
  intro d hd dv
  obtain ⟨z,hz⟩ := dv
  by_cases h1 : z=1
  · rw [h1,Nat.mul_one] at hz; exact hz.symm
  have he : 1<z := by
    by_cases h0 : z=0
    · rw [h0,Nat.mul_zero] at hz;omega
    · omega
  have dl := Nat.le_of_dvd (by omega : 0<d-1) (factors hh (by omega : 0<d) (show d ∣ N from ⟨z,hz⟩))
  have zl := Nat.le_of_dvd (by omega : 0<z-1) (factors hh (by omega : 0<z) (show z ∣ N from ⟨d,hz.trans (Nat.mul_comm _ _)⟩))
  have lo := Nat.mul_le_mul (show L+1≤d by omega) (show L+1≤z by omega)
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at lo
  omega

theorem gcdReduce {x N : Nat} (hp : 0<x%N) (hc : Nat.gcd (x%N-1) N=1) : Nat.Coprime (x-1) N := by
  have eq : x-1 = x%N-1+N*(x/N) := by
    have := Nat.mod_add_div x N
    omega
  rw [eq,Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_left]
  exact hc

theorem verify {N q a k u : Nat} (e : Nat) (hq : Pr q) (hn : 1<N)
    (dv : (N-1)%(q^e)=0) (small : N-1<2^k)
    (h : mp N k a (N-1)=1) (val : mp N k a ((N-1)/q)=u)
    (hu : 0<u) (g : Nat.gcd (u-1) N=1) : Forces N (q^e) := by
  rw [fast _ _ _ _ small] at h
  rw [fast _ _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small)] at val
  apply power hq (by omega : 0<N-1) (Nat.dvd_of_mod_eq_zero dv) h
  apply gcdReduce
  · rw [val]; exact hu
  · rw [val]; exact g

theorem p2 : Pr 2 := by
  refine ⟨by decide,?_⟩
  intro a b h
  have e := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at e
  by_cases eq : 2 ∣ a
  · exact Or.inl eq
  · have ho : a%2=1 := by omega
    rw [ho,Nat.one_mul,Nat.mod_mod] at e
    exact Or.inr (Nat.dvd_of_mod_eq_zero e)

theorem mod5 {s v : Nat} (h : (s^2+5-(4*v)%5)%5=3) : ∀ r, s^2≠4*v+r^2 := by
  intro r eq
  rw [eq] at h
  have e : (4*v+r^2+5-(4*v)%5)=r^2+5+5*(4*v/5) := by
    have := Nat.mod_add_div (4*v) 5
    omega
  rw [e,Nat.add_mul_mod_self_left,Nat.add_mod_right,Nat.pow_mod] at h
  have he : r%5=0 ∨ r%5=1 ∨ r%5=2 ∨ r%5=3 ∨ r%5=4 := by omega
  rcases he with he|he|he|he|he <;> rw [he] at h <;> contradiction

#print axioms verify
#print axioms rootcheck
end R19

