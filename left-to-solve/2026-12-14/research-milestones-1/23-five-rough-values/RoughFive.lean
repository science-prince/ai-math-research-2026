import Init
/-!
# Five consecutive rough values and simultaneous forced large factors

Independent result in the direction of OEIS A157200. This file proves neither
prime-value infinitude nor the paper sieve estimate. All theorems below are
for arbitrary natural inputs, except for a finite base case checked in the
kernel. See Rough23.fiveRich, Rough23.six, and Rough23.optimal below.

For compatibility with Init only, Pr uses Euclid's characterization of primes.
The lemmas irr and primeDivisor prove its equivalence with the ordinary
divisor definition. No compiled arithmetic decision procedure is required.
-/
namespace Rough23
set_option maxHeartbeats 1500000

/-! ## Core -/

def Pr (p : Nat) := 1 < p ∧ ∀ x y : Nat, p ∣ x*y → p ∣ x ∨ p ∣ y

theorem cancel {p a x y : Nat} (hp : Pr p) (ha : ¬ p ∣ a)
    (h : (a*x)%p = (a*y)%p) : x%p=y%p := by
  have step (x y : Nat) (l : y ≤ x) (e : (a*x)%p=(a*y)%p) : x%p=y%p := by
    have dvd : p ∣ a*(x-y) := by
      rw [Nat.mul_sub]
      have h1 := Nat.mod_add_div (a*x) p
      have h2 := Nat.mod_add_div (a*y) p
      rw [← h1, ← h2, e, Nat.add_sub_add_left, ← Nat.mul_sub]
      exact Nat.dvd_mul_right _ _
    obtain ⟨k,hk⟩ := (hp.2 _ _ dvd).resolve_left ha
    rw [show x=y+p*k by omega, Nat.add_mul_mod_self_left]
  rcases Nat.le_total y x with l|l
  · exact step x y l h
  · exact (step y x l h.symm).symm


theorem pprod {l k : List Nat} (h : l.Perm k) : l.prod = k.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp [Nat.mul_left_comm]
  | trans _ _ i j => exact i.trans j

theorem mapprod (l : List Nat) (a p : Nat) :
    (l.map (fun x => a*x%p)).prod%p = (a^l.length*l.prod)%p := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    rw [Nat.mod_mul_mod, ← Nat.mul_mod_mod, ih, Nat.mul_mod_mod]
    simp only [Nat.mul_assoc, Nat.mul_left_comm,Nat.mul_comm]

theorem fermat {p a : Nat} (hp : Pr p) (ha : ¬p ∣ a) : a^(p-1)%p=1 := by
  have hp1 := hp.1
  let l := List.range' 1 (p-1)
  let g := fun x : Nat => a*x%p
  have hmem (x : Nat) : x ∈ l ↔ 0 < x ∧ x < p := by
    simp only [l,List.mem_range',Nat.one_mul]
    constructor
    · rintro ⟨i,hi,hi'⟩; omega
    · intro h; exact ⟨x-1,by omega,by omega⟩
  have nd : l.Nodup := List.nodup_range' 1
  have nd' : (l.map g).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy ne he
    have q := cancel hp ha (x:=x) (y:=y) he
    rw [Nat.mod_eq_of_lt ((hmem x).mp hx).2, Nat.mod_eq_of_lt ((hmem y).mp hy).2] at q
    exact ne q
  have sub : l.map g ⊆ l := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨pos,lt⟩ := (hmem x).mp hx
    apply (hmem _).mpr
    refine ⟨Nat.pos_of_ne_zero ?_,Nat.mod_lt _ (by omega)⟩
    intro eq
    have d := (hp.2 a x (Nat.dvd_of_mod_eq_zero eq)).resolve_left ha
    exact Nat.not_le_of_gt lt (Nat.le_of_dvd pos d)
  have perm : (l.map g).Perm l := by
    apply (List.perm_ext_iff_of_nodup nd' nd).mpr
    intro x
    refine ⟨fun h => sub h,fun hx => ?_⟩
    by_cases he : x ∈ l.map g
    · exact he
    · have ndc := List.nodup_cons.mpr ⟨he,nd'⟩
      have h := ndc.length_le_of_subset (l₂:=l) (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact hx
        · exact sub h)
      simp at h; omega
  have no (m : List Nat) (hm : m ⊆ l) : ¬p ∣ m.prod := by
    induction m with
    | nil => simp [show p ≠ 1 by omega]
    | cons x m ih =>
      intro h
      have hd := (hp.2 x m.prod h).resolve_right (ih (fun {_} h => hm (List.mem_cons_of_mem _ h)))
      have ⟨pos,lt⟩ := (hmem x).mp (hm List.mem_cons_self)
      exact Nat.not_le_of_gt lt (Nat.le_of_dvd pos hd)
  have eq := mapprod l a p
  rw [pprod perm,show l.length=p-1 by simp [l]] at eq
  have hc := cancel hp (no l (fun {_} h => h)) (x:=a^(p-1)) (y:=1) (by
    rw [Nat.mul_one,Nat.mul_comm]; exact eq.symm)
  exact hc.trans (Nat.mod_eq_of_lt hp1)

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

/-! ## Roots -/

/-- Monic integral polynomials with nonnegative coefficients in Horner form. -/
inductive Monic : Nat → (Nat → Nat) → Prop where
  | one : Monic 0 (fun _ => 1)
  | step {d : Nat} {f : Nat → Nat} (hf : Monic d f) (c : Nat) :
      Monic (d+1) (fun x => x*f x + c)

theorem monomial (n : Nat) : Monic n (fun x => x^n) := by
  induction n with
  | zero => simp only [Nat.pow_zero]; exact Monic.one
  | succ n ih => simpa only [Nat.add_zero,Nat.pow_succ'] using (Monic.step ih 0)

theorem divided {d : Nat} {f : Nat → Nat} (hf : Monic (d+1) f) (a : Nat) :
    ∃ g : Nat → Nat, Monic d g ∧ ∀ x, f x + a*g x = f a + x*g x := by
  induction d generalizing f with
  | zero =>
    cases hf with
    | step h c =>
      cases h
      exact ⟨_,Monic.one,by intro x; simp; omega⟩
  | succ d ih =>
    cases hf with
    | @step n F h c =>
      obtain ⟨g,hg,eq⟩ := ih h
      refine ⟨_,Monic.step hg (F a),?_⟩
      intro x
      have eqx := congrArg (fun u => x*u) (eq x)
      dsimp only at *
      grind

theorem one_root {p u v z : Nat} (hp : Pr p)
    (hne : u%p ≠ v%p) (e : (u*z)%p=(v*z)%p) : z%p=0 := by
  apply Classical.byContradiction
  intro h
  have hn : ¬p ∣ z := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  rw [Nat.mul_comm u, Nat.mul_comm v] at e
  exact hne (cancel hp hn e)

def Apart (p : Nat) (x y : Nat) := x%p ≠ y%p

theorem drop {p d : Nat} {f : Nat → Nat}
    (hp : Pr p) (hf : Monic (d+1) f)
    (a : Nat) (l : List Nat) (dis : (a::l).Pairwise (Apart p))
    (he : ∀ x ∈ l, f x % p = f a % p) :
    ∃ g : Nat → Nat, Monic d g ∧ ∀ x ∈ l, g x % p = 0 := by
  obtain ⟨g,hg,eq⟩ := divided hf a
  refine ⟨g,hg,?_⟩
  intro x hx
  apply one_root hp ((List.pairwise_cons.mp dis).1 x hx)
  have e := congrArg (fun n => n%p) (eq x)
  rw [Nat.add_mod, Nat.add_mod (f a), he x hx] at e
  have ez : ((1*(a*g x) + f a%p)%p)=((1*(x*g x) + f a%p)%p) := by
    simpa only [Nat.one_mul,Nat.add_comm (f a%p),Nat.mod_add_mod] using e
  have fwd (b t u : Nat) (hh : (t+b)%p=(u+b)%p) : t%p=u%p := by
    have q := Nat.add_mod_eq_add_mod_right (p-b%p) hh
    have lt := Nat.mod_lt b (by have := hp.1; omega : 0<p)
    have r (m : Nat) : (m+b+(p-b%p))%p=m%p := by
      rw [← Nat.mod_add_mod (m+b), ← Nat.add_mod_mod m b, Nat.mod_add_mod, Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_of_lt lt), Nat.add_mod_right]
    rwa [r t,r u] at q
  simp only [Nat.one_mul] at ez
  exact fwd _ _ _ ez

theorem zero_roots {p d : Nat} {f : Nat → Nat} (hp : Pr p) (hf : Monic d f)
    {l : List Nat} (dis : l.Pairwise (Apart p))
    (he : ∀ x ∈ l, f x%p=0) : l.length≤d := by
  induction d generalizing f l with
  | zero =>
    cases hf
    cases l with
    | nil => exact Nat.le_refl _
    | cons a l =>
      have q := he a List.mem_cons_self
      rw [Nat.mod_eq_of_lt hp.1] at q; omega
  | succ d ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons a l =>
      have q := he a List.mem_cons_self
      obtain ⟨g,hg,e⟩ := drop hp hf a l dis (fun x hx =>
        (he x (List.mem_cons_of_mem a hx)).trans q.symm)
      exact Nat.succ_le_succ (ih hg (List.pairwise_cons.mp dis).2 e)

theorem roots {p d : Nat} (hp : Pr p) (hd : 0<d)
    {l : List Nat} (dis : l.Pairwise (Apart p))
    (he : ∀ x ∈ l, ∀ y ∈ l, x^d%p=y^d%p) : l.length≤d := by
  cases d with
  | zero => omega
  | succ d =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons a l =>
      obtain ⟨g,hg,e⟩ := drop hp (monomial (d+1)) a l dis (fun x hx =>
        he x (List.mem_cons_of_mem a hx) a List.mem_cons_self)
      exact Nat.succ_le_succ (zero_roots hp hg (List.pairwise_cons.mp dis).2 e)

/-! ## Powers -/

def P (n : Nat) := n*(2*n)^n-1

theorem powNd {p a : Nat} (hp : Pr p) (ha : ¬ p ∣ a) (n : Nat) : ¬ p ∣ a^n := by
  induction n with
  | zero =>
    rw [Nat.pow_zero]
    have := hp.1; simp [show p≠1 by omega]
  | succ n ih =>
    rw [Nat.pow_succ]
    intro h
    exact ha ((hp.2 _ _ h).resolve_left ih)

theorem powSame {p a b : Nat} (h : a%p=b%p) (n : Nat) : a^n%p=b^n%p := by
  rw [Nat.pow_mod, h, ←Nat.pow_mod]

theorem powers_gcd {a b p : Nat} (hp : Pr p) (ha : ¬ p ∣ a)
    {m n : Nat} (hm : a^m%p=b^m%p) (hn : a^n%p=b^n%p) :
    a^(m.gcd n)%p=b^(m.gcd n)%p := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases h : m=0
    · simpa [h] using hn
    rw [Nat.gcd_rec]
    apply ih _ (Nat.mod_lt n (by omega : 0<m)) _ hm
    have q := powSame hm (n/m)
    rw [←Nat.pow_mul, ←Nat.pow_mul] at q
    apply cancel hp (powNd hp ha (m*(n/m)))
    conv => rhs; rw [Nat.mul_mod,q,←Nat.mul_mod]
    rw [←Nat.pow_add,←Nat.pow_add,Nat.div_add_mod]
    exact hn

def smallPow (a n p : Nat) := ((a%p)^(n%(p-1)+(p-1)))%p

theorem reduceExp {a n p : Nat} (hp : Pr p) (hn : 0<n) :
    a^n%p=smallPow a n p := by
  have ph := hp.1
  unfold smallPow
  rw [←Nat.pow_mod]
  by_cases e : p ∣ a
  · have z : ∀ u : Nat, 0<u → a^u%p=0 := by
      intro u hu
      cases u with
      | zero => omega
      | succ u => rw [Nat.pow_succ]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd e _)
    rw [z n hn,z _ (by omega)]
  · have f := fermat hp e
    conv => lhs; arg 1; arg 2; rw [←Nat.mod_add_div n (p-1)]
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (a^(p-1)),f,Nat.one_pow,
      Nat.mod_eq_of_lt ph,Nat.mul_one,Nat.mod_mod,Nat.pow_add,Nat.mul_mod,f,Nat.mul_one,Nat.mod_mod]

theorem eqPow {p a b m n : Nat} (hp : Pr p) (hm : 0<m) (hn : 0<n)
    (h : a%p=b%p) (e : m%(p-1)=n%(p-1)) :
    a^m%p=b^n%p := by
  rw [reduceExp hp hm, reduceExp hp hn]
  unfold smallPow
  rw [h,e]

theorem raw {n : Nat} (hn : 0<n) : n*(2*n)^n=P n+1 := by
  have pos : 0<n*(2*n)^n := Nat.mul_pos hn (Nat.pow_pos (Nat.mul_pos (by decide : 0<2) hn))
  exact (Nat.sub_add_cancel pos).symm

theorem hit {n p : Nat} (hn : 0<n) (hp : 2<p) (h : p ∣ P n) :
    (2*n)^(n+1)%p=2 := by
  rw [Nat.pow_succ',Nat.mul_assoc,raw hn,Nat.mul_mod,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd h,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1<p),
    Nat.mod_eq_of_lt (by omega : 1<p),Nat.mul_one,Nat.mod_mod,Nat.mod_eq_of_lt hp]

theorem avoid {n p : Nat} (hn : 0<n) (hp : Pr p) :
    ¬p ∣ P n ↔ (n * smallPow (2*n) n p)%p ≠ 1 := by
  rw [←reduceExp hp hn,Nat.mul_mod_mod,raw hn]
  have ph := hp.1
  constructor
  · intro h eq
    have q : p ∣ (P n+1)-1 := by
      rw [← Nat.mod_add_div (P n+1) p,eq,Nat.add_sub_cancel_left]
      exact Nat.dvd_mul_right _ _
    exact h (by simpa using q)
  · intro e h
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.mod_eq_of_lt ph,Nat.zero_add,
      Nat.mod_eq_of_lt ph] at e
    exact e rfl

theorem keep {p a b : Nat} (hp : Pr p) (ha : 0<a) (hb : 0<b)
    (h : a%p=b%p) (e : a%(p-1)=b%(p-1)) (old : ¬ p ∣ P a) : ¬ p ∣ P b := by
  apply (avoid hb hp).mpr
  have t := (avoid ha hp).mp old
  unfold smallPow at *
  have eq : 2*a%p=2*b%p := by rw [Nat.mul_mod,h,←Nat.mul_mod]
  rw [Nat.mul_mod, h,eq,e,←Nat.mul_mod] at t
  exact t

/-! ## Prefix -/

/-- For each of the five positions the exponent has a fixed small part times
a factor coprime to every smaller positive integer, and each value avoids all
smaller primes. -/
def Good (N k : Nat) : Prop := 0<k ∧ ∀ i : Nat, i<5 →
    ∃ b : Nat, k+i+1=(6+i)*b ∧ ∀ m : Nat, 1<m → m<N →
      Nat.Coprime b m ∧ (Pr m → ¬m ∣ P (k+i))

def seed : Nat := 10054805

def testAt (i m : Nat) : Bool :=
  let n := seed+i
  decide (m≤1 ∨ (n+1=(6+i)*((n+1)/(6+i)) ∧ ((n+1)/(6+i)).gcd m=1 ∧
        (n * smallPow (2*n) n m)%m ≠ 1))

def preflight : Bool :=
  (List.range 5).all fun i => (List.range 46).all (testAt i)

theorem checked : preflight=true := by decide +kernel

theorem start : Good 46 seed := by
  have s : 0<seed := by decide
  refine ⟨s,?_⟩
  intro i hi
  have check (m : Nat) (hm : 1<m) (lt : m<46) :
      seed+i+1=(6+i)*((seed+i+1)/(6+i)) ∧ ((seed+i+1)/(6+i)).gcd m=1 ∧
        ((seed+i) * smallPow (2*(seed+i)) (seed+i) m)%m ≠ 1 := by
    have e := List.all_eq_true.mp (List.all_eq_true.mp checked i
      (List.mem_range.mpr hi)) m (List.mem_range.mpr lt)
    exact (of_decide_eq_true e).resolve_left (Nat.not_le_of_lt hm)
  refine ⟨_,(check 2 (by decide) (by decide)).1,?_⟩
  intro m hm hlt
  exact ⟨(check m hm hlt).2.1, fun hp =>
    (avoid (by omega : 0<seed+i) hp).mpr (check m hm hlt).2.2⟩

/-! ## Slice -/

theorem nd2 {n p : Nat} (hn : 0<n) (hp : 2<p) (h : p ∣ P n) :
    ¬p ∣ 2*n := by
  intro hd
  have e := hit hn hp h
  rw [Nat.pow_succ, Nat.mul_mod,Nat.mod_eq_zero_of_dvd hd,Nat.mul_zero,Nat.zero_mod] at e
  omega

theorem collapse {p k l i : Nat} (hp : Pr p) (hl : 45<p)
    (h1 : Good p k) (h2 : Good p l) (hi : i<5)
    (eq : k%(p-1)=l%(p-1)) (h : p ∣ P (k+i)) (e : p ∣ P (l+i)) :
    (2*(k+i))^(6+i)%p=(2*(l+i))^(6+i)%p := by
  have hk := h1.1
  have hm := h2.1
  obtain ⟨b,eb,hb⟩ := h1.2 i hi
  have cn := (hb (p-1) (by omega) (by omega)).1
  have n1 := nd2 (by omega : 0<k+i) (by omega : 2<p) h
  have n2 := nd2 (by omega : 0<l+i) (by omega : 2<p) e
  have same : (2*(k+i))^(k+i+1)%p=(2*(l+i))^(k+i+1)%p := by
    rw [hit (by omega) (by omega) h]
    exact (hit (by omega) (by omega) e).symm.trans (eqPow hp (by omega) (by omega)
      rfl (Nat.add_mod_eq_add_mod_right 1 (Nat.add_mod_eq_add_mod_right i eq.symm)))
  have d := powers_gcd hp n1 same ((fermat hp n1).trans (fermat hp n2).symm)
  rw [eb, cn.gcd_mul_right_cancel] at d
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left (6+i) (p-1)
  have du := powSame d u
  rwa [←Nat.pow_mul,←Nat.pow_mul,←hu] at du

theorem injectPlus {x y p : Nat} (h : Apart p x y) (i : Nat) :
    Apart p (x+i) (y+i) := by
  intro he
  have q := Nat.add_mod_eq_add_mod_right (p-i%p) he
  have lt : i%p≤p ∨ p=0 := by
    by_cases hz : p=0
    · exact Or.inr hz
    · exact Or.inl (Nat.le_of_lt (Nat.mod_lt i (by omega)))
  rcases lt with lt|lt
  · have r (m : Nat) : (m+i+(p-i%p))%p=m%p := by
      rw [← Nat.mod_add_mod (m+i), ← Nat.add_mod_mod m i, Nat.mod_add_mod, Nat.add_assoc,
        Nat.add_sub_of_le lt, Nat.add_mod_right]
    rw [r x,r y] at q
    exact h q
  · subst p
    simp at he
    exact h (by rw [he])

theorem sieved {p i : Nat} (hp : Pr p) (hl : 45<p)
    (hi : i<5) {l : List Nat} (dis : l.Pairwise (Apart p))
    (hg : ∀ x ∈ l, Good p x) (same : ∀ x ∈ l, ∀ y ∈ l, x%(p-1)=y%(p-1))
    (all : ∀ x ∈ l, p ∣ P (x+i)) : l.length≤6+i := by
  let F := fun x => 2*(x+i)
  have nd : ¬p ∣ 2 := fun e => Nat.not_le_of_gt (by omega : 2<p) (Nat.le_of_dvd (by decide) e)
  have cut : (l.map F).Pairwise (Apart p) :=
    List.pairwise_map.mpr (dis.imp (fun h e => injectPlus h i (cancel hp nd e)))
  have r : ∀ x ∈ l.map F, ∀ y ∈ l.map F, x^(6+i)%p=y^(6+i)%p := by
    intro x hx y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hy
    exact collapse hp hl (hg k hk) (hg m hm) hi (same k hk m hm) (all k hk) (all m hm)
  simpa using roots hp (by omega : 0<6+i) cut r

theorem throwOne {p i : Nat} {l : List Nat} (dis : l.Pairwise (Apart p))
    (all : ∀ x ∈ l, p ∣ x+i+1) : l.length≤1 := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons b l =>
      have ne := (List.pairwise_cons.mp dis).1 b List.mem_cons_self
      exact False.elim (injectPlus (injectPlus ne i) 1
        ((Nat.mod_eq_zero_of_dvd (all a List.mem_cons_self)).trans
        (Nat.mod_eq_zero_of_dvd (all b (List.mem_cons_of_mem a List.mem_cons_self))).symm))

theorem parts (l : List Nat) (f : Nat → Bool) :
    (l.filter f).length+(l.filter (fun n => !(f n))).length=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : f x <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_true, if_false,List.length_cons] <;> omega

theorem cutTwo {p i : Nat} (hp : Pr p) (hl : 45<p)
    (hi : i<5) {l : List Nat} (dis : l.Pairwise (Apart p))
    (hg : ∀ x ∈ l, Good p x) (same : ∀ x ∈ l, ∀ y ∈ l, x%(p-1)=y%(p-1)) :
    ∃ s : List Nat, s ⊆ l ∧ s.Pairwise (Apart p) ∧
      (∀ x ∈ s, (¬p ∣ x+i+1) ∧ ¬p ∣ P (x+i)) ∧ l.length≤s.length+(7+i) := by
  let f := fun x => decide (p ∣ x+i+1)
  let g := fun x => decide (p ∣ P (x+i))
  let t := l.filter (fun x => !(f x))
  let s := t.filter (fun x => !(g x))
  have sub : t ⊆ l := fun {_} h => (List.mem_filter.mp h).1
  have sub' : s ⊆ t := fun {_} h => (List.mem_filter.mp h).1
  have dd : t.Pairwise (Apart p) := dis.filter _
  refine ⟨s, fun {_} h => sub (sub' h), dd.filter _, ?_, ?_⟩
  · intro x hx
    have h1 := (List.mem_filter.mp (sub' hx)).2
    have h2 := (List.mem_filter.mp hx).2
    simp [f] at h1
    simp [g] at h2
    exact ⟨h1,h2⟩
  · have e := throwOne (i:=i) (dis.filter f) (fun x hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2)
    have b : t.filter g ⊆ l := fun {_} h => sub (List.mem_filter.mp h).1
    have c := sieved hp hl hi (dd.filter g) (fun x h => hg x (b h))
      (fun x h y e => same x (b h) y (b e)) (fun x h =>
      of_decide_eq_true (List.mem_filter.mp h).2)
    have h1 : (l.filter f).length+t.length=l.length := parts l f
    have h2 : (t.filter g).length+s.length=t.length := parts t g
    omega

/-! ## Lift -/

def fac : Nat → Nat
| 0 => 1
| n+1 => (n+1)*fac n

theorem facPos (n : Nat) : 0<fac n := by
  induction n with
  | zero => decide
  | succ n ih => rw [fac]; exact Nat.mul_pos (by omega) ih

theorem facDvd {d n : Nat} (hd : 0<d) (h : d≤n) : d ∣ fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    rcases Nat.eq_or_lt_of_le h with e|e
    · subst d
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

theorem top {p n : Nat} (hp : Pr p) (h : n<p) : ¬ p ∣ fac n := by
  induction n with
  | zero => rw [fac]; have := hp.1; simp [show p≠1 by omega]
  | succ n ih =>
    rw [fac]
    intro dvd
    have d := (hp.2 _ _ dvd).resolve_right (ih (by omega))
    exact Nat.not_le_of_gt h (Nat.le_of_dvd (by omega) d)

def span (N : Nat) := fac (N-1)*fac (N-1)

theorem spanDvd {d N : Nat} (hd : 0<d) (h : d<N) : d ∣ span N :=
  Nat.dvd_mul_right_of_dvd (facDvd hd (by omega)) _

theorem shift {x m r : Nat} (h : m ∣ r) : (x+r)%m=x%m := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.add_mul_mod_self_left]

theorem periodic {N k : Nat} (hN : 45<N) (good : Good N k) (t : Nat) :
    Good N (k+span N*t) := by
  have hk := good.1
  refine ⟨by omega,?_⟩
  intro i hi
  obtain ⟨b,eb,hb⟩ := good.2 i hi
  obtain ⟨u,eu⟩ := facDvd (d:=6+i) (n:=N-1) (by omega) (by omega)
  let W := u*(fac (N-1)*t)
  have ew : span N*t=(6+i)*W := by
    unfold W span
    rw [Nat.mul_assoc, ←Nat.mul_assoc (6+i), ←eu]
  refine ⟨b+W, by rw [Nat.mul_add, ←ew, ←eb]; omega, ?_⟩
  intro m hm lt
  obtain ⟨co,sv⟩ := hb m hm lt
  have vd : m ∣ W := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (facDvd (by omega) (by omega)) _) _
  constructor
  · change Nat.gcd (b+W) m=1
    rw [Nat.gcd_comm,Nat.gcd_rec,shift vd, ←Nat.gcd_rec, Nat.gcd_comm]
    exact co.gcd_eq_one
  · intro hp
    have mod1 (d : Nat) (pd : 0<d) (sd : d<N) :
        (k+i)%d=(k+span N*t+i)%d := by
      rw [show k+span N*t+i = (k+i)+span N*t by omega]
      exact (shift (Nat.dvd_mul_right_of_dvd (spanDvd pd sd) _)).symm
    exact keep hp (by omega) (by omega) (mod1 _ (by omega) lt) (mod1 _ (by omega) (by omega)) (sv hp)

theorem pool {p k : Nat} (h : 45<p) (hp : Pr p) (good : Good p k) :
    ∃ l : List Nat, l.length=46 ∧ l.Pairwise (Apart p) ∧ (∀ x ∈ l, Good p x) ∧
      ∀ x ∈ l, ∀ y ∈ l, x%(p-1)=y%(p-1) := by
  let f := fun t => k+span p*t
  have nd : ¬p ∣ span p := by
    intro d
    have q := top hp (by omega : p-1<p)
    exact q ((hp.2 _ _ d).resolve_left q)
  refine ⟨(List.range 46).map f, by simp, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=46))
    intro a b ha hb ne
    have e : Apart p (span p*a) (span p*b) := by
      intro he
      have low := List.mem_range.mp ha
      have low' := List.mem_range.mp hb
      have q := cancel hp nd he
      rw [Nat.mod_eq_of_lt (by omega : a<p), Nat.mod_eq_of_lt (by omega : b<p)] at q
      exact ne q
    simpa only [f,Nat.add_comm k] using injectPlus e k
  · intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    exact periodic h good t
  · intro x hx y hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    have g (v : Nat) : f v%(p-1)=k%(p-1) :=
      shift (Nat.dvd_mul_right_of_dvd (spanDvd (by omega) (by omega)) _)
    exact (g t).trans (g u).symm

def cost : Nat → Nat
| 0 => 0
| n+1 => cost n + (7+n)

theorem many {p : Nat} (hp : Pr p) (hl : 45<p)
    {l : List Nat} (dis : l.Pairwise (Apart p))
    (hg : ∀ x ∈ l, Good p x) (same : ∀ x ∈ l, ∀ y ∈ l, x%(p-1)=y%(p-1))
    (j : Nat) (hj : j≤5) :
    ∃ s : List Nat, s ⊆ l ∧ s.Pairwise (Apart p) ∧
      (∀ x ∈ s, ∀ i : Nat, i<j → (¬p ∣ x+i+1) ∧ ¬p ∣ P (x+i)) ∧
      l.length≤s.length+cost j := by
  induction j with
  | zero => exact ⟨l,fun {_} h => h, dis,by intro x hx i hi; omega, Nat.le_refl _⟩
  | succ j ih =>
    obtain ⟨s,sub,ds,cl,card⟩ := ih (by omega)
    obtain ⟨t,sub',dt,cl',card'⟩ := cutTwo hp hl (show j<5 by omega) ds
      (fun x h => hg x (sub h)) (fun x h y e => same x (sub h) y (sub e))
    refine ⟨t,fun {_} h => sub (sub' h),dt,?_,?_⟩
    · intro x hx i hi
      rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|e
      · exact cl' x hx
      · exact cl x (sub' hx) i e
    · rw [cost]
      omega

/-! ## Run -/

theorem extend {N k : Nat} (hn : 45<N) (gd : Good N k)
    (block : Pr N → ∀ i : Nat, i<5 → (¬ N ∣ k+i+1) ∧ ¬ N ∣ P (k+i)) :
    Good (N+1) k := by
  refine ⟨gd.1,?_⟩
  intro i hi
  obtain ⟨b,e,h⟩ := gd.2 i hi
  refine ⟨b,e,?_⟩
  intro m h1 h2
  rcases Nat.eq_or_lt_of_le (show m≤N by omega) with rfl|lt
  · refine ⟨?_,fun prime => (block prime i hi).2⟩
    by_cases hp : Pr m
    · have no := (block hp i hi).1
      rw [e] at no
      have pos := Nat.gcd_pos_of_pos_right b (by omega : 0<m)
      by_cases x : 1<b.gcd m
      · have t := primeDivisor hp (Nat.gcd_dvd_right b m) x
        have r := Nat.gcd_dvd_left b m
        rw [t] at r
        exact False.elim (no (Nat.dvd_mul_left_of_dvd r _))
      · exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
    · obtain ⟨d,dd,dv,irrD⟩ := minDiv h1
      have ne : d≠m := by
        intro eq
        subst d
        exact hp (irr h1 irrD)
      have lt := Nat.le_of_dvd (by omega : 0<m) dv
      obtain ⟨r,er⟩ := dv
      have r1 : 1<r := by
        by_cases x : r=0
        · rw [x,Nat.mul_zero] at er; omega
        by_cases y : r=1
        · rw [y,Nat.mul_one] at er; omega
        omega
      have rt := Nat.mul_lt_mul_of_pos_right dd (by omega : 0<r)
      rw [Nat.one_mul,←er] at rt
      have cd := (h d dd (by omega)).1
      have cr := (h r r1 rt).1
      rw [er]
      exact cd.mul_right cr
  · exact h m h1 lt

theorem step {N k : Nat} (hn : 45<N) (gd : Good N k) : ∃ t, Good (N+1) t := by
  by_cases p : Pr N
  · obtain ⟨l,card,ds,hg,same⟩ := pool hn p gd
    obtain ⟨s,sub,_,hs,more⟩ := many p hn ds hg same 5 (by decide)
    have c : cost 5=45 := by decide
    cases s with
    | nil => rw [List.length_nil,card,c] at more; omega
    | cons t s =>
      exact ⟨t,extend hn (hg t (sub List.mem_cons_self))
        (fun _ => hs t List.mem_cons_self)⟩
  · exact ⟨k,extend hn gd (fun h => False.elim (p h))⟩

theorem goodAt (N : Nat) (h : 46≤N) : ∃ k, Good N k := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=45
    · subst n
      exact ⟨seed,start⟩
    · obtain ⟨k,hk⟩ := ih (by omega)
      exact step (by omega) hk

/-- All five values on an infinite arithmetic progression avoid every prime
up through the given cutoff. The modulus and start are independent of j. -/
theorem five (Y : Nat) :
    ∃ a d : Nat, 0<a ∧ 0<d ∧ ∀ j i : Nat, i<5 →
      ∀ p : Nat, Pr p → p≤Y → ¬p ∣ P (a+d*j+i) := by
  obtain ⟨a,g⟩ := goodAt (Y+46) (by omega)
  refine ⟨a,span (Y+46), g.1, Nat.mul_pos (facPos _) (facPos _),?_⟩
  intro j i hi p hp py
  obtain ⟨_,_,h⟩ := (periodic (by omega) g j).2 i hi
  exact (h p hp.1 (by omega)).2 hp

theorem compositeClass {n : Nat} (e : n%6=4) : 3 ∣ P n ∧ 3<P n := by
  have hn : 0<n := by omega
  have q : (2*n)^n%3=1 := by
    obtain ⟨v,hv⟩ : ∃ v, n=v*2 := ⟨n/2,by omega⟩
    rw [Nat.pow_mod,show 2*n%3=2 by omega,hv,Nat.mul_comm v 2,Nat.pow_mul,Nat.pow_mod]
    simp
  have w : P n%3=0 := by
    have y : (P n+1)%3=1 := by
      rw [←raw hn,Nat.mul_mod,q,Nat.mul_one,Nat.mod_mod]
      omega
    omega
  have hh : 1 < (2*n)^n := by
    have lo : 1≤n := by omega
    have z := Nat.pow_le_pow_right (by omega : 0<2*n) lo
    rw [Nat.pow_one] at z
    omega
  have v := Nat.mul_lt_mul_of_pos_left hh hn
  rw [Nat.mul_one,raw hn] at v
  exact ⟨Nat.dvd_of_mod_eq_zero w,by omega⟩

/-- No block of six consecutive indices can have this property even for
the prime 3. -/
theorem six (k : Nat) : ∃ i : Nat, i<6 ∧ 3 ∣ P (k+i) ∧ 3<P (k+i) := by
  exact ⟨(10-k%6)%6,by omega,compositeClass (by omega)⟩

/-! ## Period -/

theorem cancelCo {p a x y : Nat} (ha : Nat.Coprime p a)
    (h : (a*x)%p = (a*y)%p) : x%p=y%p := by
  have one (x y : Nat) (l : y≤x) (e : (a*x)%p=(a*y)%p) : x%p=y%p := by
    have dv : p ∣ a*(x-y) := by
      rw [Nat.mul_sub]
      have eq := Nat.mod_add_div (a*x) p
      have eq' := Nat.mod_add_div (a*y) p
      rw [←eq,←eq',e,Nat.add_sub_add_left,←Nat.mul_sub]
      exact Nat.dvd_mul_right _ _
    obtain ⟨k,hk⟩ := ha.dvd_of_dvd_mul_left dv
    rw [show x=y+p*k by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total y x with l|l
  · exact one x y l h
  · exact (one y x l h.symm).symm

theorem unitPeriod {a m : Nat} (hm : 1<m) (co : Nat.Coprime m a) :
    ∃ t, 0<t ∧ a^t%m=1 := by
  apply Classical.byContradiction
  intro bad
  have unique {u v : Nat} (ne : u≠v) (e : a^u%m=a^v%m) : False := by
    have lt (i j : Nat) (l : i<j) (q : a^i%m=a^j%m) : False := by
      have w := cancelCo (co.pow_right i) (x:=1) (y:=a^(j-i)) (by
        rw [Nat.mul_one, ←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt l)]
        exact q)
      exact bad ⟨j-i,by omega,w.symm.trans (Nat.mod_eq_of_lt hm)⟩
    rcases Nat.lt_or_gt_of_ne ne with l|l
    · exact lt u v l e
    · exact lt v u l e.symm
  let l := List.range (m+1)
  let f := fun n => a^n%m
  have nd : (l.map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_range (n:=m+1)).imp (fun ne e => unique ne e))
  have sub : l.map f ⊆ List.range m := by
    intro x hx
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have q := nd.length_le_of_subset sub
  simp [l] at q; omega

theorem rising {m n : Nat} (hm : 0<m) (h : m<n) : P m<P n := by
  have e := Nat.mul_lt_mul_of_pos_right h (by
    exact Nat.pow_pos (Nat.mul_pos (by decide : 0<2) hm) : 0<(2*m)^m)
  have u : (2*m)^m ≤ (2*n)^n := Nat.le_trans
    (Nat.pow_le_pow_left (by omega : 2*m≤2*n) _) (Nat.pow_le_pow_right (by omega) (by omega))
  have w := Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left n u)
  rw [raw hm,raw (by omega)] at w
  omega

theorem above {n : Nat} (h : 1<n) : 1<P n := by
  have x : 1<P 2 := by decide
  by_cases n2 : n=2
  · rwa [n2]
  · exact Nat.lt_trans x (rising (by decide : 0<2) (by omega))

theorem coBase {n : Nat} (hn : 0<n) : Nat.Coprime (P n) (2*n) := by
  have dv : 2*n ∣ P n+1 := by
    rw [←raw hn]
    exact Nat.dvd_mul_left_of_dvd (by
      obtain ⟨j,hj⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
      rw [hj,Nat.pow_succ']
      exact Nat.dvd_mul_right _ _) _
  have w : Nat.Coprime (P n) (P n+1) := by
    change Nat.gcd (P n) (P n+1)=1
    rw [Nat.add_comm (P n),Nat.gcd_add_self_right,Nat.gcd_one_right]
  exact Nat.Coprime.coprime_dvd_right dv w

theorem fixed {n : Nat} (h : 1<n) :
    ∃ r : Nat, 0<r ∧ ∀ t : Nat, r ∣ t → ∃ u, P (n+t) = P n * (1 + P n*u) := by
  have v := above h
  let m := (P n)^2
  have lt : P n+1<m := by
    have f := Nat.mul_le_mul_left (P n) v
    unfold m
    rw [Nat.pow_two]
    omega
  have hm : 1<m := by omega
  obtain ⟨q,pq,unit⟩ := unitPeriod hm ((coBase (by omega : 0<n)).pow_left 2)
  refine ⟨m*q,Nat.mul_pos (by omega) pq,?_⟩
  intro t ht
  have e : (n+t)%m=n%m := shift (Nat.dvd_trans (Nat.dvd_mul_right _ _) ht)
  have et : (2*n)^t%m=1 := by
    obtain ⟨u,eu⟩ := Nat.dvd_trans (Nat.dvd_mul_left q m) ht
    rw [eu,Nat.pow_mul,Nat.pow_mod,unit,Nat.one_pow,Nat.mod_eq_of_lt hm]
  have b : (2*(n+t))%m=(2*n)%m := by rw [Nat.mul_mod,e,←Nat.mul_mod]
  have val : (P (n+t)+1)%m=P n+1 := by
    rw [←raw (by omega : 0<n+t),Nat.mul_mod,e,powSame b,Nat.pow_add,Nat.mul_mod ((2*n)^n),
      et,Nat.mul_one,Nat.mod_mod,←Nat.mul_mod,raw (by omega),Nat.mod_eq_of_lt lt]
  have z := Nat.mod_add_div (P (n+t)+1) m
  rw [val] at z
  refine ⟨(P (n+t)+1)/m,?_⟩
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_two]
  unfold m at *
  omega

/-! ## Tuples -/

def Has (m w : Nat) : Prop := ∃ l : List Nat, l.length=m ∧ l.Nodup ∧
  ∀ p ∈ l, Pr p ∧ p ∣ w

theorem expand {m v w : Nat} (inc : v<w) (old : Has m v)
    (e : ∃ u, w=v*(1+v*u)) : Has (m+1) w := by
  obtain ⟨l,len,nd,good⟩ := old
  obtain ⟨u,rfl⟩ := e
  have lo : 1<1+v*u := by
    by_cases z : v*u=0
    · rw [z,Nat.add_zero,Nat.mul_one] at inc; omega
    omega
  obtain ⟨q,qp,dv,irrQ⟩ := minDiv lo
  have prime := irr qp irrQ
  have fresh : q ∉ l := by
    intro x
    have z := Nat.dvd_mul_right_of_dvd (good q x).2 u
    have d := Nat.dvd_sub dv z
    rw [Nat.add_sub_cancel] at d
    have := Nat.dvd_one.mp d;omega
  refine ⟨q::l, by rw [List.length_cons,len],List.nodup_cons.mpr ⟨fresh,nd⟩,?_⟩
  intro p h
  rcases List.mem_cons.mp h with eq|hin
  · subst p
    exact ⟨prime,Nat.dvd_mul_left_of_dvd dv _⟩
  · exact ⟨(good p hin).1,Nat.dvd_mul_right_of_dvd (good p hin).2 _⟩

theorem joint {a : Nat} (sa : 1<a) (n : Nat) :
    ∃ r, 0<r ∧ ∀ i, i<n → ∀ t : Nat, r ∣ t →
      ∃ u, P (a+t+i)=P (a+i)*(1+P (a+i)*u) := by
  induction n with
  | zero => exact ⟨1,by decide,by intro i h;omega⟩
  | succ n ih =>
    obtain ⟨r,hr,prev⟩ := ih
    obtain ⟨s,hs,now⟩ := fixed (show 1<a+n by omega)
    refine ⟨r*s,Nat.mul_pos hr hs,?_⟩
    intro i hi t d
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|lt
    · rw [show a+t+i=a+i+t by omega]
      exact now t (Nat.dvd_trans (Nat.dvd_mul_left _ _) d)
    · exact prev i lt t (Nat.dvd_trans (Nat.dvd_mul_right _ _) d)

/-- No integer from 2 through Y, prime or composite, divides any of these five. -/
def Avoids (Y k : Nat) : Prop :=
   ∀ i : Nat, i<5 → ∀ q : Nat, 1<q → q≤Y → ¬q ∣ P (k+i)

theorem rich (Y m : Nat) : ∃ a d, 1<a ∧ 0<d ∧ (∀ j : Nat, Avoids Y (a+d*j)) ∧
    ∀ i : Nat, i<5 → Has m (P (a+i)) := by
  induction m with
  | zero =>
    obtain ⟨a,d,ha,hd,h⟩ := five Y
    refine ⟨a+d,d, by omega, hd,?_,?_⟩
    · intro j i hi q hq le dv
      obtain ⟨p,hp,pq,pr⟩ := minDiv hq
      have pl := Nat.le_of_dvd (by omega : 0<q) pq
      have e := h (j+1) i hi p (irr hp pr) (by omega)
      rw [Nat.mul_succ,show a+(d*j+d)+i=a+d+d*j+i by omega] at e
      exact e (Nat.dvd_trans pq dv)
    · intro i _
      exact ⟨[],rfl,List.nodup_nil,by simp⟩
  | succ m ih =>
    obtain ⟨a,d,ha,hd,all,old⟩ := ih
    obtain ⟨r,hr,period⟩ := joint ha 5
    have hs := Nat.mul_pos hd hr
    refine ⟨a+d*r,d,by omega,hd,?_,?_⟩
    · intro j
      rw [Nat.add_assoc, ←Nat.mul_add]
      exact all (r+j)
    · intro i hi
      exact expand (rising (by omega) (by omega)) (old i hi)
        (period i hi (d*r) (Nat.dvd_mul_left _ _))

/-- For every finite cutoff and every prescribed number of factors, there
is a positive arithmetic progression of five-runs avoiding the cutoff.
At each position a fixed list of distinct large primes divides every
value, uniformly over the progression. -/
theorem fiveRich (Y m : Nat) :
    ∃ a d : Nat, 1<a ∧ 0<d ∧ (∀ j, Avoids Y (a+d*j)) ∧
      ∀ i : Nat, i<5 → ∃ l : List Nat, l.length=m ∧ l.Nodup ∧
        ∀ p ∈ l, Pr p ∧ Y<p ∧ ∀ j : Nat, p ∣ P (a+d*j+i) := by
  obtain ⟨a,d,ha,hd,all,old⟩ := rich Y m
  obtain ⟨r,hr,period⟩ := joint ha 5
  refine ⟨a,d*r,ha,Nat.mul_pos hd hr,?_,?_⟩
  · intro j
    rw [Nat.mul_assoc]
    exact all (r*j)
  · intro i hi
    obtain ⟨l,len,nd,g⟩ := old i hi
    refine ⟨l,len,nd,?_⟩
    intro p hp
    obtain ⟨prime,dv⟩ := g p hp
    refine ⟨prime,?_,?_⟩
    · apply Nat.lt_of_not_ge
      intro le
      have h := all 0 i hi p prime.1 le
      rw [Nat.mul_zero,Nat.add_zero] at h
      exact h dv
    · intro j
      obtain ⟨u,e⟩ := period i hi (d*r*j) (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _)
      rw [e]
      exact Nat.dvd_mul_right_of_dvd dv _

/-- A formulation using no custom primality, roughness or value predicate.
In every progression below each of the five positions has at least m fixed
distinct prime divisors above Y, yet no divisor between 2 and Y at all.
No length-six block works even for Y = 3. -/
theorem optimal (Y m : Nat) :
    (∃ a d : Nat, 1<a ∧ 0<d ∧
      (∀ j i : Nat, i<5 → ∀ v : Nat, 1<v → v≤Y →
         ¬v ∣ (a+d*j+i)*(2*(a+d*j+i))^(a+d*j+i)-1) ∧
      ∀ i : Nat, i<5 → ∃ l : List Nat, l.length=m ∧ l.Nodup ∧
        ∀ p ∈ l, (1<p ∧ ∀ b : Nat, 1<b → b ∣ p → b=p) ∧ Y<p ∧
          ∀ j : Nat, p ∣ (a+d*j+i)*(2*(a+d*j+i))^(a+d*j+i)-1) ∧
    (∀ k : Nat, ∃ i : Nat, i<6 ∧ 3 ∣ (k+i)*(2*(k+i))^(k+i)-1 ∧
      3 < (k+i)*(2*(k+i))^(k+i)-1) := by
  refine ⟨?_,six⟩
  obtain ⟨a,d,ha,hd,av,top⟩ := fiveRich Y m
  refine ⟨a,d,ha,hd,av,?_⟩
  intro i hi
  obtain ⟨l,le,nd,good⟩ := top i hi
  refine ⟨l,le,nd,?_⟩
  intro p hp
  obtain ⟨pr,lt,dv⟩ := good p hp
  exact ⟨⟨pr.1,fun _ b e => primeDivisor pr e b⟩,lt,dv⟩

#print axioms five
#print axioms six
#print axioms fiveRich
#print axioms optimal
end Rough23
