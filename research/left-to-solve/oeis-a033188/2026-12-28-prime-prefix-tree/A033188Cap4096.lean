import Init

/- Original general Init tools are adapted from the earlier science-prince A033188 Gap21 recovery (F22, R19, Gap21, Window). The new prime-witness checker is in A033188ExactFinite. -/
namespace F22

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

#print axioms fermat

def mp (p : Nat) : Nat → Nat → Nat → Nat
| 0, _, _ => 1%p
| k+1, x, n =>
  (if n%2 = 0 then 1 else x) * mp p k (x*x%p) (n/2) % p

theorem fast (p k x n : Nat) (h : n < 2^k) : mp p k x n = x^n%p := by
  induction k generalizing x n with
  | zero =>
    have : n=0 := by simp at h; omega
    subst n; simp [mp]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [mp, ih _ _ (by omega), ← Nat.pow_mod (x*x) _ p, Nat.mul_mod_mod]
    split
    · rw [Nat.one_mul,← Nat.pow_two,← Nat.pow_mul,show 2*(n/2)=n by omega]
    · rw [← Nat.pow_two,← Nat.pow_mul,← Nat.pow_succ',show (2*(n/2)).succ=n by omega]


end F22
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

end F22
namespace R19
open F22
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

end R19
open F22
namespace Gap21
def witness (p D k q s : Nat) := 0<s ∧ s≤q-p ∧ (s*(D*k))%q=p

theorem inv {a p q : Nat} (hq : Pr q) (ha : ¬ q ∣ a) (hp : p<q) :
    ((p*a^(q-2)%q)*a)%q=p := by
  have hq1 := hq.1
  rw [Nat.mod_mul_mod,Nat.mul_assoc,← Nat.pow_succ,show (q-2).succ=q-1 by omega,
    Nat.mul_mod,fermat hq ha,Nat.mul_one,Nat.mod_mod,Nat.mod_eq_of_lt hp]

def nextk (p D q s : Nat) := p*(s*D)^(q-2)%q

theorem reverse {p D k q s : Nat} (hp : 0<p) (hpq : p<q) (hq : Pr q)
    (hkp : k<p) (e : witness p D k q s) : nextk p D q s = k := by
  have a : ¬q ∣ s*D := by
    intro v
    have hv := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd v k)
    rw [Nat.mul_assoc,e.2.2] at hv
    omega
  have b := inv hq a hpq
  have d := cancel hq a (x:=nextk p D q s) (y:=k) (by
    rw [Nat.mul_comm (s*D),Nat.mul_assoc s,e.2.2]
    exact b)
  rw [Nat.mod_eq_of_lt (show k<q by omega)] at d
  unfold nextk at *
  rwa [Nat.mod_mod] at d

def Product (isP : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n+1 => Product isP n * (if isP (n+1) then n+1 else 1)

end Gap21
open Gap21 F22 R19
namespace Window
noncomputable def isp (n : Nat) : Bool := by
  classical
  exact decide (Pr n)
noncomputable def primorial (n : Nat) := Product isp n

end Window
open F22 R19 Gap21
namespace A033188ExactFinite

/-- Trial division through C, with checked soundness below (C+1)^2. -/
def primeT (C n : Nat) : Bool :=
  decide (1<n) && (List.range' 2 (C-1)).all (fun d => decide (n≤d ∨ n%d≠0))

theorem primeT_iff (C n : Nat) (hC : 2≤C) (hn : n<(C+1)*(C+1)) :
    primeT C n=true ↔ Pr n := by
  simp only [primeT,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,t⟩
    have L (d : Nat) (hd : 1<d) (dv : d ∣ n) (neq : d≠n) : C<d := by
      by_cases le : d≤C
      · have mm : d ∈ List.range' 2 (C-1) :=
          List.mem_range'.mpr ⟨d-2,by omega,by omega⟩
        have hz := (t d mm).resolve_right (by simp [Nat.mod_eq_zero_of_dvd dv])
        have := Nat.le_of_dvd (by omega : 0<n) dv
        omega
      · omega
    apply irr h
    intro d hd dv
    by_cases eq : d=n
    · exact eq
    have lo := L d hd dv eq
    obtain ⟨j,hj⟩ := dv
    have hj1 : 1<j := by
      by_cases h0 : j=0
      · rw [h0,Nat.mul_zero] at hj;omega
      by_cases h1 : j=1
      · rw [h1,Nat.mul_one] at hj;omega
      omega
    have hj2 := Nat.mul_lt_mul_of_pos_right hd (by omega : 0<j)
    rw [Nat.one_mul] at hj2
    have hi := L j hj1 ⟨d,hj.trans (Nat.mul_comm _ _)⟩ (by omega)
    have := Nat.mul_le_mul (show C+1≤d by omega) (show C+1≤j by omega)
    omega
  · intro h
    refine ⟨h.1,?_⟩
    intro d hd
    obtain ⟨i,hi,e⟩ := List.mem_range'.mp hd
    by_cases z : n%d=0
    · have := primeDivisor h (Nat.dvd_of_mod_eq_zero z) (by omega)
      omega
    · exact Or.inr z

theorem align (C n : Nat) (hC : 2≤C) (hn : n<(C+1)*(C+1)) :
    Product (primeT C) n = Window.primorial n := by
  unfold Window.primorial
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Product,Product,ih (by omega)]
    have eq : primeT C (n+1)=Window.isp (n+1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Window.isp,decide_eq_true_eq]
      exact primeT_iff _ _ hC hn
    rw [eq]

/-- The literal registered modular witness, with the native model's primes. -/
def Good (p D j q : Nat) : Prop :=
  Pr q ∧ p<q ∧ q<p+D ∧ ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p

def noMiss (p D j q : Nat) : Bool :=
  let c := ((D%q)*j)%q
  (List.range' 1 (q-p)).all (fun s => decide ((s*c)%q≠p))

theorem noMiss_sound {p D j q : Nat} (h : noMiss p D j q = true) :
    ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p := by
  intro s hs ht
  have hm : s ∈ List.range' 1 (q-p) :=
     List.mem_range'.mpr ⟨s-1,by omega,by omega⟩
  simp only [noMiss,List.all_eq_true,decide_eq_true_eq] at h
  specialize h s hm
  rw [Nat.mul_mod_mod,Nat.mul_left_comm s (D%q) j,Nat.mod_mul_mod,
    Nat.mul_left_comm D s j] at h
  exact h

def fastK (b p D q s : Nat) := (p * mp q b (s*(D%q)) (q-2))%q

theorem fastK_eq (b p D q s : Nat) (hq : q<2^b) :
    fastK b p D q s = nextk p D q s := by
  unfold fastK nextk
  rw [fast _ _ _ _ (by omega),Nat.mul_mod_mod]
  rw [Nat.mul_mod p ((s*(D%q))^(q-2)) q, Nat.mul_mod p ((s*D)^(q-2)) q,
    Nat.pow_mod (s*(D%q)) (q-2) q, Nat.pow_mod (s*D) (q-2) q]
  simp only [Nat.mul_mod_mod]

def witnessHead (C p D q : Nat) : Bool :=
  decide (p<q ∧ q<p+D ∧ q<(C+1)*(C+1)) && primeT C q

theorem witnessHead_sound {C p D q : Nat} (hC : 2≤C)
    (h : witnessHead C p D q = true) : Pr q ∧ p<q ∧ q<p+D := by
  simp only [witnessHead,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(primeT_iff _ _ hC h.1.2.2).mp h.2,h.1.1,h.1.2.1⟩

def row (C b p D q r t : Nat) : Bool :=
  decide (q<2^b) &&
  witnessHead C p D q && witnessHead C p D r && witnessHead C p D t &&
  (List.range' 1 (q-p)).all (fun s =>
    let j := fastK b p D q s
    decide (j=0 ∨ p≤j) || noMiss p D j r || noMiss p D j t)

theorem row_sound {C b p D q r t : Nat} (hC : 2≤C) (hp : 0<p)
    (h : row C b p D q r t = true) :
    ∀ j, 0<j → j<p → ∃ q, Good p D j q := by
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hqB,hq⟩,hr⟩,ht⟩,hh⟩ := h
  have q0 := witnessHead_sound hC hq
  intro j hj hjp
  by_cases G : ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p
  · exact ⟨q,q0.1,q0.2.1,q0.2.2,G⟩
  · obtain ⟨s,hs,hsp,he⟩ : ∃ s, 0<s ∧ s≤q-p ∧ (s*(D*j))%q=p := by
      apply Classical.byContradiction
      intro H
      apply G
      exact fun s hs hsp he => H ⟨s,hs,hsp,he⟩
    have u := hh s (List.mem_range'.mpr ⟨s-1,by omega,by omega⟩)
    simp only [fastK_eq b p D q s hqB,reverse hp q0.2.1 q0.1 hjp ⟨hs,hsp,he⟩,
      Bool.or_eq_true,decide_eq_true_eq] at u
    rcases u with (v|v)|v
    · omega
    · have c := witnessHead_sound hC hr
      exact ⟨r,c.1,c.2.1,c.2.2,noMiss_sound v⟩
    · have c := witnessHead_sound hC ht
      exact ⟨t,c.1,c.2.1,c.2.2,noMiss_sound v⟩

def Claim (p : Nat) : Prop :=
  ∀ j, 0<j → j<p → ∃ q, Good p (Window.primorial (p-1)) j q

end A033188ExactFinite
#print axioms A033188ExactFinite.primeT_iff
#print axioms A033188ExactFinite.align
#print axioms A033188ExactFinite.fastK_eq
#print axioms A033188ExactFinite.row_sound

namespace A033188ExactFinite

abbrev PW := Nat × Nat × Nat × Nat

def primeFree (C n t : Nat) : Bool :=
  (List.range' (n+1) (t-n)).all (fun k => !primeT C k)

theorem free_product (C n t : Nat) (h : n≤t)
    (hf : primeFree C n t=true) :
    Product (primeT C) t = Product (primeT C) n := by
  simp only [primeFree,List.all_eq_true,Bool.not_eq_true'] at hf
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases eq : t=n
    · subst t; rfl
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
      have hmem : u+1 ∈ List.range' (n+1) (u+1-n) :=
          List.mem_range'.mpr ⟨u-n,by omega,by omega⟩
      have h0 := hf (u+1) hmem
      simp only [Product,h0,Bool.false_eq_true,if_false,Nat.mul_one]
      apply ih u (by omega) (by omega)
      intro k hk
      obtain ⟨j,hj,e⟩ := List.mem_range'.mp hk
      exact hf k (List.mem_range'.mpr ⟨j,by omega,e⟩)

def fastBatch (C b lim : Nat) : List PW → Nat → Nat → Bool
| [], n, _ => primeFree C n lim
| (p,q,r,t)::rows, n, D =>
    decide (n<p ∧ p≤lim) && primeFree C n (p-1) && primeT C p && row C b p D q r t &&
      fastBatch C b lim rows p (D*p)

theorem fastBatch_sound (C b lim) (rows : List PW) (n D : Nat) (hC : 2≤C)
    (e : D=Product (primeT C) n) (hb : fastBatch C b lim rows n D=true)
    (p : Nat) (lo : n<p) (hi : p≤lim) (small : p<(C+1)*(C+1)) (hp : Pr p) :
    Claim p := by
  have ht := (primeT_iff C p hC small).mpr hp
  induction rows generalizing n D with
  | nil =>
    simp only [fastBatch,primeFree,List.all_eq_true] at hb
    have hmem : p ∈ List.range' (n+1) (lim-n) :=
        List.mem_range'.mpr ⟨p-n-1,by omega,by omega⟩
    have fail := hb p hmem
    simp only [ht,Bool.not_true,Bool.false_eq_true] at fail
  | cons pr rows ih =>
    obtain ⟨a,q,r,t⟩ := pr
    simp only [fastBatch,Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨ha,free⟩,AP⟩,rwit⟩,hr⟩ := hb
    have ep : Product (primeT C) (a-1) = D := by
      rw [free_product C n (a-1) (by omega) free, e]
    by_cases low : p<a
    · simp only [primeFree,List.all_eq_true] at free
      have hmem : p ∈ List.range' (n+1) (a-1-n) :=
          List.mem_range'.mpr ⟨p-n-1,by omega,by omega⟩
      have fail := free p hmem
      simp only [ht,Bool.not_true,Bool.false_eq_true] at fail
    · by_cases eq : p=a
      · subst a
        unfold Claim
        rw [←align C _ hC (by omega),ep]
        exact row_sound hC (by omega) rwit
      · have EA : Product (primeT C) a = D*a := by
          obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
          simp only [Product,AP,if_true]
          congr 1
        exact ih a (D*a) EA.symm hr (by omega)
end A033188ExactFinite

#print axioms A033188ExactFinite.free_product
#print axioms A033188ExactFinite.fastBatch_sound

namespace A033188ExactFinite

def advanceRows (rows : List PW) (D : Nat) : Nat :=
  rows.foldl (fun acc rr => acc*rr.1) D

theorem fastBatch_end (C b lim : Nat) (rows : List PW) (n D : Nat) (hn : n≤lim)
    (e : D=Product (primeT C) n) (hb : fastBatch C b lim rows n D=true) :
    Product (primeT C) lim = advanceRows rows D := by
  induction rows generalizing n D with
  | nil =>
    exact (free_product C n lim hn hb).trans e.symm
  | cons pr rows ih =>
    obtain ⟨a,q,r,t⟩ := pr
    simp only [fastBatch,Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨ha,free⟩,AP⟩,_⟩,tail⟩ := hb
    have ep : Product (primeT C) (a-1) = D := by
      rw [free_product C n (a-1) (by omega) free, e]
    have EA : Product (primeT C) a = D*a := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
      simp only [Product,AP,if_true]
      congr 1
    exact ih a _ ha.2 EA.symm tail
end A033188ExactFinite
#print axioms A033188ExactFinite.fastBatch_end

namespace A033188ExactFinite

def rows0 : List PW := [
  (211,223,227,229),
  (223,227,229,233),
  (227,229,233,239),
  (229,233,239,241),
  (233,239,241,251),
  (239,241,251,257),
  (241,251,257,263),
  (251,257,263,269),
  (257,263,269,271),
  (263,269,271,277),
  (269,271,277,281),
  (271,277,281,283),
  (277,281,283,293),
  (281,283,293,307),
  (283,293,307,311),
  (293,307,311,313),
  (307,311,313,317),
  (311,313,317,331),
  (313,317,331,337),
  (317,331,337,347),
  (331,337,347,349),
  (337,347,349,353),
  (347,349,353,359),
  (349,353,359,367),
  (353,359,367,373),
  (359,367,373,379),
  (367,373,379,383),
  (373,379,383,389),
  (379,383,389,397),
  (383,389,397,401),
  (389,397,401,409),
  (397,401,409,419),
  (401,409,419,421),
  (409,419,421,431),
  (419,421,431,433),
  (421,431,433,439),
  (431,433,439,443),
  (433,439,443,449),
  (439,443,449,457)]

def D0 : Nat := 7799922041683461553249199106329813876687996789903550945093032474868511536164700810

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert0 : fastBatch 66 13 439 rows0 199 D0=true := by
  decide +kernel
theorem seed0 : D0=Product (primeT 66) 199 := by decide +kernel

theorem interval0 (p : Nat) (lo : 199<p) (hi : p≤439) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 439 rows0 199 D0 (by decide) seed0 cert0 p lo hi (by omega) hp

def rows1 : List PW := [
  (443,449,457,461),
  (449,457,461,463),
  (457,461,463,467),
  (461,463,467,479),
  (463,467,479,487),
  (467,479,487,491),
  (479,487,491,499),
  (487,491,499,503),
  (491,499,503,509),
  (499,503,509,521),
  (503,509,521,523),
  (509,521,523,541),
  (521,523,541,547),
  (523,541,547,557),
  (541,547,557,563),
  (547,557,563,569),
  (557,563,569,571),
  (563,569,571,577),
  (569,571,577,587),
  (571,577,587,593),
  (577,587,593,599),
  (587,593,599,601),
  (593,599,601,607),
  (599,601,607,613),
  (601,607,613,617),
  (607,613,617,619),
  (613,617,619,631),
  (617,619,631,641),
  (619,631,641,643),
  (631,641,643,647),
  (641,643,647,653),
  (643,647,653,659),
  (647,653,659,661),
  (653,659,661,673),
  (659,661,673,677),
  (661,673,677,683),
  (673,677,683,691),
  (677,683,691,701)]

def D1 : Nat := 241082053687382222648054619345722264112075157980955375182430625956709108572686416743259175238063841107603427680307546952079823995015888303888838076396562271875349850191770041556830

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert1 : fastBatch 66 13 679 rows1 439 D1=true := by
  decide +kernel
theorem seed1 : D1=Product (primeT 66) 439 := by
  rw [fastBatch_end 66 13 439 rows0 199 D0 (by decide) seed0 cert0]
  decide +kernel

theorem interval1 (p : Nat) (lo : 439<p) (hi : p≤679) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 679 rows1 439 D1 (by decide) seed1 cert1 p lo hi (by omega) hp

def rows2 : List PW := [
  (683,691,701,709),
  (691,701,709,719),
  (701,709,719,727),
  (709,719,727,733),
  (719,727,733,739),
  (727,733,739,743),
  (733,739,743,751),
  (739,743,751,757),
  (743,751,757,761),
  (751,757,761,769),
  (757,761,769,773),
  (761,769,773,787),
  (769,773,787,797),
  (773,787,797,809),
  (787,797,809,811),
  (797,809,811,821),
  (809,811,821,823),
  (811,821,823,827),
  (821,823,827,829),
  (823,827,829,839),
  (827,829,839,853),
  (829,839,853,857),
  (839,853,857,859),
  (853,857,859,863),
  (857,859,863,877),
  (859,863,877,881),
  (863,877,881,883),
  (877,881,883,887),
  (881,883,887,907),
  (883,887,907,911),
  (887,907,911,919),
  (907,911,919,929),
  (911,919,929,937),
  (919,929,937,941)]

def D2 : Nat := 58843636788294691870072272270782751988048252810651153344454796074987118904016232567189418138195760638235892686562715262895112083807769172416323357421194939455999492359726090777118294814914136551631829829967792785515757367838378151796539101879736362359736939941929619165198307577439310

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert2 : fastBatch 66 13 919 rows2 679 D2=true := by
  decide +kernel
theorem seed2 : D2=Product (primeT 66) 679 := by
  rw [fastBatch_end 66 13 679 rows1 439 D1 (by decide) seed1 cert1]
  decide +kernel

theorem interval2 (p : Nat) (lo : 679<p) (hi : p≤919) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 919 rows2 679 D2 (by decide) seed2 cert2 p lo hi (by omega) hp

def rows3 : List PW := [
  (929,937,941,947),
  (937,941,947,953),
  (941,947,953,967),
  (947,953,967,971),
  (953,967,971,977),
  (967,971,977,983),
  (971,977,983,991),
  (977,983,991,997),
  (983,991,997,1009),
  (991,997,1009,1013),
  (997,1009,1013,1019),
  (1009,1013,1019,1021),
  (1013,1019,1021,1031),
  (1019,1021,1031,1033),
  (1021,1031,1033,1039),
  (1031,1033,1039,1049),
  (1033,1039,1049,1051),
  (1039,1049,1051,1061),
  (1049,1051,1061,1063),
  (1051,1061,1063,1069),
  (1061,1063,1069,1087),
  (1063,1069,1087,1091),
  (1069,1087,1091,1093),
  (1087,1091,1093,1097),
  (1091,1093,1097,1103),
  (1093,1097,1103,1109),
  (1097,1103,1109,1117),
  (1103,1109,1117,1123),
  (1109,1117,1123,1129),
  (1117,1123,1129,1151),
  (1123,1129,1151,1153),
  (1129,1151,1153,1163),
  (1151,1153,1163,1171),
  (1153,1163,1171,1181)]

def D3 : Nat := 29743466416582960389848915201328008325949224834522645935253264739491162444448743016980821141824380346713720375123793571862734091922094864135054858348532649022049982514799628546241530548869274483438103338849124031603237608701928124094215657910099606440793022229600788623951991063647071976112008267748308180996007032477346953077401262016996863087681481448710962687340420727640144589930

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert3 : fastBatch 66 13 1159 rows3 919 D3=true := by
  decide +kernel
theorem seed3 : D3=Product (primeT 66) 919 := by
  rw [fastBatch_end 66 13 919 rows2 679 D2 (by decide) seed2 cert2]
  decide +kernel

theorem interval3 (p : Nat) (lo : 919<p) (hi : p≤1159) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 1159 rows3 919 D3 (by decide) seed3 cert3 p lo hi (by omega) hp

def rows4 : List PW := [
  (1163,1171,1181,1187),
  (1171,1181,1187,1193),
  (1181,1187,1193,1201),
  (1187,1193,1201,1213),
  (1193,1201,1213,1217),
  (1201,1213,1217,1223),
  (1213,1217,1223,1229),
  (1217,1223,1229,1231),
  (1223,1229,1231,1237),
  (1229,1231,1237,1249),
  (1231,1237,1249,1259),
  (1237,1249,1259,1277),
  (1249,1259,1277,1279),
  (1259,1277,1279,1283),
  (1277,1279,1283,1289),
  (1279,1283,1289,1291),
  (1283,1289,1291,1297),
  (1289,1291,1297,1301),
  (1291,1297,1301,1303),
  (1297,1301,1303,1307),
  (1301,1303,1307,1319),
  (1303,1307,1319,1321),
  (1307,1319,1321,1327),
  (1319,1321,1327,1361),
  (1321,1327,1361,1367),
  (1327,1361,1367,1373),
  (1361,1367,1373,1381),
  (1367,1373,1381,1399),
  (1373,1381,1399,1409),
  (1381,1399,1409,1423),
  (1399,1409,1423,1427)]

def D4 : Nat := 100170827783160516020927195602424238112707840245321201229994351438692207686493522184814569042682353315165372535425978052770006659336962837513908655230015615187851590374165921682662817413811024967900208589177781798882097306526208167134590426258581098103446716578895678704470876663423671526120467228690264303701683905754282528133598356001098742582509404821835698126231016091198518108222584410545865663528510926918463760431563328701700414587369967698290059957060208183805480959513058109390

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert4 : fastBatch 66 13 1399 rows4 1159 D4=true := by
  decide +kernel
theorem seed4 : D4=Product (primeT 66) 1159 := by
  rw [fastBatch_end 66 13 1159 rows3 919 D3 (by decide) seed3 cert3]
  decide +kernel

theorem interval4 (p : Nat) (lo : 1159<p) (hi : p≤1399) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 1399 rows4 1159 D4 (by decide) seed4 cert4 p lo hi (by omega) hp

def rows5 : List PW := [
  (1409,1423,1427,1429),
  (1423,1427,1429,1433),
  (1427,1429,1433,1439),
  (1429,1433,1439,1447),
  (1433,1439,1447,1451),
  (1439,1447,1451,1453),
  (1447,1451,1453,1459),
  (1451,1453,1459,1471),
  (1453,1459,1471,1481),
  (1459,1471,1481,1483),
  (1471,1481,1483,1487),
  (1481,1483,1487,1489),
  (1483,1487,1489,1493),
  (1487,1489,1493,1499),
  (1489,1493,1499,1511),
  (1493,1499,1511,1523),
  (1499,1511,1523,1531),
  (1511,1523,1531,1543),
  (1523,1531,1543,1549),
  (1531,1543,1549,1553),
  (1543,1549,1553,1559),
  (1549,1553,1559,1567),
  (1553,1559,1567,1571),
  (1559,1567,1571,1579),
  (1567,1571,1579,1583),
  (1571,1579,1583,1597),
  (1579,1583,1597,1601),
  (1583,1597,1601,1607),
  (1597,1601,1607,1609),
  (1601,1607,1609,1613),
  (1607,1609,1613,1619),
  (1609,1613,1619,1621),
  (1613,1619,1621,1627),
  (1619,1621,1627,1637),
  (1621,1627,1637,1657),
  (1627,1637,1657,1663),
  (1637,1657,1663,1667)]

def D5 : Nat := 166471242095939734163431609000343749050223177469820442732147929942331600109027655920721629033502020880543669163494726251853505777148003497247290253534553583697681355359834914108345690956852485571468213692585813219890231343118833944734700247319502427861160904944100207038843747408234516012120384440938299037359469721356004445999908247704188185617817175366583188260581145047090366897159724176466572373412186266194944506096773452713133582603573022094524644928017091883482732596280925792163927474087204479004713441976433771566357019923995244068382812976507446940736550319155193247207370

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert5 : fastBatch 66 13 1639 rows5 1399 D5=true := by
  decide +kernel
theorem seed5 : D5=Product (primeT 66) 1399 := by
  rw [fastBatch_end 66 13 1399 rows4 1159 D4 (by decide) seed4 cert4]
  decide +kernel

theorem interval5 (p : Nat) (lo : 1399<p) (hi : p≤1639) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 1639 rows5 1399 D5 (by decide) seed5 cert5 p lo hi (by omega) hp

def rows6 : List PW := [
  (1657,1663,1667,1669),
  (1663,1667,1669,1693),
  (1667,1669,1693,1697),
  (1669,1693,1697,1699),
  (1693,1697,1699,1709),
  (1697,1699,1709,1721),
  (1699,1709,1721,1723),
  (1709,1721,1723,1733),
  (1721,1723,1733,1741),
  (1723,1733,1741,1747),
  (1733,1741,1747,1753),
  (1741,1747,1753,1759),
  (1747,1753,1759,1777),
  (1753,1759,1777,1783),
  (1759,1777,1783,1787),
  (1777,1783,1787,1789),
  (1783,1787,1789,1801),
  (1787,1789,1801,1811),
  (1789,1801,1811,1823),
  (1801,1811,1823,1831),
  (1811,1823,1831,1847),
  (1823,1831,1847,1861),
  (1831,1847,1861,1867),
  (1847,1861,1867,1871),
  (1861,1867,1871,1873),
  (1867,1871,1873,1877),
  (1871,1873,1877,1879),
  (1873,1877,1879,1889),
  (1877,1879,1889,1901),
  (1879,1889,1901,1907)]

def D6 : Nat := 935195632663861718644211619184762907673502932553160423215534073203953256861819115141293885767087294948554009664572279235060063460724844756531163469588565969380056300314291960148562585133463541142847498002643999600748085534738411131611971834765550737687359597974681177653345135365869579176967830550934998246488439079537056392828823177746665766701347014417915247770299964819537565324520512067166176591075521844619996299397820898728569799449558840894607552373919989450858093525158071012613892923924704195028119456474735120463819771123250340222642470165029000802273943344029795285345020128566698071773908505826480209725672446049442702094938761964189489247378700986132215902821321556715374114402502093170

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert6 : fastBatch 66 13 1879 rows6 1639 D6=true := by
  decide +kernel
theorem seed6 : D6=Product (primeT 66) 1639 := by
  rw [fastBatch_end 66 13 1639 rows5 1399 D5 (by decide) seed5 cert5]
  decide +kernel

theorem interval6 (p : Nat) (lo : 1639<p) (hi : p≤1879) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 1879 rows6 1639 D6 (by decide) seed6 cert6 p lo hi (by omega) hp

def rows7 : List PW := [
  (1889,1901,1907,1913),
  (1901,1907,1913,1931),
  (1907,1913,1931,1933),
  (1913,1931,1933,1949),
  (1931,1933,1949,1951),
  (1933,1949,1951,1973),
  (1949,1951,1973,1979),
  (1951,1973,1979,1987),
  (1973,1979,1987,1993),
  (1979,1987,1993,1997),
  (1987,1993,1997,1999),
  (1993,1997,1999,2003),
  (1997,1999,2003,2011),
  (1999,2003,2011,2017),
  (2003,2011,2017,2027),
  (2011,2017,2027,2029),
  (2017,2027,2029,2039),
  (2027,2029,2039,2053),
  (2029,2039,2053,2063),
  (2039,2053,2063,2069),
  (2053,2063,2069,2081),
  (2063,2069,2081,2083),
  (2069,2081,2083,2087),
  (2081,2083,2087,2089),
  (2083,2087,2089,2099),
  (2087,2089,2099,2111),
  (2089,2099,2111,2113),
  (2099,2111,2113,2129),
  (2111,2113,2129,2131),
  (2113,2129,2131,2137)]

def D7 : Nat := 25213236213485682170441320182856090099983326923657205032597687186707779939033280237085149049475827285888033129980509479564382808894352121586073977077357938174603248975069456857859688648424817841191922592995065351070585339526676323255291739064420546524520107132952690396544043849428005469427762224163475709112823443904034227967581678100192102132741469355576509581843131894745500562030427912464635218850972098345649775810554924347721715081448069769995816558231119495480680243980197459732402307080000110370947477074062763949497549596217985525370938159601223251172520690926571835779696448362117487556287710669919432528705189498601903767209937233531790276716268721346467505659062090192704669087506627107953789783045304513009193748815912313652055152382066055467393529016329600993226621687112479437463190

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert7 : fastBatch 66 13 2119 rows7 1879 D7=true := by
  decide +kernel
theorem seed7 : D7=Product (primeT 66) 1879 := by
  rw [fastBatch_end 66 13 1879 rows6 1639 D6 (by decide) seed6 cert6]
  decide +kernel

theorem interval7 (p : Nat) (lo : 1879<p) (hi : p≤2119) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 2119 rows7 1879 D7 (by decide) seed7 cert7 p lo hi (by omega) hp

def rows8 : List PW := [
  (2129,2131,2137,2141),
  (2131,2137,2141,2143),
  (2137,2141,2143,2153),
  (2141,2143,2153,2161),
  (2143,2153,2161,2179),
  (2153,2161,2179,2203),
  (2161,2179,2203,2207),
  (2179,2203,2207,2213),
  (2203,2207,2213,2221),
  (2207,2213,2221,2237),
  (2213,2221,2237,2239),
  (2221,2237,2239,2243),
  (2237,2239,2243,2251),
  (2239,2243,2251,2267),
  (2243,2251,2267,2269),
  (2251,2267,2269,2273),
  (2267,2269,2273,2281),
  (2269,2273,2281,2287),
  (2273,2281,2287,2293),
  (2281,2287,2293,2297),
  (2287,2293,2297,2309),
  (2293,2297,2309,2311),
  (2297,2309,2311,2333),
  (2309,2311,2333,2339),
  (2311,2333,2339,2341),
  (2333,2339,2341,2347),
  (2339,2341,2347,2351),
  (2341,2347,2351,2357),
  (2347,2351,2357,2371),
  (2351,2357,2371,2377),
  (2357,2371,2377,2381)]

def D8 : Nat := 30569158714033808031066724874601280499333614993369350654781329841906460422780335682307773594838043271751274273777204287056285678366059227999826622749313024448992264097023211241995024457656709614515242054783726515707416913882681379217130575225994042136585315202096668977478038031746556267547047253273556433966872801973664342450360478778858777790070825856683547853065575585082404657324902509607201968988789277625567193285810544837167904649306954360695771422528944100663726619104818552701809747590803317186673015079132930130588299760447322191880146675014663027516234867242726585567863535504070171518043609824591081925311246671340067270961920665204781721143927169090440543515396834559214155015653257497999295477253498374304407213743540640127516874126669104946388693208128630073319767030589079959798533027401779581999978342596834975718370088698836868979631452531431893663654353252466803908478888523170

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert8 : fastBatch 66 13 2359 rows8 2119 D8=true := by
  decide +kernel
theorem seed8 : D8=Product (primeT 66) 2119 := by
  rw [fastBatch_end 66 13 2119 rows7 1879 D7 (by decide) seed7 cert7]
  decide +kernel

theorem interval8 (p : Nat) (lo : 2119<p) (hi : p≤2359) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 2359 rows8 2119 D8 (by decide) seed8 cert8 p lo hi (by omega) hp

def rows9 : List PW := [
  (2371,2377,2381,2383),
  (2377,2381,2383,2389),
  (2381,2383,2389,2393),
  (2383,2389,2393,2399),
  (2389,2393,2399,2411),
  (2393,2399,2411,2417),
  (2399,2411,2417,2423),
  (2411,2417,2423,2437),
  (2417,2423,2437,2441),
  (2423,2437,2441,2447),
  (2437,2441,2447,2459),
  (2441,2447,2459,2467),
  (2447,2459,2467,2473),
  (2459,2467,2473,2477),
  (2467,2473,2477,2503),
  (2473,2477,2503,2521),
  (2477,2503,2521,2531),
  (2503,2521,2531,2539),
  (2521,2531,2539,2543),
  (2531,2539,2543,2549),
  (2539,2543,2549,2551),
  (2543,2549,2551,2557),
  (2549,2551,2557,2579),
  (2551,2557,2579,2591),
  (2557,2579,2591,2593),
  (2579,2591,2593,2609),
  (2591,2593,2609,2617),
  (2593,2609,2617,2621)]

def D9 : Nat := 2372745398987024026246661730569400071940852598530913706750961313093613019661136660043304214953229588549115824235879381842077106653008440157763482515826755896463281987961979543338530673344287018463219016115004917088496306089189981437869746067778819705086659226608214905773265406521005821190696164966769062789270607392466810411611364927251425724094853199855468930458472451779485739850642137721909433918071274371636467786383202340657583081021199102890278550492075053970663402100153191893555813143629199328494500822016926378226575514315855644658990142857007620141512167568953260848559217323755974661494616621625481469726141488042628605904007828553835113010863602272246388549781675554738720289081288962182158908888074895912630253490848795442738869861959492164311090600752598942985608896520433889214529842303378943565378331077082821046504392936708043242708752032968977683539225351550077540671477173072122185514120758317186048432316935013230715793661245186916334985219768354365429487437645709510479749387570

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert9 : fastBatch 66 13 2599 rows9 2359 D9=true := by
  decide +kernel
theorem seed9 : D9=Product (primeT 66) 2359 := by
  rw [fastBatch_end 66 13 2359 rows8 2119 D8 (by decide) seed8 cert8]
  decide +kernel

theorem interval9 (p : Nat) (lo : 2359<p) (hi : p≤2599) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 2599 rows9 2359 D9 (by decide) seed9 cert9 p lo hi (by omega) hp

def rows10 : List PW := [
  (2609,2617,2621,2633),
  (2617,2621,2633,2647),
  (2621,2633,2647,2657),
  (2633,2647,2657,2659),
  (2647,2657,2659,2663),
  (2657,2659,2663,2671),
  (2659,2663,2671,2677),
  (2663,2671,2677,2683),
  (2671,2677,2683,2687),
  (2677,2683,2687,2689),
  (2683,2687,2689,2693),
  (2687,2689,2693,2699),
  (2689,2693,2699,2707),
  (2693,2699,2707,2711),
  (2699,2707,2711,2713),
  (2707,2711,2713,2719),
  (2711,2713,2719,2729),
  (2713,2719,2729,2731),
  (2719,2729,2731,2741),
  (2729,2731,2741,2749),
  (2731,2741,2749,2753),
  (2741,2749,2753,2767),
  (2749,2753,2767,2777),
  (2753,2767,2777,2789),
  (2767,2777,2789,2791),
  (2777,2789,2791,2797),
  (2789,2791,2797,2801),
  (2791,2797,2801,2803),
  (2797,2801,2803,2819),
  (2801,2803,2819,2833),
  (2803,2819,2833,2837),
  (2819,2833,2837,2843),
  (2833,2837,2843,2851),
  (2837,2843,2851,2857)]

def D10 : Nat := 236109770603207010946269720427867101648155283417287880515361052050689225098870716996715856796318662162818954739401510337306957351816674267932343780213978897728176508807716437308153100015266186125596406645911310614029971589790689851263458805222816923978375953769693434414930404496517357518386373554841356223345115845565082880557985345159454954870459460382942182147000957372720742292300707285124041103499722068216486100137505473761026376599569847700328952393431903693057616590846672115263647677944975732045283183722457013632583564269460806574503494671997336457388304078145745168800183026331937739651659188578797430732141300897509512246262658662671173184555562701195433387152562075532205208203665125222976816607266096573179129904545117739001223682165255823983445805698049440331078327575133673197870367340184836207316435549771930022469952823626967712759699297378745634085912916235985294731317353132443175868367523535476814562865118833777871945115228934512376340841765577691298197237191634297489268024360693027239776250924681203435208670083249731993389080793441924488878377551515734102083224181739670

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert10 : fastBatch 66 13 2839 rows10 2599 D10=true := by
  decide +kernel
theorem seed10 : D10=Product (primeT 66) 2599 := by
  rw [fastBatch_end 66 13 2599 rows9 2359 D9 (by decide) seed9 cert9]
  decide +kernel

theorem interval10 (p : Nat) (lo : 2599<p) (hi : p≤2839) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 2839 rows10 2599 D10 (by decide) seed10 cert10 p lo hi (by omega) hp

def rows11 : List PW := [
  (2843,2851,2857,2861),
  (2851,2857,2861,2879),
  (2857,2861,2879,2887),
  (2861,2879,2887,2897),
  (2879,2887,2897,2903),
  (2887,2897,2903,2909),
  (2897,2903,2909,2917),
  (2903,2909,2917,2927),
  (2909,2917,2927,2939),
  (2917,2927,2939,2953),
  (2927,2939,2953,2957),
  (2939,2953,2957,2963),
  (2953,2957,2963,2969),
  (2957,2963,2969,2971),
  (2963,2969,2971,2999),
  (2969,2971,2999,3001),
  (2971,2999,3001,3011),
  (2999,3001,3011,3019),
  (3001,3011,3019,3023),
  (3011,3019,3023,3037),
  (3019,3023,3037,3041),
  (3023,3037,3041,3049),
  (3037,3041,3049,3061),
  (3041,3049,3061,3067),
  (3049,3061,3067,3079),
  (3061,3067,3079,3083),
  (3067,3079,3083,3089),
  (3079,3083,3089,3109)]

def D11 : Nat := 139027375723881723913161290047637116244303543523899735890146167006425339928176095341845357949560711525879686662910156601309416113514811495520551025680665887756097979797357797114730644740913156235296894161716625443429809247522321870176220094938364449237931973442017659265103786558044098791559157560473160337804599358419038691388071235539272887043634462492748601977234524011591645945565259915337288734631646547255690890547892541864500066993381019336443675196126022927771887255825160269336644846388258076669377203676225186514596892049171572306242559433935616241379828233191355542806365706496187691004256488501153787226822824432758479723728219009856872696462656200061440884297298724582568101076085406603148585850635887379748565561798964472600406268437211649802718548025003023021862448485010485370267308423863346315196203103453033519866959827360266127316003345521611839315516053833751740225576273486275342818394004125258893919629936149235226585533932700101988852877255110734390959282791293759370162327270119309876074597845227183152734722204303974415990120591099124604455314640671083399929043288756093829258518367991319930178534292661747758532124073238022434520823858989131097266448997322579651121404123372060502759170

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert11 : fastBatch 66 13 3079 rows11 2839 D11=true := by
  decide +kernel
theorem seed11 : D11=Product (primeT 66) 2839 := by
  rw [fastBatch_end 66 13 2839 rows10 2599 D10 (by decide) seed10 cert10]
  decide +kernel

theorem interval11 (p : Nat) (lo : 2839<p) (hi : p≤3079) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 3079 rows11 2839 D11 (by decide) seed11 cert11 p lo hi (by omega) hp

def rows12 : List PW := [
  (3083,3089,3109,3119),
  (3089,3109,3119,3121),
  (3109,3119,3121,3137),
  (3119,3121,3137,3163),
  (3121,3137,3163,3167),
  (3137,3163,3167,3169),
  (3163,3167,3169,3181),
  (3167,3169,3181,3187),
  (3169,3181,3187,3191),
  (3181,3187,3191,3203),
  (3187,3191,3203,3209),
  (3191,3203,3209,3217),
  (3203,3209,3217,3221),
  (3209,3217,3221,3229),
  (3217,3221,3229,3251),
  (3221,3229,3251,3253),
  (3229,3251,3253,3257),
  (3251,3253,3257,3259),
  (3253,3257,3259,3271),
  (3257,3259,3271,3299),
  (3259,3271,3299,3301),
  (3271,3299,3301,3307),
  (3299,3301,3307,3313),
  (3301,3307,3313,3319),
  (3307,3313,3319,3323),
  (3313,3319,3323,3329),
  (3319,3323,3329,3331)]

def D12 : Nat := 2159275808461900405498130214832731153182193681937810733449425056563049312316821280966162604749182532340810529725335942103640066304835788043313977380190860431575596303123130189325056196543907240338416932141837960903658198222594467675785169388135018496192725501459972321066772551695789424125161488069234926481853825289028597191485499005977520477262706337228294342359606308051150175492295951187938432658791077608468734360472954916602486050557346498865255383841503621968753295170305313042801011572788618957395517721854622098329097775731392511676626753082688160442669461076991122211759789386308210674465555032555690405530131144538923618030182123787328288284246578195528934742271371053049662601415129463599240563116363623416515671195366294035577223117396287976168962325840510706145373495091147034940187656017716549970948468575353910105958429623883567724495773075616288147750578096740589760806850861141744278931507999515255222471043985367329700399213881316475016944129602063449041404623785537539539648289730304412333477787978928916048462175656288463272940227283400969677467143816829932482478785426734466679294015020298567221597120500112710241716691060213012465972872968058223977216629978392251555255940844554531510420322254084803958057507830865924148553685984785676040967983921622672385432752709028795771306205855310

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert12 : fastBatch 66 13 3319 rows12 3079 D12=true := by
  decide +kernel
theorem seed12 : D12=Product (primeT 66) 3079 := by
  rw [fastBatch_end 66 13 3079 rows11 2839 D11 (by decide) seed11 cert11]
  decide +kernel

theorem interval12 (p : Nat) (lo : 3079<p) (hi : p≤3319) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 3319 rows12 3079 D12 (by decide) seed12 cert12 p lo hi (by omega) hp

def rows13 : List PW := [
  (3323,3329,3331,3343),
  (3329,3331,3343,3347),
  (3331,3343,3347,3359),
  (3343,3347,3359,3361),
  (3347,3359,3361,3371),
  (3359,3361,3371,3373),
  (3361,3371,3373,3389),
  (3371,3373,3389,3391),
  (3373,3389,3391,3407),
  (3389,3391,3407,3413),
  (3391,3407,3413,3433),
  (3407,3413,3433,3449),
  (3413,3433,3449,3457),
  (3433,3449,3457,3461),
  (3449,3457,3461,3463),
  (3457,3461,3463,3467),
  (3461,3463,3467,3469),
  (3463,3467,3469,3491),
  (3467,3469,3491,3499),
  (3469,3491,3499,3511),
  (3491,3499,3511,3517),
  (3499,3511,3517,3527),
  (3511,3517,3527,3529),
  (3517,3527,3529,3533),
  (3527,3529,3533,3539),
  (3529,3533,3539,3541),
  (3533,3539,3541,3547),
  (3539,3541,3547,3557),
  (3541,3547,3557,3559),
  (3547,3557,3559,3571),
  (3557,3559,3571,3581),
  (3559,3571,3581,3583)]

def D13 : Nat := 100252883578249201587211415178380143299541907422592139802511353237120329854782209403673078258955051377531827185025636980217299184485517689703374739181434731424084590023275025543980640158216694341778620295822110679077427874472124640098444592367983041205906289393716727079340669062428591797094748924397817718159829768839834823921149424843379544150102675901483429287244886104296315937872061243391330917526566657718333718275957863496370814107868753799421123337359148496587117734738498070055938411590087780152944653232243174288976467788920175747426287865289173009189465880574077014998139881581020855838320127656941659249891515661893840594405692878895822583319949199455843848929791150413973478150711853330382306440374357986766265180659595295642518224831681025109576744240297104933557828642397037409590248207390993562980198930247735133639427136754109290445805758158032307285032367692645634470219142613932691108911669448728421474475331842112934302585608974943117959070665621351024585425457287128614712104036311948038723387222888537414404185423672163730747692853808629765569248869407758196722481457931422844495689926302606040890631474821230832051753557957715999815043894553187297688719701913223720447294406683183307553122642964269313564701895365694634769110732689011615406697061991162224198100830939765112189342311158439243819379236873710324102340908706002782226613424554548309351833963700455103907581649162542130

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert13 : fastBatch 66 13 3559 rows13 3319 D13=true := by
  decide +kernel
theorem seed13 : D13=Product (primeT 66) 3319 := by
  rw [fastBatch_end 66 13 3319 rows12 3079 D12 (by decide) seed12 cert12]
  decide +kernel

theorem interval13 (p : Nat) (lo : 3319<p) (hi : p≤3559) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 3559 rows13 3319 D13 (by decide) seed13 cert13 p lo hi (by omega) hp

def rows14 : List PW := [
  (3571,3581,3583,3593),
  (3581,3583,3593,3607),
  (3583,3593,3607,3613),
  (3593,3607,3613,3617),
  (3607,3613,3617,3623),
  (3613,3617,3623,3631),
  (3617,3623,3631,3637),
  (3623,3631,3637,3643),
  (3631,3637,3643,3659),
  (3637,3643,3659,3671),
  (3643,3659,3671,3673),
  (3659,3671,3673,3677),
  (3671,3673,3677,3691),
  (3673,3677,3691,3697),
  (3677,3691,3697,3701),
  (3691,3697,3701,3709),
  (3697,3701,3709,3719),
  (3701,3709,3719,3727),
  (3709,3719,3727,3733),
  (3719,3727,3733,3739),
  (3727,3733,3739,3761),
  (3733,3739,3761,3767),
  (3739,3761,3767,3769),
  (3761,3767,3769,3779),
  (3767,3769,3779,3793),
  (3769,3779,3793,3797),
  (3779,3793,3797,3803),
  (3793,3797,3803,3821),
  (3797,3803,3821,3823)]

def D14 : Nat := 15614389439855023650681698116488439875167280988622370932757356878342516149493887339088955451029845509517179095668146406951258617945395973922964091446661372712454911456816843288216726932022900485420648140661600627066269967774118674844772593446423345582506879517524565449065341405611909711663324920055965195228031790126960496037388571110573994325256820866422373608699816137637473980113882381064593354179408734498470983322366319656803427375801714336026243561096857201314671849549418121157138435833911247002087687985887806929870866907345337566634947894490016892916754761349210576947879363397830224500492451475543665222901996552824041549681258956288996027116861565248462852989174379852085093647433206075318852873120569889553042146788354050720907426117882091105373366899431993216828180767283051532246627771045974982359221563199439343718874495813666837416945940089474138963191277617074683739259387006486097956784244184001535352740410021420446404867084701290485910890544621792424811673403312250314346698577514732127385602629421640783263656267547280374732441063813796606316643876938639220818459213273694491644128872082943266102692723695014465079295962601266210060238872424997814065717863638521920095833667453718911160287922206719197142254150334549430586348495859059511269719391783699848758487241450333914576710054745921352251643163419683652090617944139420350672178436510135985618934909188153000730888900295831676616398558474485479165600402717898024616328410383449658035372309543108134812932755526862917421229505871014747792190

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert14 : fastBatch 66 13 3799 rows14 3559 D14=true := by
  decide +kernel
theorem seed14 : D14=Product (primeT 66) 3559 := by
  rw [fastBatch_end 66 13 3559 rows13 3319 D13 (by decide) seed13 cert13]
  decide +kernel

theorem interval14 (p : Nat) (lo : 3559<p) (hi : p≤3799) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 3799 rows14 3559 D14 (by decide) seed14 cert14 p lo hi (by omega) hp

def rows15 : List PW := [
  (3803,3821,3823,3833),
  (3821,3823,3833,3847),
  (3823,3833,3847,3851),
  (3833,3847,3851,3853),
  (3847,3851,3853,3863),
  (3851,3853,3863,3877),
  (3853,3863,3877,3881),
  (3863,3877,3881,3889),
  (3877,3881,3889,3907),
  (3881,3889,3907,3911),
  (3889,3907,3911,3917),
  (3907,3911,3917,3919),
  (3911,3917,3919,3923),
  (3917,3919,3923,3929),
  (3919,3923,3929,3931),
  (3923,3929,3931,3943),
  (3929,3931,3943,3947),
  (3931,3943,3947,3967),
  (3943,3947,3967,3989),
  (3947,3967,3989,4001),
  (3967,3989,4001,4003),
  (3989,4001,4003,4007),
  (4001,4003,4007,4013),
  (4003,4007,4013,4019),
  (4007,4013,4019,4021),
  (4013,4019,4021,4027),
  (4019,4021,4027,4049),
  (4021,4027,4049,4051),
  (4027,4049,4051,4057)]

def D15 : Nat := 403494934407564133161504303509108864807657858993010228919794249772072118994796352043438501087936001914337805244747275271274686083727811620430785603196182375570625014376433676819651090565953128130968922001500958475290910202679597787296309107360696478148926051641537846381570033408718645673220853904976929294471204049192937256952993285301059104220106942509695964394776913714103194811060122978411581792279632745932624849298701127708006069744162872207864103811211758237828322406971834108020301963751690350353286836531616270838500141300326781012257336101052400401762615449521612824486299087720568424999430663900481534688863579592382278711170967845694605267534458791420230102253613822203423841535307543307584623227835836695293000647677078714748791837265830893548633475752275021973687425197924967971928233190775832718559236730319969824606938648650436495551412633393455170938560633355890726992247797466333967274698845105198202081845215374302731379663692843272084863068980516633766186291297365194298095681615487489158331265964043118784922858595379982327615110493009864145940563284585679765247972292975853926119097334582495269497198229357230795486891455317854176295906203526601274814476800958539455039529690784721784387552797985890184272551203805461191341661619281019080802499141325036214041229708429315261854850075632932333333106979224981565504795495395119648426505121957982202021861444096558945379452964440174426607605333476560472141857160416747610994455411848005583772930784760111502537650327101743109262328014664927750850518672802525231108730970186204523277950004697710630842765645120545478360437920670349555592078669183114190

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert15 : fastBatch 66 13 4039 rows15 3799 D15=true := by
  decide +kernel
theorem seed15 : D15=Product (primeT 66) 3799 := by
  rw [fastBatch_end 66 13 3799 rows14 3559 D14 (by decide) seed14 cert14]
  decide +kernel

theorem interval15 (p : Nat) (lo : 3799<p) (hi : p≤4039) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 4039 rows15 3799 D15 (by decide) seed15 cert15 p lo hi (by omega) hp

def rows16 : List PW := [
  (4049,4051,4057,4073),
  (4051,4057,4073,4079),
  (4057,4073,4079,4091),
  (4073,4079,4091,4093),
  (4079,4091,4093,4099),
  (4091,4093,4099,4111),
  (4093,4099,4111,4127)]

def D16 : Nat := 65034126578827163309616087412511297096654571487346883944987716401024922625706128943245903219092528703293197373935949336969802397570998005399881004545871776098537066222796601571799086132492747567472923639049445360944697003789993918265950486759510509344898787661886882263950161969532619204400788599623750237224909094403965189517226099297645711684086876615514675905385704119150198034426046870545985959868078359943059818302410540580165348605318392084747426527260391612169987663778792034026655926207609350145989344988888931451815835853606385341342230143530506925485863695622184684456454096762157695136469568431555221908487126710878583260342491201161700892214558752881778296149735121407339280144906534573478385457012173180613022842735617639740275666535572310304079269029930110458557496204132072306300377793011283649729402250461065456708726160409804546361044470521758125209080840113752611332877889342835346471538247906725837683266329623149172743528600639767818100476834993822335221315615238960814103507886054700611989625870544398458889806377902203402069810552781906168985910002538075246609253000607912086956180785273871793090030494272710054480421932301619200221491615957742552472786949933121073077261084163025541668367082290996781659485609391201221534555864839902204514269406797958814699802087890959978915990789073748297894151470510126062998940655084321777956473147907421609649620620415775898205213483438228968843564623325452138868449742384580955578945197380713786928749374631571358291938965373763252665058242966161342970162445865072276955972970949675056156031855015211590842614272493529526329133226812662103252765969882824045149412953144338159561618139488745790729098430791148505066036864758853975780290380268735347392877733390930

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cert16 : fastBatch 66 13 4096 rows16 4039 D16=true := by
  decide +kernel
theorem seed16 : D16=Product (primeT 66) 4039 := by
  rw [fastBatch_end 66 13 4039 rows15 3799 D15 (by decide) seed15 cert15]
  decide +kernel

theorem interval16 (p : Nat) (lo : 4039<p) (hi : p≤4096) (hp : Pr p) : Claim p :=
  fastBatch_sound 66 13 4096 rows16 4039 D16 (by decide) seed16 cert16 p lo hi (by omega) hp

theorem cap4096 (p j : Nat) (lo : 199<p) (hi : p≤4096) (hp : Pr p)
    (hj : 0<j) (hjp : j<p) :
    ∃ q, Pr q ∧ p<q ∧ q<p+Window.primorial (p-1) ∧
      ∀ s, 0<s → s≤q-p → (s*(Window.primorial (p-1)*j))%q≠p := by
  by_cases h0 : p≤439
  · exact interval0 p (by omega) h0 hp j hj hjp
  by_cases h1 : p≤679
  · exact interval1 p (by omega) h1 hp j hj hjp
  by_cases h2 : p≤919
  · exact interval2 p (by omega) h2 hp j hj hjp
  by_cases h3 : p≤1159
  · exact interval3 p (by omega) h3 hp j hj hjp
  by_cases h4 : p≤1399
  · exact interval4 p (by omega) h4 hp j hj hjp
  by_cases h5 : p≤1639
  · exact interval5 p (by omega) h5 hp j hj hjp
  by_cases h6 : p≤1879
  · exact interval6 p (by omega) h6 hp j hj hjp
  by_cases h7 : p≤2119
  · exact interval7 p (by omega) h7 hp j hj hjp
  by_cases h8 : p≤2359
  · exact interval8 p (by omega) h8 hp j hj hjp
  by_cases h9 : p≤2599
  · exact interval9 p (by omega) h9 hp j hj hjp
  by_cases h10 : p≤2839
  · exact interval10 p (by omega) h10 hp j hj hjp
  by_cases h11 : p≤3079
  · exact interval11 p (by omega) h11 hp j hj hjp
  by_cases h12 : p≤3319
  · exact interval12 p (by omega) h12 hp j hj hjp
  by_cases h13 : p≤3559
  · exact interval13 p (by omega) h13 hp j hj hjp
  by_cases h14 : p≤3799
  · exact interval14 p (by omega) h14 hp j hj hjp
  by_cases h15 : p≤4039
  · exact interval15 p (by omega) h15 hp j hj hjp
  exact interval16 p (by omega) (by omega) hp j hj hjp
end A033188ExactFinite
#print axioms A033188ExactFinite.cert0
#print axioms A033188ExactFinite.seed16
#print axioms A033188ExactFinite.cert16
#print axioms A033188ExactFinite.cap4096
