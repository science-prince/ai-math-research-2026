import Init

/- Original general Init tools are adapted from the earlier science-prince A033188 Gap21 recovery (F22, R19, Gap21, Window). The new first-successor obstruction is in A033188FirstSuccessor. -/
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



end F22

open F22
namespace Gap21
def witness (p D k q s : Nat) := 0<s ∧ s≤q-p ∧ (s*(D*k))%q=p

theorem inv {a p q : Nat} (hq : Pr q) (ha : ¬ q ∣ a) (hp : p<q) :
    ((p*a^(q-2)%q)*a)%q=p := by
  have hq1 := hq.1
  rw [Nat.mod_mul_mod,Nat.mul_assoc,← Nat.pow_succ,show (q-2).succ=q-1 by omega,
    Nat.mul_mod,fermat hq ha,Nat.mul_one,Nat.mod_mod,Nat.mod_eq_of_lt hp]

def nextk (p D q s : Nat) := p*(s*D)^(q-2)%q

end Gap21

namespace A033188FirstSuccessor
open F22

def Models (q g c : Nat) (x : Nat → Nat) : Prop :=
  ∀ s, 0<s → s≤g → 0<x s ∧ x s≤g ∧ (s*x s)%q=c

theorem noDvd {q n : Nat} (hn : 0<n) (hq : n<q) : ¬q ∣ n :=
  fun d => (Nat.not_le_of_gt hq) (Nat.le_of_dvd hn d)

theorem double {q g c : Nat} {x : Nat → Nat} (hQ : Pr q)
    (short : 2*g<q) (hx : Models q g c x) {s : Nat} (ps : 0<s)
    (le : 2*s≤g) : x s=2*x (2*s) := by
  have ⟨_,h₁,h₂⟩ := hx s ps (by omega)
  have ⟨_,h₃,h₄⟩ := hx (2*s) (by omega) le
  have e : (s*x s)%q=(s*(2*x (2*s)))%q := by
    rw [h₂,show s*(2*x (2*s))=(2*s)*x (2*s) by ac_rfl,h₄]
  have h := F22.cancel hQ (noDvd ps (by omega)) e
  rw [Nat.mod_eq_of_lt (show x s<q by omega),Nat.mod_eq_of_lt (show 2*x (2*s)<q by omega)] at h
  exact h

theorem power_chain {q g c : Nat} {x : Nat → Nat} (hQ : Pr q)
    (short : 2*g<q) (hx : Models q g c x) (n : Nat)
    (le : 2^n≤g) : x 1=2^n*x (2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := double hQ short hx (s:=2^n) (Nat.pow_pos (by decide)) (by
      rwa [Nat.pow_succ'] at le)
    rw [Nat.pow_succ'] at le ⊢
    rw [ih (by omega),step]
    ac_rfl

theorem power_value {q g c : Nat} {x : Nat → Nat} (hQ : Pr q)
    (short : 2*g<q) (hx : Models q g c x) (pg : 0<g) :
    c=2^g.log2 ∧ x (2^g.log2)=1 := by
  have M := (Nat.log2_eq_iff (show g≠0 by omega)).mp (rfl : g.log2=g.log2)
  have hp : 0<2^g.log2 := Nat.pow_pos (by decide)
  have X := power_chain hQ short hx g.log2 M.1
  have ⟨_,hg,hm⟩ := hx 1 (by decide) pg
  rw [Nat.one_mul,Nat.mod_eq_of_lt (show x 1<q by omega)] at hm
  have ⟨ht,_,_⟩ := hx (2^g.log2) hp M.1
  have ex : x (2^g.log2)=1 := by
    by_cases two : 2≤x (2^g.log2)
    · have h := Nat.mul_le_mul_left (2^g.log2) two
      rw [Nat.pow_succ] at M
      omega
    · omega
  rw [ex,Nat.mul_one,hm] at X
  exact ⟨X,ex⟩

theorem powTwoMod (n : Nat) : 2^n%3=1 ∨ 2^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_mod]
    rcases ih with h|h
    · rw [h]; decide
    · rw [h]; decide

theorem interval_impossible {q g c : Nat} {x : Nat → Nat} (hQ : Pr q)
    (short : 2*g<q) (hg : 4≤g) (even : g%2=0) (hx : Models q g c x) : False := by
  have ⟨hc,_⟩ := power_value hQ short hx (by omega)
  by_cases ge : 6≤g
  · have eq := double hQ short hx (s:=3) (by decide) (by omega)
    rw [show (2:Nat)*3=6 by decide] at eq
    obtain ⟨n,logEq⟩ : ∃ n, g.log2=n+1 := by
      have log0 := (Nat.le_log2 (k:=1) (show g≠0 by omega)).mpr (show 2^1≤g by omega)
      exact ⟨g.log2-1,by omega⟩
    have pow : c=2*2^n := by rw [hc,logEq,Nat.pow_succ']
    have mod3 := (hx 3 (by decide) (by omega)).2.2
    rw [eq,pow,show 3*(2*x 6)=2*(3*x 6) by ac_rfl,
       ← Nat.mod_eq_of_lt (show 2*2^n<q from by rw [←pow,hc]; exact Nat.lt_of_le_of_lt ((Nat.le_log2 (show g≠0 by omega)).mp (Nat.le_refl _)) (by omega))] at mod3
    have k := F22.cancel hQ (noDvd (n:=2) (by decide) (by omega)) mod3
    have hb3 := (hx 3 (by decide) (by omega)).2.1
    rw [eq] at hb3
    have h2 := (Nat.le_log2 (show g≠0 by omega)).mp (Nat.le_refl g.log2)
    rw [logEq,Nat.pow_succ'] at h2
    rw [Nat.mod_eq_of_lt (show 3*x 6<q by omega), Nat.mod_eq_of_lt (show 2^n<q by omega)] at k
    have z : 2^n%3=0 := by rw [←k,Nat.mul_mod]; simp
    rcases powTwoMod n with h|h <;> omega
  · have gg : g=4 := by omega
    subst g
    have log4 : Nat.log2 4=2 := by decide
    rw [log4] at hc
    change c=4 at hc
    have ⟨x3p,x3l,x3m⟩ := hx 3 (by decide) (by decide)
    have ne1 : x 3≠1 := by
      intro h
      rw [h,Nat.mul_one,Nat.mod_eq_of_lt (show 3<q by omega),hc] at x3m
      contradiction
    have ne2 : x 3≠2 := by
      intro h
      rw [h,show 3*2=6 by decide,Nat.mod_eq_of_lt (show 6<q by omega),hc] at x3m
      contradiction
    have ne4 : x 3≠4 := by
      intro h
      rw [h,show 3*4=12 by decide,hc] at x3m
      have lo := Nat.mod_add_div 12 q
      exact noDvd (q:=q) (n:=8) (by decide) (by omega) ⟨12/q,by omega⟩
    have eq3 : x 3=3 := by omega
    rw [eq3,show 3*3=9 by decide,hc] at x3m
    have lo := Nat.mod_add_div 9 q
    exact noDvd (q:=q) (n:=5) (by decide) (by omega) ⟨9/q,by omega⟩

theorem complementary_residue {q r u v : Nat} (hr : 0<r) (rl : r<q)
    (um : u%q=r) (z : (u+v)%q=0) : v%q=q-r := by
  have h := Nat.add_mod u v q
  rw [z,um] at h
  have good : r+v%q<2*q := by
    have := Nat.mod_lt v (by omega : 0<q)
    omega
  have div := Nat.dvd_of_mod_eq_zero h.symm
  have ge := Nat.le_of_dvd (show 0<r+v%q by omega) div
  rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (show r+v%q-q<q by omega)] at h
  omega

theorem first_model {p q D : Nat} (hp : 0<p) (hQ : Pr q) (lt : p<q)
    (unit : ¬q ∣ D) (wide : 1≤q-p)
    (allGood : ∀ j, 0<j → j<p → ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p) :
    ∃ c : Nat, ∃ x : Nat → Nat, Models q (q-p) c x ∧ (D*c)%q=q-p := by
  let j s := Gap21.nextk p D q s
  let x s := q-j s
  let c := x 1
  have vals (s : Nat) (pos : 0<s) (le : s≤q-p) :
      0<x s ∧ x s≤q-p ∧ (D*(s*x s))%q=q-p := by
    have sUnit : ¬q ∣ s*D := fun h =>
      (hQ.2 s D h).elim (noDvd pos (by omega)) unit
    have jm : (j s*(s*D))%q=p := Gap21.inv hQ sUnit lt
    have jl : j s<q := Nat.mod_lt _ (by omega)
    have jp : 0<j s := by
      by_cases z : j s=0
      · rw [z,Nat.zero_mul,Nat.zero_mod] at jm
        omega
      · omega
    have jge : p≤j s := by
      by_cases ll : j s<p
      · have y := allGood (j s) jp ll s pos le
        rw [show s*(D*j s)=j s*(s*D) by ac_rfl,jm] at y
        contradiction
      · omega
    have hsum : (j s*(s*D)+D*(s*x s))%q=0 := by
      have iden : j s*(s*D)+D*(s*x s) = q*(D*s) := by
        rw [show j s*(s*D)=D*s*j s by ac_rfl,Nat.mul_assoc D s,← Nat.mul_add]
        dsimp only [x]
        rw [← Nat.mul_add s,Nat.add_comm (j s),Nat.sub_add_cancel (Nat.le_of_lt jl)]
        ac_rfl
      rw [iden,Nat.mul_mod_right]
    exact ⟨by dsimp [x]; omega,by dsimp [x]; omega,complementary_residue hp lt jm hsum⟩
  have h1 := (vals 1 (by decide) wide).2.2
  rw [Nat.one_mul] at h1
  refine ⟨c,x,?_,h1⟩
  intro s ps sl
  obtain ⟨px,lx,m⟩ := vals s ps sl
  exact ⟨px,lx,(F22.cancel hQ unit (m.trans h1.symm)).trans
    (Nat.mod_eq_of_lt (show c<q by have := (vals 1 (by decide) wide).2.1; dsimp [c]; omega))⟩

theorem first_successor_obstruction {p q D : Nat} (hp : 0<p) (hQ : Pr q)
    (lt : p<q) (short : q<2*p) (ge : 4≤q-p) (even : (q-p)%2=0) (unit : ¬q ∣ D) :
    ∃ j, 0<j ∧ j<p ∧ ∃ s, 0<s ∧ s≤q-p ∧ (s*(D*j))%q=p := by
  apply Classical.byContradiction
  intro no
  have allGood : ∀ j, 0<j → j<p → ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p := by
    intro j pj lj s ps ls eq
    exact no ⟨j,pj,lj,s,ps,ls,eq⟩
  obtain ⟨c,x,model,_⟩ := first_model hp hQ lt unit (by omega) allGood
  exact interval_impossible hQ (by omega) ge even model

/-- Global one-prime success at a twin can happen only when the primorial residue is 1. -/
theorem twin_necessary {p q D : Nat} (hp : 0<p) (hQ : Pr q) (twin : q=p+2)
    (short : 4<q) (unit : ¬q ∣ D)
    (allGood : ∀ j, 0<j → j<p → ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p) :
    D%q=1 := by
  obtain ⟨c,x,model,m⟩ := first_model hp hQ (by omega) unit (by omega) allGood
  have pow := (power_value hQ (by omega) model (by omega)).1
  rw [show q-p=2 by omega] at pow
  change c=2 at pow
  rw [pow,Nat.mul_comm D 2] at m
  have m' : (2*D)%q=(2*1)%q := by
    rw [m,Nat.mul_one,Nat.mod_eq_of_lt (show 2<q by omega)]
    omega
  exact (F22.cancel hQ (noDvd (n:=2) (by decide) (by omega)) m').trans
    (Nat.mod_eq_of_lt (show 1<q by omega))

theorem twin_sufficient {p q D : Nat} (odd : p%2=1) (twin : q=p+2)
    (modOne : D%q=1) :
    ∀ j, 0<j → j<p → ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p := by
  intro j _ jl s ps sl hit
  rw [show s*(D*j)=D*(s*j) by ac_rfl, ←Nat.mod_mul_mod,modOne,Nat.one_mul] at hit
  have split : s=1 ∨ s=2 := by omega
  rcases split with rfl|rfl
  · rw [Nat.one_mul,Nat.mod_eq_of_lt (show j<q by omega)] at hit
    omega
  · have he := Nat.mod_add_div (2*j) q
    rw [hit] at he
    have hs : 0=(2*j)/q := by
      by_cases p0 : (2*j)/q=0
      · exact p0.symm
      · have b := Nat.mul_le_mul_left q (Nat.pos_of_ne_zero p0)
        rw [Nat.mul_one] at b
        omega
    rw [←hs,Nat.mul_zero,Nat.add_zero] at he
    omega

theorem one_prime_all_good_iff {p q D : Nat} (hp : 2<p) (pOdd : p%2=1)
    (hQ : Pr q) (qOdd : q%2=1) (lt : p<q) (short : q<2*p) (unit : ¬q ∣ D) :
    (∀ j, 0<j → j<p → ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p) ↔
      q=p+2 ∧ D%q=1 := by
  constructor
  · intro Hg
    by_cases tw : q=p+2
    · exact ⟨tw,twin_necessary (by omega) hQ tw (by omega) unit Hg⟩
    · obtain ⟨j,hj,jl,s,hs,sl,he⟩ :=
        first_successor_obstruction (by omega) hQ lt short (by omega) (by omega) unit
      exact False.elim (Hg j hj jl s hs sl he)
  · rintro ⟨tw,hm⟩
    exact twin_sufficient pOdd tw hm

/-- A fixed eligible prime gives the registered congruence witness
    exactly when it divides some allowed positive progression term. -/
theorem fixed_q_witness_iff {p q D j : Nat} (hp : 0<p) (lt : p<q) (hQ : Pr q)
    (unit : ¬q ∣ D) (jpos : 0<j) (jlt : j<p) :
    (∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p) ↔
      ∃ i, 0<i ∧ i<p ∧ q ∣ p+i*(D*j) := by
  have uq : ¬q ∣ D*j := fun d =>
    (hQ.2 _ _ d).elim unit (noDvd jpos (by omega))
  constructor
  · intro (good)
    let s := Gap21.nextk p D q j
    have qpos : 0<q := by omega
    have sl : s<q := Nat.mod_lt _ qpos
    have sm : (s*(D*j))%q=p := by
      rw [Nat.mul_comm D j]
      exact Gap21.inv hQ (fun d => uq (by rwa [Nat.mul_comm] at d)) lt
    have spos : 0<s := by
      by_cases zero : s=0
      · rw [zero,Nat.zero_mul,Nat.zero_mod] at sm
        omega
      · omega
    have sbig : q-p<s := by
      by_cases sle : s≤q-p
      · exact False.elim (good s spos sle sm)
      · omega
    let i := q-s
    have dip : (i*(D*j))%q=q-p := by
      apply complementary_residue hp lt sm
      dsimp [i]
      rw [←Nat.add_mul,Nat.add_comm s,Nat.sub_add_cancel (by omega : s≤q),Nat.mul_mod_right]
    refine ⟨i, by dsimp [i]; omega, by dsimp [i]; omega, Nat.dvd_of_mod_eq_zero ?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt lt,dip,Nat.add_comm p,Nat.sub_add_cancel (by omega : p≤q),
      Nat.mod_self]
  · rintro ⟨i,ip,il,di⟩ s spos sle eq
    have im : (i*(D*j))%q=q-p :=
      complementary_residue hp lt (Nat.mod_eq_of_lt lt) (Nat.dvd_iff_mod_eq_zero.mp di)
    let t := q-i
    have tm : (t*(D*j))%q=p := by
      have c : (i*(D*j)+t*(D*j))%q=0 := by
        dsimp [t]
        rw [←Nat.add_mul,Nat.add_comm i,Nat.sub_add_cancel (by omega : i≤q),Nat.mul_mod_right]
      have e := complementary_residue (show 0<q-p by omega) (show q-p<q by omega) im c
      exact e.trans (by omega)
    rw [Nat.mul_comm s (D*j)] at eq
    rw [Nat.mul_comm t (D*j)] at tm
    have e := F22.cancel hQ uq (eq.trans tm.symm)
    have tl : t<q := by dsimp [t]; omega
    rw [Nat.mod_eq_of_lt (show s<q by omega),Nat.mod_eq_of_lt tl] at e
    dsimp [t] at e
    omega

theorem far_no_uniform_prime {p q D : Nat} (hp : 5≤p) (pOdd : p%2=1)
    (hQ : Pr q) (far : 2*p≤q) (unit : ¬q ∣ D) :
    ¬ (∀ j, 0<j → j<p → ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p) := by
  intro allGood
  let x j := Gap21.nextk (q-p) D q j
  have vals (j : Nat) (jp : 0<j) (jl : j≤p-1) :
      0<x j ∧ x j≤p-1 ∧ (D*(j*x j))%q=q-p := by
    have ux : ¬q ∣ j*D := fun d => (hQ.2 _ _ d).elim (noDvd jp (by omega)) unit
    have xm : (x j*(j*D))%q=q-p := Gap21.inv hQ ux (by omega)
    have xl : x j<q := Nat.mod_lt _ (by omega)
    obtain ⟨i,ip,il,di⟩ :=
      (fixed_q_witness_iff (by omega) (by omega) hQ unit jp (by omega)).mp
        (allGood j jp (by omega))
    have im : (i*(j*D))%q=q-p := by
      rw [Nat.mul_comm j D]
      exact complementary_residue (show 0<p by omega) (show p<q by omega)
        (Nat.mod_eq_of_lt (show p<q by omega)) (Nat.dvd_iff_mod_eq_zero.mp di)
    rw [Nat.mul_comm (x j) (j*D)] at xm
    rw [Nat.mul_comm i (j*D)] at im
    have eq := F22.cancel hQ ux (xm.trans im.symm)
    rw [Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt (show i<q by omega)] at eq
    exact ⟨by omega,by omega, by rw [show D*(j*x j)=(j*D)*x j by ac_rfl,xm]⟩
  have one := (vals 1 (by decide) (by omega)).2.2
  rw [Nat.one_mul] at one
  have hx : Models q (p-1) (x 1) x := by
    intro j jp jl
    obtain ⟨xp,xu,xm⟩ := vals j jp jl
    exact ⟨xp,xu,(F22.cancel hQ unit (xm.trans one.symm)).trans
      (Nat.mod_eq_of_lt (show x 1<q by have := (vals 1 (by decide) (by omega)).2.1; omega))⟩
  exact interval_impossible hQ (by omega) (by omega) (by omega) hx

theorem global_uniform_prime_iff {p q D : Nat} (hp : 5≤p) (pOdd : p%2=1)
    (hQ : Pr q) (qOdd : q%2=1) (lt : p<q) (unit : ¬q ∣ D) :
    (∀ j, 0<j → j<p → ∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p) ↔
      q=p+2 ∧ D%q=1 := by
  constructor
  · intro allGood
    by_cases near : q<2*p
    · exact (one_prime_all_good_iff (by omega) pOdd hQ qOdd lt near unit).mp allGood
    · exact False.elim (far_no_uniform_prime hp pOdd hQ (by omega) unit allGood)
  · rintro ⟨eq,hm⟩
    exact twin_sufficient pOdd eq hm

end A033188FirstSuccessor
#print axioms A033188FirstSuccessor.double
#print axioms A033188FirstSuccessor.power_chain
#print axioms A033188FirstSuccessor.power_value
#print axioms A033188FirstSuccessor.interval_impossible

#print axioms A033188FirstSuccessor.complementary_residue
#print axioms A033188FirstSuccessor.first_model
#print axioms A033188FirstSuccessor.first_successor_obstruction
#print axioms A033188FirstSuccessor.twin_necessary
#print axioms A033188FirstSuccessor.twin_sufficient
#print axioms A033188FirstSuccessor.one_prime_all_good_iff
#print axioms A033188FirstSuccessor.fixed_q_witness_iff
#print axioms A033188FirstSuccessor.far_no_uniform_prime
#print axioms A033188FirstSuccessor.global_uniform_prime_iff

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
namespace A033188FirstSuccessor
open F22

theorem composite_small_prime {n : Nat} (hn : 1<n) (no : ¬ Pr n) :
    ∃ q, Pr q ∧ q ∣ n ∧ q*q≤n := by
  have ex : ∃ a, 1<a ∧ a ∣ n ∧ a≠n := by
    apply Classical.byContradiction
    intro he
    exact no (irr hn (fun a ha ad => Classical.byContradiction (fun eq => he ⟨a,ha,ad,eq⟩)))
  obtain ⟨a,ha,⟨b,fac⟩,neq⟩ := ex
  have hb : 1<b := by
    by_cases h : b=0
    · rw [h,Nat.mul_zero] at fac
      omega
    · by_cases k : b=1
      · exact False.elim (neq (by simpa [k] using fac.symm))
      · omega
  have take (a b : Nat) (ha : 1<a) (le : a≤b) (fac : n=a*b) :
       ∃ q, Pr q ∧ q ∣ n ∧ q*q≤n := by
    obtain ⟨q,hq,qd,hq'⟩ := minDiv ha
    have ql := Nat.le_of_dvd (show 0<a by omega) qd
    have qb := Nat.le_trans ql le
    exact ⟨q,irr hq hq',fac ▸ Nat.dvd_trans qd (Nat.dvd_mul_right a b),
      fac ▸ Nat.mul_le_mul ql qb⟩
  rcases Nat.le_total a b with le|le
  · exact take a b ha le fac
  · exact take b a hb le (fac.trans (Nat.mul_comm _ _))

/-- The exact registered prime witness is equivalent to nonprimality of some allowed
    positive progression term when D has the elementary actual primorial properties. -/
theorem composite_iff_registered_witness {p D j : Nat} (hp : Pr p)
    (Dlarge : (p-1)*(p-1)≤D) (Du : ¬p ∣ D)
    (Dsmall : ∀ q, Pr q → q<p → q ∣ D)
    (Drough : ∀ q, Pr q → p<q → ¬q ∣ D) (jp : 0<j) (jl : j<p) :
    (∃ i, 0<i ∧ i<p ∧ ¬Pr (p+i*(D*j))) ↔
      ∃ q, Pr q ∧ p<q ∧ q<p+D ∧ (∀ s, 0<s → s≤q-p → (s*(D*j))%q≠p) := by
  have pl := hp.1
  constructor
  · rintro ⟨i,ip,il,no⟩
    let n := p+i*(D*j)
    have hn : 1<n := Nat.lt_of_lt_of_le pl (Nat.le_add_right _ _)
    obtain ⟨q,hq,dq,qbound⟩ := composite_small_prime hn no
    have qPos := hq.1
    have qbig : p<q := by
      by_cases eq : q=p
      · subst q
        have dN : p ∣ p+i*(D*j) := dq
        have dI : p ∣ i*(D*j) := by simpa only [Nat.add_sub_cancel_left] using
          (Nat.dvd_sub dN (Nat.dvd_refl p))
        have dDj := (hp.2 _ _ dI).resolve_left (noDvd ip il)
        exact False.elim ((hp.2 _ _ dDj).elim Du (noDvd jp jl))
      · by_cases small : q<p
        · have dd := Dsmall q hq small
          have dif : q ∣ i*(D*j) :=
            Nat.dvd_trans dd (Nat.dvd_trans (Nat.dvd_mul_right _ j) (Nat.dvd_mul_left (D*j) i))
          have dN : q ∣ p+i*(D*j) := dq
          have dp : q ∣ p := by simpa only [Nat.add_sub_cancel] using (Nat.dvd_sub dN dif)
          exact False.elim (eq (R19.primeDivisor hp dp qPos))
        · omega
    have npm : n≤p+D*D := by
      change p+i*(D*j)≤p+D*D
      rw [show i*(D*j)=D*(i*j) by ac_rfl]
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (Nat.mul_le_mul (show i≤p-1 by omega) (show j≤p-1 by omega)) Dlarge
    have nL : n < (p+D)*(p+D) := by
      have b := Nat.mul_lt_mul_of_pos_left pl (show 0<p by omega)
      rw [Nat.mul_one] at b
      rw [Nat.add_mul,Nat.mul_add p,Nat.mul_add D]
      omega
    have qL : q<p+D := by
      by_cases c : p+D≤q
      · have e := Nat.mul_le_mul c c
        omega
      · omega
    exact ⟨q,hq,qbig,qL,(fixed_q_witness_iff (by omega) qbig hq (Drough q hq qbig) jp jl).mpr
        ⟨i,ip,il,dq⟩⟩
  · rintro ⟨q,hq,ql,qu,good⟩
    obtain ⟨i,ip,il,hit⟩ :=
      (fixed_q_witness_iff (by omega) ql hq (Drough q hq ql) jp jl).mp good
    refine ⟨i,ip,il,?_⟩
    intro hN
    have eq := R19.primeDivisor hN hit hq.1
    have e := Nat.mul_le_mul_left D (show 1≤j by omega)
    rw [Nat.mul_one] at e
    have v := Nat.mul_le_mul_right (D*j) (show 1≤i by omega)
    rw [Nat.one_mul] at v
    omega

end A033188FirstSuccessor
#print axioms A033188FirstSuccessor.composite_small_prime
#print axioms A033188FirstSuccessor.composite_iff_registered_witness
