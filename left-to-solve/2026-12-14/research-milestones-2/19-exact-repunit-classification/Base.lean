import Init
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

def AllPr (l : List Nat) := ∀ p ∈ l, Pr p

theorem split (l : List Nat) (hl : AllPr l) (a b : Nat) (h : l.prod = a*b) :
    ∃ u v : List Nat, AllPr u ∧ AllPr v ∧ u.prod=a ∧ v.prod=b ∧ u.length+v.length=l.length := by
  induction l generalizing a b with
  | nil =>
    change 1=a*b at h
    have e : a=1 := by
      have ha : a ∣ 1 := h.symm ▸ Nat.dvd_mul_right a b
      simpa using ha
    have f : b=1 := by rw [e,Nat.one_mul] at h; exact h.symm
    exact ⟨[],[],hl,hl,e.symm,f.symm,rfl⟩
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have ht : AllPr l := fun q hq => hl q (List.mem_cons_of_mem p hq)
    have add (u : List Nat) (hu : AllPr u) : AllPr (p::u) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h'
      · exact hp
      · exact hu _ h'
    have hh := hp.1
    rcases hp.2 a b (h ▸ Nat.dvd_mul_right p l.prod) with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [List.prod_cons,Nat.mul_assoc] at h
      obtain ⟨u,v,hu,hv,eu,ev,len⟩ := ih ht k b (Nat.eq_of_mul_eq_mul_left (by omega) h)
      exact ⟨p::u,v,add u hu,hv,by simp [eu],ev,by simp; omega⟩
    · rw [List.prod_cons,Nat.mul_left_comm a p] at h
      obtain ⟨u,v,hu,hv,eu,ev,len⟩ := ih ht a k (Nat.eq_of_mul_eq_mul_left (by omega) h)
      exact ⟨u,p::v,hu,add v hv,eu,by simp [ev],by simp; omega⟩

def Bound (x k : Nat) := ∀ l : List Nat, AllPr l → l.prod=x → k ≤ l.length

theorem mulbound {a b i j : Nat} (ha : Bound a i) (hb : Bound b j) : Bound (a*b) (i+j) := by
  intro l hl h
  obtain ⟨u,v,hu,hv,eu,ev,len⟩ := split l hl a b h
  rw [← len]
  exact Nat.add_le_add (ha u hu eu) (hb v hv ev)

theorem one {x : Nat} (h : 1 < x) : Bound x 1 := by
  intro l _ eq
  cases l with
  | nil => simp at eq; omega
  | cons => simp

theorem two {x : Nat} (h : 3 < x) (hc : 3^(x-1)%x ≠ 1) : Bound x 2 := by
  intro l hl eq
  cases l with
  | nil => simp at eq; omega
  | cons a l =>
    cases l with
    | nil =>
      simp at eq
      subst a
      exact False.elim (hc (fermat (hl x List.mem_cons_self)
        (fun hd => Nat.not_le_of_gt h (Nat.le_of_dvd (by decide) hd))))
    | cons => simp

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


#print axioms split
#print axioms fast
#print axioms two
end F22
