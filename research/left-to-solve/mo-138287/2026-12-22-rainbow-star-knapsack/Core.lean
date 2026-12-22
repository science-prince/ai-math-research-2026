import Lean

namespace MO138287Rainbow

abbrev Item := Nat × Nat

def mass (xs : List Item) : Nat := (xs.map Prod.fst).sum

def loss (xs : List Item) : Nat := (xs.map Prod.snd).sum

@[simp] theorem mass_nil : mass [] = 0 := rfl

@[simp] theorem loss_nil : loss [] = 0 := rfl

@[simp] theorem mass_cons (a : Item) (xs : List Item) :
    mass (a :: xs) = a.1 + mass xs := rfl

@[simp] theorem loss_cons (a : Item) (xs : List Item) :
    loss (a :: xs) = a.2 + loss xs := rfl

@[simp] theorem mass_append (xs ys : List Item) :
    mass (xs ++ ys) = mass xs + mass ys := by
  simp [mass, List.sum_append]

@[simp] theorem loss_append (xs ys : List Item) :
    loss (xs ++ ys) = loss xs + loss ys := by
  simp [loss, List.sum_append]

def residues (s r : Nat) : List Item → List Nat
  | [] => [r % s]
  | a :: xs => r % s :: residues s (r + a.1) xs

@[simp] theorem residues_length (s r : Nat) (xs : List Item) :
    (residues s r xs).length = xs.length + 1 := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih => simp [residues, ih]

theorem residues_mem (s r b : Nat) (xs : List Item) :
    b ∈ residues s r xs ↔
      ∃ p q, xs = p ++ q ∧ b = (r + mass p) % s := by
  induction xs generalizing r with
  | nil =>
    constructor
    · intro h
      refine ⟨[], [], rfl, ?_⟩
      simpa [residues] using h
    · rintro ⟨p, q, h, h'⟩
      have hp := ((by simpa using h) : p = [] ∧ q = []).1
      subst p
      simpa [residues] using h'
  | cons a xs ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨[], a :: xs, rfl, by simpa using h⟩
      · obtain ⟨p, q, hp, hq⟩ := (ih (r+a.1)).mp h
        exact ⟨a :: p, q, by simp [hp], by simpa [Nat.add_assoc] using hq⟩
    · rintro ⟨p, q, h, hr⟩
      cases p with
      | nil => exact List.mem_cons.mpr (Or.inl (by simpa using hr))
      | cons t p =>
        obtain ⟨rfl,h'⟩ : a = t ∧ xs = p ++ q := by simpa using h
        exact List.mem_cons.mpr (Or.inr ((ih (r+a.1)).mpr
          ⟨p, q, h', by simpa [Nat.add_assoc] using hr⟩))

theorem modular_cancel_zero (s r a : Nat) (hs : 0 < s)
    (h : (r + a) % s = r % s) : a % s = 0 := by
  have hr := Nat.mod_lt r hs
  have ha := Nat.mod_lt a hs
  have hm : (r % s + a % s) % s = r % s := (Nat.add_mod r a s).symm.trans h
  by_cases hlt : r % s + a % s < s
  · rw [Nat.mod_eq_of_lt hlt] at hm
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : s ≤ r % s + a % s),
      Nat.mod_eq_of_lt (by omega : r % s + a % s - s < s)] at hm
    omega

theorem repeated_residue_split (s r : Nat) (hs : 0 < s) (xs : List Item)
    (h : ¬ (residues s r xs).Nodup) :
    ∃ p c q, xs = p ++ c ++ q ∧ c ≠ [] ∧ mass c % s = 0 := by
  induction xs generalizing r with
  | nil => simp [residues] at h
  | cons a xs ih =>
    by_cases hm : r % s ∈ residues s (r+a.1) xs
    · obtain ⟨p, q, hsplit, heq⟩ := (residues_mem s (r+a.1) (r%s) xs).mp hm
      refine ⟨[], a :: p, q, by simp [hsplit], by simp, ?_⟩
      exact modular_cancel_zero s r (mass (a::p)) hs (by simpa [Nat.add_assoc] using heq.symm)
    · have hnext : ¬ (residues s (r+a.1) xs).Nodup := by
        intro hn
        exact h (List.nodup_cons.mpr ⟨hm,hn⟩)
      obtain ⟨p, c, q, hsplit, hc, hz⟩ := ih (r+a.1) hnext
      exact ⟨a :: p, c, q, by simp [hsplit], hc, hz⟩

theorem drop_zero_cycle (s : Nat) (p c q : List Item)
    (hc : mass c % s = 0) :
    mass (p ++ q) % s = mass (p ++ c ++ q) % s := by
  have h : (mass p + mass c) % s = mass p % s := by
    rw [Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod]
  simp only [mass_append]
  rw [← Nat.mod_add_mod (mass p + mass c) s (mass q), h, Nat.mod_add_mod]

theorem simple_residue_bound (s r : Nat) (hs : 0 < s) (xs : List Item)
    (h : (residues s r xs).Nodup) : xs.length < s := by
  have hh : residues s r xs ⊆ List.range s := by
    intro x hx
    apply List.mem_range.mpr
    obtain ⟨p,q,hp,hx⟩ := (residues_mem s r x xs).mp hx
    rw [hx]
    exact Nat.mod_lt _ hs
  have hb := h.length_le_of_subset hh
  simp only [residues_length, List.length_range] at hb
  omega

theorem compress (s : Nat) (hs : 0 < s) (xs : List Item) :
    ∃ ys, ys.Sublist xs ∧ mass ys % s = mass xs % s ∧
      loss ys ≤ loss xs ∧ ys.length < s := by
  classical
  by_cases h : (residues s 0 xs).Nodup
  · exact ⟨xs, List.Sublist.refl _, rfl, Nat.le_refl _, simple_residue_bound s 0 hs xs h⟩
  · obtain ⟨p,c,q,hx,hc,hz⟩ := repeated_residue_split s 0 hs xs h
    have hlt : (p++q).length < xs.length := by
      have hcl : 0 < c.length := List.length_pos_iff.mpr hc
      rw [hx]
      simp only [List.length_append]
      omega
    obtain ⟨ys,hsub,hres,hl,ht⟩ := compress s hs (p++q)
    have hsmall : (p ++ q).Sublist xs := by
      rw [hx,List.append_assoc]
      exact (List.sublist_append_right c q).append_left p
    exact ⟨ys, hsub.trans hsmall, hres.trans (hx ▸ drop_zero_cycle s p c q hz),
      Nat.le_trans hl (by rw [hx]; simp only [loss_append]; omega), ht⟩
termination_by xs.length
decreasing_by simpa using hlt

theorem mass_le (xs : List Item) (D : Nat)
    (h : ∀ x ∈ xs, x.1 ≤ D) : mass xs ≤ xs.length * D := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self)
    have hx := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [mass_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem zero_padding (s k m : Nat) (hle : m ≤ k) (hmod : m % s = k % s) :
    ∃ q, m + s*q = k := by
  refine ⟨k/s-m/s, ?_⟩
  have hd : m/s ≤ k/s := Nat.div_le_div_right hle
  rw [Nat.mul_sub_left_distrib]
  have hm := Nat.mod_add_div m s
  have hk := Nat.mod_add_div k s
  have hd' := Nat.mul_le_mul_left s hd
  omega

theorem replicate_padding (s q : Nat) :
    mass (List.replicate q (s,0)) = s*q ∧
    loss (List.replicate q (s,0)) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.replicate_succ, mass_cons, loss_cons, ih.1, ih.2, Nat.mul_succ, Nat.zero_add]
    exact ⟨Nat.add_comm _ _, trivial⟩

theorem finite_fill_step (allowed : Item → Prop) (k l : Nat) (hk : k ≠ 0)
    (hpos : ∀ a, allowed a → 0 < a.1) :
    (∃ xs : List Item, (∀ a ∈ xs, allowed a) ∧ mass xs = k ∧ loss xs = l) ↔
    ∃ a, allowed a ∧ 0 < a.1 ∧ a.1 ≤ k ∧ ∃ ys : List Item,
      (∀ b ∈ ys, allowed b) ∧ mass ys = k-a.1 ∧ a.2 + loss ys = l := by
  constructor
  · rintro ⟨xs,hA,hm,hl⟩
    cases xs with
    | nil => simp_all
    | cons a xs =>
      have hu := hA a List.mem_cons_self
      simp only [mass_cons,loss_cons] at hm hl
      exact ⟨a,hu,hpos a hu,by omega,xs,fun b hb => hA b (List.mem_cons_of_mem _ hb),by omega,hl⟩
  · rintro ⟨a,hA,_,hle,ys,hys,hk,hl⟩
    refine ⟨a::ys, (List.forall_mem_cons).mpr ⟨hA,hys⟩, ?_, hl⟩
    simp only [mass_cons]
    omega

theorem residue_bounded_equivalence
    (allowed : Item → Prop) (s D n k t L : Nat)
    (hs : 0 < s) (hD : ∀ a, allowed a → a.1 ≤ D) (hzero : allowed (s,0))
    (ht : t ≤ n) (hk : n + (s-1)*D ≤ k) :
    (∃ xs : List Item, (∀ a ∈ xs, allowed a) ∧ mass xs+t = k ∧ loss xs ≤ L) ↔
    (∃ ys : List Item, (∀ a ∈ ys, allowed a) ∧
      (mass ys+t) % s = k % s ∧ loss ys ≤ L ∧ ys.length < s) := by
  constructor
  · rintro ⟨xs,hA,hm,hl⟩
    obtain ⟨ys,hy,hres,hyL,hys⟩ := compress s hs xs
    refine ⟨ys,fun a ha => hA a (hy.subset ha), ?_, Nat.le_trans hyL hl,hys⟩
    have he : (mass ys+t)%s = (mass xs+t)%s := by
      rw [Nat.add_mod (mass ys) t s, Nat.add_mod (mass xs) t s, hres]
    exact he.trans (congrArg (fun x => x % s) hm)
  · rintro ⟨ys,hA,hres,hl,hy⟩
    have hb := mass_le ys D (fun a ha => hD a (hA a ha))
    have hc : ys.length ≤ s-1 := by omega
    have hd := Nat.mul_le_mul_right D hc
    have he : mass ys+t ≤ k := by omega
    obtain ⟨q,hq⟩ := zero_padding s k (mass ys+t) he hres
    have hp := replicate_padding s q
    refine ⟨ys ++ List.replicate q (s,0), ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hA a ha
      · have h := (List.mem_replicate.mp ha).2
        simpa [h] using hzero
    · simp only [mass_append,hp.1]
      omega
    · simpa [hp.2] using hl

def fixedLoss (allowed : Item → Prop) (k t L : Nat) : Prop :=
  ∃ xs : List Item, (∀ a ∈ xs, allowed a) ∧ mass xs+t=k ∧ loss xs≤L

def residueLoss (allowed : Item → Prop) (s r t L : Nat) : Prop :=
  ∃ xs : List Item, (∀ a ∈ xs, allowed a) ∧ (mass xs+t)%s=r%s ∧ loss xs≤L

theorem fixed_loss_period (allowed : Item → Prop) (s D n k t L : Nat)
    (hs : 0 < s) (hD : ∀ a, allowed a → a.1 ≤ D) (hzero : allowed (s,0))
    (ht : t ≤ n) (hk : n+(s-1)*D ≤ k) :
    fixedLoss allowed k t L ↔ fixedLoss allowed (k+s) t L := by
  unfold fixedLoss
  rw [residue_bounded_equivalence allowed s D n k t L hs hD hzero ht hk,
      residue_bounded_equivalence allowed s D n (k+s) t L hs hD hzero ht (by omega)]
  simp

theorem residue_zero_shift (allowed : Item → Prop) (s a r t L : Nat)
    (hs : 0<s) (ha : allowed (a,0)) :
    residueLoss allowed s r t L ↔ residueLoss allowed s (r+a) t L := by
  constructor
  · rintro ⟨xs,hA,hr,hl⟩
    refine ⟨xs++[(a,0)], ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hA _ hv
      · have hv' : v=(a,0) := List.mem_singleton.mp hv
        exact hv' ▸ ha
    · simp only [mass_append,mass_cons,mass_nil,Nat.add_zero]
      rw [Nat.add_right_comm (mass xs) a t, Nat.add_mod (mass xs+t) a s,
        Nat.add_mod r a s, hr]
    · simpa only [loss_append,loss_cons,loss_nil,Nat.add_zero] using hl
  · rintro ⟨xs,hA,hr,hl⟩
    have hp := replicate_padding a (s-1)
    refine ⟨xs++List.replicate (s-1) (a,0), ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hA _ hv
      · exact (List.mem_replicate.mp hv).2 ▸ ha
    · simp only [mass_append,hp.1]
      rw [Nat.add_right_comm (mass xs) (a*(s-1)) t,
        Nat.add_mod (mass xs+t) (a*(s-1)) s, hr,
        ← Nat.add_mod (r+a) (a*(s-1)) s,
        Nat.add_assoc]
      have he : a+a*(s-1) = a*s := by
        rw [Nat.add_comm, ← Nat.mul_succ]
        congr 1
        omega
      simp [he]
    · simpa [hp.2] using hl

theorem cyclic_slot_injective (c b m u v : Nat) (hc : 0<c) (hm : m≤c)
    (hu : u<m) (hv : v<m) (he : (b+u)%c = (b+v)%c) : u=v := by
  by_cases huv : u ≤ v
  · have h : (b+u+(v-u))%c = (b+u)%c := by
      have heq : b+u+(v-u)=b+v := by omega
      exact heq ▸ he.symm
    have hz := modular_cancel_zero c (b+u) (v-u) hc h
    rw [Nat.mod_eq_of_lt (by omega : v-u<c)] at hz
    omega
  · have h : (b+v+(u-v))%c = (b+v)%c := by
      have heq : b+v+(u-v)=b+u := by omega
      exact heq ▸ he
    have hz := modular_cancel_zero c (b+v) (u-v) hc h
    rw [Nat.mod_eq_of_lt (by omega : u-v<c)] at hz
    omega

theorem contiguous_sum_slot (caps : List Nat) (i : Nat) (hi : i<caps.sum) :
    ∃ p m q, caps=p++m::q ∧ p.sum ≤ i ∧ i<p.sum+m := by
  induction caps generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    simp only [List.sum_cons] at hi
    by_cases h : i<a
    · exact ⟨[],a,as,rfl,Nat.zero_le i,by simpa using h⟩
    · obtain ⟨p,m,q,hx,hl,hr⟩ := ih (i-a) (by omega)
      refine ⟨a::p,m,q,by simp [hx],?_,?_⟩ <;>
        simp only [List.sum_cons] <;> omega

theorem endpoint_covers_initial (c r : Nat) (caps : List Nat)
    (hr : r < min c caps.sum) :
    ∃ p m q t, caps=p++m::q ∧ t<m ∧ (p.sum+t)%c=r := by
  obtain ⟨p,m,q,hx,hl,hr'⟩ := contiguous_sum_slot caps r (by omega)
  refine ⟨p,m,q,r-p.sum,hx,by omega,?_⟩
  have he : p.sum+(r-p.sum)=r := by omega
  rw [he, Nat.mod_eq_of_lt (by omega : r<c)]

end MO138287Rainbow


namespace MO138287StarBlocks

variable {V : Type} (A : V → V → Prop)

def independent (B : V → Prop) :=
  ∀ ⦃u v⦄, B u → B v → ¬ A u v

def step (B : V → Prop) (u : V) : V → Prop :=
  fun v => u = v ∨ (B v ∧ ¬ A u v)

def finish (B : V → Prop) : List V → V → Prop
  | [] => B
  | u :: xs => finish (step A B u) xs

def legal (B : V → Prop) : List V → Prop
  | [] => True
  | u :: xs => ¬ B u ∧ legal (step A B u) xs

def scans (B : V → Prop) (v : V) : List V → Prop
  | [] => B v
  | u :: xs => u = v ∨ (scans B v xs ∧ ¬ A u v)

theorem finish_append (B : V → Prop) (xs ys : List V) :
    finish A B (xs++ys) = finish A (finish A B xs) ys := by
  induction xs generalizing B with
  | nil => rfl
  | cons u xs ih => exact ih (step A B u)

theorem scans_append (B : V → Prop) (v : V) (xs ys : List V) :
    scans A B v (xs++ys) ↔ scans A (fun v => scans A B v ys) v xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih => simp only [List.cons_append, scans, ih]

theorem finish_scan (B : V → Prop) (xs : List V) (v : V) :
    finish A B xs v ↔ scans A B v xs.reverse := by
  induction xs generalizing B with
  | nil => rfl
  | cons u xs ih =>
    simp only [finish, List.reverse_cons, scans_append, ih, scans]
    rfl

theorem legal_append (B : V → Prop) (xs ys : List V) :
    legal A B (xs++ys) ↔ legal A B xs ∧ legal A (finish A B xs) ys := by
  induction xs generalizing B with
  | nil => simp [legal,finish]
  | cons u xs ih =>
    simp only [List.cons_append,legal,finish,ih]
    exact and_assoc.symm

theorem step_independent
    (symm : ∀ ⦃u v⦄, A u v → A v u) (loopless : ∀ u, ¬ A u u)
    (B : V → Prop) (hB : independent A B) (w : V) :
    independent A (step A B w) := by
  intro u v hu hv e
  rcases hu with rfl | ⟨hu, hwu⟩
  · rcases hv with h | ⟨hv,hwv⟩
    · exact loopless _ (h ▸ e)
    · exact hwv e
  · rcases hv with rfl | ⟨hv,hwv⟩
    · exact hwu (symm e)
    · exact hB hu hv e

theorem finish_independent
    (symm : ∀ ⦃u v⦄, A u v → A v u) (loopless : ∀ u, ¬ A u u)
    (B : V → Prop) (hB : independent A B) (xs : List V) :
    independent A (finish A B xs) := by
  induction xs generalizing B with
  | nil => exact hB
  | cons w xs ih => exact ih _ (step_independent A symm loopless B hB w)

theorem legal_nodup_of_ready
    (B : V → Prop) (xs : List V) (hn : xs.Nodup)
    (hready : ∀ u ∈ xs, ¬ B u) : legal A B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons u xs ih =>
    obtain ⟨hu,hxs⟩ := List.nodup_cons.mp hn
    refine ⟨hready u List.mem_cons_self, ih _ hxs ?_⟩
    intro v hv hblock
    rcases hblock with he | ⟨hb,_⟩
    · exact hu (he.symm ▸ hv)
    · exact hready v (List.mem_cons_of_mem _ hv) hb

def star (b : V × List V) : Prop :=
  b.2 ≠ [] ∧ (b.1 :: b.2).Nodup ∧ ∀ v ∈ b.2, A b.1 v

theorem star_emit (A : V → V → Prop)
    (symm : ∀ ⦃u v⦄, A u v → A v u)
    (B : V → Prop) (hB : independent A B) (b : V × List V)
    (hb : star A b) :
    ∃ w, legal A B w ∧ w.Perm (b.1 :: b.2) := by
  classical
  rcases b with ⟨u,ls⟩
  obtain ⟨hne,hn,he⟩ := hb
  obtain ⟨hu,hnls⟩ := List.nodup_cons.mp hn
  have ready : ∀ (C : V → Prop) (v : V), v ∈ ls → ¬ step A C u v := by
    intro C v hv h
    rcases h with h | ⟨_,hm⟩
    · exact hu (h.symm ▸ hv)
    · exact hm (he v hv)
  by_cases hbu : B u
  · cases ls with
    | nil => exact False.elim (hne rfl)
    | cons v vs =>
      have huv : A u v := he _ List.mem_cons_self
      have hnv : ¬ B v := fun h => hB hbu h huv
      have hnu : ¬ step A B v u := by
        rintro (h | ⟨_,h⟩)
        · exact hu (h ▸ List.mem_cons_self)
        · exact h (symm huv)
      refine ⟨v::u::vs, ⟨hnv,hnu,?_⟩,List.Perm.swap u v vs⟩
      apply legal_nodup_of_ready A _ _ (List.nodup_cons.mp hnls).2
      exact fun w hw => ready _ w (List.mem_cons_of_mem _ hw)
  · exact ⟨u::ls,⟨hbu,legal_nodup_of_ready A _ _ hnls (ready B)⟩,List.Perm.refl _⟩

def flatten (bs : List (V × List V)) : List V :=
  bs.flatMap (fun b => b.1 :: b.2)

theorem all_stars_emit
    (symm : ∀ ⦃u v⦄, A u v → A v u) (loopless : ∀ u, ¬ A u u)
    (B : V → Prop) (hB : independent A B) (bs : List (V × List V))
    (hs : ∀ b ∈ bs, star A b) :
    ∃ w, legal A B w ∧ w.Perm (flatten bs) := by
  induction bs generalizing B with
  | nil => exact ⟨[],trivial,List.Perm.refl _⟩
  | cons b bs ih =>
    obtain ⟨x,hx,hxp⟩ := star_emit A symm B hB b (hs b List.mem_cons_self)
    have hB' := finish_independent A symm loopless B hB x
    obtain ⟨y,hy,hyp⟩ := ih _ hB' (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    have hp := hxp.append hyp
    exact ⟨x++y,(legal_append A B x y).mpr ⟨hx,hy⟩, hp⟩

theorem ready_singles_then_stars
    (symm : ∀ ⦃u v⦄, A u v → A v u) (loopless : ∀ u, ¬ A u u)
    (B : V → Prop) (hB : independent A B)
    (xs : List V) (hx : xs.Nodup) (hready : ∀ u ∈ xs, ¬ B u)
    (bs : List (V × List V)) (hs : ∀ b ∈ bs, star A b) :
    ∃ w, legal A B w ∧ w.Perm (xs ++ flatten bs) := by
  have hxb := finish_independent A symm loopless _ hB xs
  obtain ⟨y,hy,hyp⟩ := all_stars_emit A symm loopless _ hxb bs hs
  exact ⟨xs++y,(legal_append A _ xs y).mpr
    ⟨legal_nodup_of_ready A _ _ hx hready,hy⟩,(List.Perm.refl xs).append hyp⟩

theorem min_sum_le_sum_min (c : Nat) (x : List Nat) :
    min c x.sum ≤ (x.map (min c)).sum := by
  induction x with
  | nil => simp
  | cons v xs ih =>
    simp only [List.sum_cons,List.map_cons]
    omega

theorem incidence_capacity (c : Nat) (x : List Nat)
    (h : c ≤ 1 + x.sum) :
    c ≤ 1 + (x.map (min c)).sum := by
  have h' := min_sum_le_sum_min c x
  omega

theorem blocked_capacity (c : Nat) (x : List Nat)
    (h : c ≤ x.sum) : c ≤ (x.map (min c)).sum := by
  have h' := min_sum_le_sum_min c x
  omega

end MO138287StarBlocks

namespace MO138287EdgeCover

variable {T : Type} (J : T → T → Prop)

def uniqueNeighbour (x : T) : Prop :=
  ∀ ⦃u v⦄, J x u → J x v → u = v

def erased (u v a b : T) : Prop :=
  J a b ∧ ¬(a=u ∧ b=v) ∧ ¬(a=v ∧ b=u)

theorem other_neighbour (u v : T) (hn : ¬ uniqueNeighbour J u) (_huv : J u v) :
    ∃ x, J u x ∧ x ≠ v := by
  classical
  by_cases hx : ∃ x, J u x ∧ x ≠ v
  · exact hx
  · exfalso
    apply hn
    intro a b ha hb
    have hA : a = v := by
      by_cases h : a = v
      · exact h
      · exact False.elim (hx ⟨a,ha,h⟩)
    have hB : b = v := by
      by_cases h : b = v
      · exact h
      · exact False.elim (hx ⟨b,hb,h⟩)
    exact hA.trans hB.symm

theorem erase_preserves_incidence
    (hs : ∀ ⦃u v⦄, J u v → J v u) (hl : ∀ u, ¬ J u u)
    (u v : T) (h : J u v)
    (hu : ¬ uniqueNeighbour J u) (hv : ¬ uniqueNeighbour J v) :
    ∀ x, (∃ y, J x y) → ∃ y, erased J u v x y := by
  classical
  have huv : u ≠ v := by rintro rfl; exact hl u h
  intro x hx
  by_cases hxu : x = u
  · subst x
    obtain ⟨y,hy,hyv⟩ := other_neighbour J u v hu h
    exact ⟨y,hy,fun hp => hyv hp.2,fun hp => huv hp.1⟩
  · by_cases hxv : x = v
    · subst x
      obtain ⟨y,hy,hyu⟩ := other_neighbour J v u hv (hs h)
      exact ⟨y,hy,fun hp => hxu hp.1,fun hp => hyu hp.2⟩
    · obtain ⟨y,hy⟩ := hx
      exact ⟨y,hy,fun hp => hxu hp.1,fun hp => hxv hp.1⟩

theorem minimal_cover_leaf_edge
    (hs : ∀ ⦃u v⦄, J u v → J v u) (hl : ∀ u, ¬ J u u)
    (hm : ∀ u v, J u v →
      ¬ (∀ x, (∃ y, J x y) → ∃ y, erased J u v x y))
    (u v : T) (h : J u v) :
    uniqueNeighbour J u ∨ uniqueNeighbour J v := by
  classical
  by_cases hu : uniqueNeighbour J u
  · exact Or.inl hu
  · by_cases hv : uniqueNeighbour J v
    · exact Or.inr hv
    · exact False.elim (hm u v h (erase_preserves_incidence J hs hl u v h hu hv))

def block (c x : T) : Prop := x = c ∨ J c x

theorem star_block
    (hs : ∀ ⦃u v⦄, J u v → J v u)
    (hm : ∀ ⦃u v⦄, J u v → uniqueNeighbour J u ∨ uniqueNeighbour J v)
    (x : T) (hx : ∃ y, J x y) :
    ∃ c, block J c x ∧ (∃ y, J c y) ∧
      (∀ v, J c v → uniqueNeighbour J v) ∧
      (∀ ⦃v z⦄, block J c v → J v z → block J c z) := by
  classical
  obtain ⟨y,hy⟩ := hx
  have build : ∀ c, block J c x → (∃ y, J c y) →
      (∀ v, J c v → uniqueNeighbour J v) →
      ∃ c, block J c x ∧ (∃ y, J c y) ∧
        (∀ v, J c v → uniqueNeighbour J v) ∧
        (∀ ⦃v z⦄, block J c v → J v z → block J c z) := by
    intro c hcx hcn hleaves
    refine ⟨c,hcx,hcn,hleaves,?_⟩
    intro v z hv hvz
    rcases hv with rfl | hv
    · exact Or.inr hvz
    · exact Or.inl (hleaves _ hv hvz (hs hv))
  by_cases hUx : uniqueNeighbour J x
  · by_cases hUy : uniqueNeighbour J y
    · apply build x (Or.inl rfl) ⟨y,hy⟩
      intro v hv
      simpa [(hUx hv hy)] using hUy
    · apply build y (Or.inr (hs hy)) ⟨x,hs hy⟩
      intro v hv
      exact (hm hv).resolve_left hUy
  · apply build x (Or.inl rfl) ⟨y,hy⟩
    intro v hv
    exact (hm hv).resolve_left hUx

theorem rainbow_block {V : Type} (lab : T → V)
    (hNoSame : ∀ ⦃u v⦄, J u v → lab u ≠ lab v)
    (hMatching : ∀ ⦃c u v⦄, J c u → J c v → lab u = lab v → u = v)
    (c u v : T) (hu : block J c u) (hv : block J c v)
    (hEq : lab u = lab v) : u = v := by
  rcases hu with rfl | hu
  · rcases hv with rfl | hv
    · rfl
    · exact False.elim (hNoSame hv hEq)
  · rcases hv with rfl | hv
    · exact False.elim (hNoSame hu hEq.symm)
    · exact hMatching hu hv hEq

end MO138287EdgeCover
