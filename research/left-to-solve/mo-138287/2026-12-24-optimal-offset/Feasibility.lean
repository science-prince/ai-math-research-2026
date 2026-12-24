import Init
namespace LCAFree
variable {α : Type} [DecidableEq α]

def mass (c : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => c x + mass c xs

omit [DecidableEq α] in
theorem mass_zero (c : α → Nat) (V : List α) :
    mass c V = 0 ↔ ∀ x ∈ V, c x = 0 := by
  induction V with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih]

omit [DecidableEq α] in
theorem mass_le (c : α → Nat) {x : α} {V : List α} (h : x ∈ V) :
    c x ≤ mass c V := by
  induction V with
  | nil => simp at h
  | cons y ys ih =>
    rw [mass]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem bump {c d : α → Nat} {u : α} {w : Nat}
    (h : ∀ x, c x = d x + if x = u then w else 0)
    {V : List α} (nd : V.Nodup) :
    mass c V = mass d V + if u ∈ V then w else 0 := by
  induction V with
  | nil => simp [mass]
  | cons y ys ih =>
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp nd
    rw [mass, mass, h y, ih hn]
    by_cases he : y = u
    · subst y; simp [hy]; omega
    · simp [he, Ne.symm he]; omega

omit [DecidableEq α] in
theorem peak (f : α → Nat) (V : List α) (x : α) :
    ∃ u, f x ≤ f u ∧ ∀ y ∈ V, f y ≤ f u := by
  induction V with
  | nil => exact ⟨x, Nat.le_refl _, by simp⟩
  | cons a t ih =>
    obtain ⟨u,hx,h⟩ := ih
    by_cases hu : f a ≤ f u
    · exact ⟨u,hx,by simpa using And.intro hu h⟩
    · refine ⟨a, by omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := h y hy; omega

variable (V : List α) (G : α → α → Bool)
def near (c : α → Nat) (x : α) := mass (fun y => if G x y then c y else 0) V
def ok (F : α → Bool) (c : α → Nat) := ∀ x, c x ≤ (if F x then 0 else 1) + near V G c x
def blocked (F : α → Bool) (u x : α) := decide (x = u) || (F x && !G x u)
def legal (F : α → Bool) : List α → Prop
  | [] => True
  | u :: l => F u = false ∧ legal (blocked G F u) l
def indep (F : α → Bool) := ∀ x y, F x = true → F y = true → G x y = false

theorem splitNear (nd : V.Nodup) (all : ∀ x, x ∈ V)
    {c d : α → Nat} {u : α} (h : ∀ x, c x = d x + if x = u then 1 else 0) (x : α) :
    near V G c x = near V G d x + if G x u then 1 else 0 := by
  unfold near
  have hh : ∀ y, (if G x y then c y else 0) = (if G x y then d y else 0) +
      if y = u then (if G x u then 1 else 0) else 0 := by
    intro y
    by_cases e : y = u
    · subst y; simp [h u]; split <;> simp
    · simp [h y,e]
  simpa [all u] using bump hh nd

omit [DecidableEq α] in
theorem choose (all : ∀ x, x ∈ V) {F : α → Bool} {c : α → Nat}
    (iv : indep G F) (okc : ok V G F c) (pos : mass c V ≠ 0) :
    ∃ u, F u = false ∧ 0 < c u ∧ ∀ v, F v = false → c v ≤ c u := by
  have avail : ∃ x, F x = false ∧ 0 < c x := by
    apply Classical.byContradiction
    intro h
    have z : ∀ x, F x = false → c x = 0 := by
      intro x hx
      exact Nat.eq_zero_of_not_pos (fun hg => h ⟨x,hx,hg⟩)
    apply pos
    apply (mass_zero c V).mpr
    intro x _
    cases e : F x with
    | false => exact z x e
    | true =>
      have zz : near V G c x = 0 := by
        apply (mass_zero _ V).mpr
        intro y _
        cases f : F y
        · simp [z y f]
        · simp [iv x y e f]
      simpa [e, zz] using okc x
  obtain ⟨x,hx,hp⟩ := avail
  obtain ⟨u,h,hmax⟩ := peak (fun v => if F v then 0 else c v) V x
  cases e : F u
  · simp [hx,e] at h
    refine ⟨u,e,by omega,?_⟩
    intro v hv
    simpa [hv,e] using hmax v (all v)
  · simp [hx,e] at h; omega

theorem forward (nd : V.Nodup) (all : ∀ x, x ∈ V)
    (sym : ∀ x y, G x y = G y x) (ir : ∀ x, G x x = false)
    (F : α → Bool) (c : α → Nat) (iv : indep G F) (hc : ok V G F c) :
    ∃ l : List α, legal G F l ∧ l.length = mass c V ∧ ∀ x, l.count x = c x := by
  by_cases z : mass c V = 0
  · exact ⟨[], trivial, z.symm, fun x => by simp [(mass_zero c V).mp z x (all x)]⟩
  obtain ⟨u, hu, hp, hmax⟩ := choose V G all iv hc z
  let d := fun x => c x - if x = u then 1 else 0
  have h : ∀ x, c x = d x + if x = u then 1 else 0 := by
    intro x; unfold d; by_cases e : x = u
    · subst x; simp; omega
    · simp [e]
  have dec : mass c V = mass d V + 1 := by simpa [all u] using bump h nd
  have hi : indep G (blocked G F u) := by
    intro x y hx hy
    simp [blocked] at hx hy
    rcases hx with rfl|⟨hx,hx'⟩ <;> rcases hy with rfl|⟨hy,hy'⟩
    · apply ir
    · rw [sym]; exact hy'
    · exact hx'
    · exact iv x y hx hy
  have hd : ok V G (blocked G F u) d := by
    intro x
    have a := hc x
    have b := h x
    have g := splitNear V G nd all h x
    by_cases e : x = u
    · subst x; simp [blocked,hu,ir] at *; omega
    · by_cases f : G x u = true
      · have m : c u ≤ near V G c x := by
          simpa [near,f] using mass_le (fun y => if G x y then c y else 0) (all u)
        cases k : F x
        · have p := hmax x k
          simp [blocked,e,f,k] at b g ⊢; omega
        · simp [blocked,e,f,k] at a b g ⊢; omega
      · simp [blocked,e,f] at a b g ⊢; omega
  obtain ⟨l, hl, len, cnt⟩ := forward nd all sym ir (blocked G F u) d hi hd
  refine ⟨u :: l, ⟨hu,hl⟩, by simp [len,dec], ?_⟩
  intro x
  rw [List.count_cons, cnt x, h x]; by_cases e : x = u
  · subst x; simp
  · simp [e,Ne.symm e]
termination_by mass c V
decreasing_by exact dec.symm ▸ Nat.lt_succ_self _

theorem backward (nd : V.Nodup) (all : ∀ x, x ∈ V)
    (ir : ∀ x, G x x = false) (F : α → Bool) (l : List α) (hl : legal G F l) :
    ok V G F (fun x => l.count x) := by
  induction l generalizing F with
  | nil => intro x; simp
  | cons u l ih =>
    obtain ⟨hu,ht⟩ := hl
    intro x
    have h : ∀ y, (u::l).count y = l.count y + if y = u then 1 else 0 := by
      intro y; rw [List.count_cons]; by_cases e : y = u
      · subst y; simp
      · simp [e,Ne.symm e]
    have g := splitNear V G nd all (c := fun y => (u::l).count y) (d := fun y => l.count y)
      (u := u) h x
    have a := ih _ ht x
    simp only [g,h x]
    by_cases e : x = u
    · subst x; simp [hu,blocked,ir] at a ⊢; omega
    · cases p : F x <;> cases q : G x u <;> simp [blocked,e,p,q] at a ⊢ <;> omega

theorem feasibility (nd : V.Nodup) (all : ∀ x, x ∈ V)
    (sym : ∀ x y, G x y = G y x) (ir : ∀ x, G x x = false)
    (F : α → Bool) (c : α → Nat) (iv : indep G F) :
    ok V G F c ↔ ∃ l : List α, legal G F l ∧ l.length = mass c V ∧ ∀ x, l.count x = c x := by
  refine ⟨forward V G nd all sym ir F c iv, ?_⟩
  rintro ⟨l,hl,_,cnt⟩
  have a := backward V G nd all ir F l hl
  rwa [show (fun x => l.count x) = c from funext cnt] at a

#print axioms feasibility
end LCAFree
