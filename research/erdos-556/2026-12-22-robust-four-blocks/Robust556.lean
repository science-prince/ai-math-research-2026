import Std
namespace OddCycle556
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

structure Template where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool

def Template.edge (t : Template) (i j : Fin 4) : Bool :=
  match min i.val j.val, max i.val j.val with
  | 0, 1 => t.ab
  | 0, 2 => t.ac
  | 0, 3 => t.ad
  | 1, 2 => t.bc
  | 1, 3 => t.bd
  | 2, 3 => t.cd
  | _, _ => false

def lab (u v w x : Bool) (i : Fin 4) : Bool :=
  match i.val with
  | 0 => u
  | 1 => v
  | 2 => w
  | _ => x

def Triangle (t : Template) :=
  ∃ a b c : Fin 4, a < b ∧ b < c ∧ t.edge a b = t.edge a c ∧ t.edge a b = t.edge b c

def Direct (t : Template) (L : Fin 4 → Bool) :=
  ∃ a b : Fin 4, a < b ∧ t.edge a b = L a ∧ t.edge a b = L b

def Indirect (t : Template) (L : Fin 4 → Bool) :=
  ∃ a b c d : Fin 4, a < d ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    t.edge a b = L a ∧ t.edge b c = L a ∧ t.edge c d = L a ∧ L a = L d

instance (t : Template) : Decidable (Triangle t) := by unfold Triangle; infer_instance
instance (t : Template) (L : Fin 4 → Bool) : Decidable (Direct t L) := by unfold Direct; infer_instance
instance (t : Template) (L : Fin 4 → Bool) : Decidable (Indirect t L) := by unfold Indirect; infer_instance

theorem template_alternatives (a b c d e f u v w x : Bool) :
    let t : Template := ⟨a,b,c,d,e,f⟩
    let L := lab u v w x
    Triangle t ∨ Direct t L ∨ Indirect t L := by
  have h : ∀ a b c d e f u v w x : Bool,
    let t : Template := ⟨a,b,c,d,e,f⟩
    let L := lab u v w x
    Triangle t ∨ Direct t L ∨ Indirect t L := by
    decide
  exact h a b c d e f u v w x

#print axioms template_alternatives
abbrev Vertex (m : Nat) := Fin 4 × Fin m

def Chain {A : Type} (E : A → A → Prop) (s t : A) : List A → Prop
  | [] => E s t
  | g :: tail => E s g ∧ Chain E g t tail

def Used {m : Nat} (l : List (Vertex m)) (g : Fin 4) : List (Fin m) :=
  (l.filter (fun v => v.1 == g)).map Prod.snd

def Bad {m : Nat} (R : Vertex m → Vertex m → Bool)
    (s : Vertex m) (g : Fin 4) : List (Fin m) :=
  (List.finRange m).filter (fun i => !R s (g,i))

def Sym {A : Type} (E : A → A → Prop) := ∀ a b, E a b → E b a

def Dense {m : Nat} (R : Vertex m → Vertex m → Bool)
    (T : Fin 4 → Fin 4 → Prop) (d : Nat) :=
  ∀ s g, T s.1 g → (Bad R s g).length ≤ d

private theorem exists_fresh {m : Nat} (l : List (Fin m)) (h : l.length < m) :
    ∃ i, i ∉ l := by
  classical
  by_cases he : ∃ i, i ∉ l
  · exact he
  · have hh : (List.finRange m) ⊆ l := fun {i} _ => Classical.byContradiction
      (fun hni => he ⟨i,hni⟩)
    have hl := (List.nodup_finRange m).length_le_of_subset hh
    simp at hl
    omega

private theorem length_used {m : Nat} (l : List (Vertex m)) (g : Fin 4) :
    (Used l g).length = (l.map Prod.fst).count g := by
  simp only [Used, List.length_map, List.count_eq_countP, List.countP_map]
  exact List.countP_eq_length_filter.symm

private theorem fresh_vertex {m : Nat} {l : List (Vertex m)} {g : Fin 4} {i : Fin m}
    (hi : i ∉ Used l g) : (g,i) ∉ l := by
  intro h
  apply hi
  exact List.mem_map.mpr ⟨(g,i), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

private theorem edge_of_not_bad {m : Nat} {R : Vertex m → Vertex m → Bool}
    {s : Vertex m} {g : Fin 4} {i : Fin m} (h : i ∉ Bad R s g) :
    R s (g,i) = true := by
  cases hr : R s (g,i) with
  | true => rfl
  | false =>
    exfalso
    apply h
    exact List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hr]⟩

theorem lift_aux {k d : Nat} (hk : 0 < k) (hd : 2*d ≤ k)
    (R : Vertex (2*k) → Vertex (2*k) → Bool) (T : Fin 4 → Fin 4 → Prop)
    (hs : Sym (fun a b => R a b = true)) (ht : Sym T) (H : Dense R T d)
    (tail : List (Fin 4)) :
    ∀ (g : Fin 4) (s t : Vertex (2*k)) (prior : List (Vertex (2*k))),
    (∀ j, (prior.map Prod.fst).count j + (g::tail).count j ≤ k+1) →
    (∀ j, (g::tail).getLast? = some j →
        (prior.map Prod.fst).count j + (g::tail).count j ≤ k) →
    Chain T s.1 t.1 (g::tail) →
    ∃ tau : List (Vertex (2*k)), tau.map Prod.fst = g::tail ∧ tau.Nodup ∧
        (∀ a ∈ tau, a ∉ prior) ∧ Chain (fun a b => R a b = true) s t tau := by
  induction tail with
  | nil =>
    intro g s t prior _ hlast hchain
    change T s.1 g ∧ T g t.1 at hchain
    have hcount := hlast g rfl
    simp at hcount
    have h₁ := H s g hchain.1
    have h₂ := H t g (ht g t.1 hchain.2)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Used prior g ++ Bad R s g ++ Bad R t g := by
      apply exists_fresh
      rw [List.length_append, List.length_append, length_used]
      omega
    have hn : i ∉ Used prior g := by
      intro him
      exact hi (by simp [him])
    have hns : i ∉ Bad R s g := by
      intro him
      exact hi (by simp [him])
    have hnt : i ∉ Bad R t g := by
      intro him
      exact hi (by simp [him])
    refine ⟨[(g,i)], rfl, by simp, ?_, ?_⟩
    · intro a ha
      simp at ha
      subst a
      exact fresh_vertex hn
    · exact ⟨edge_of_not_bad hns, hs _ _ (edge_of_not_bad hnt)⟩
  | cons gnext gs ih =>
    intro g s t prior hmax hlast hchain
    change T s.1 g ∧ Chain T g t.1 (gnext::gs) at hchain
    have hcount := hmax g
    simp only [List.count_cons_self] at hcount
    have h₁ := H s g hchain.1
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Used prior g ++ Bad R s g := by
      apply exists_fresh
      rw [List.length_append, length_used]
      omega
    have hn : i ∉ Used prior g := by intro him; exact hi (by simp [him])
    have hns : i ∉ Bad R s g := by intro him; exact hi (by simp [him])
    let p : Vertex (2*k) := (g,i)
    have hl : ∀ j, ((p::prior).map Prod.fst).count j + (gnext::gs).count j =
        (prior.map Prod.fst).count j + (g::gnext::gs).count j := by
      intro j
      simp only [List.map_cons, List.count_cons, p]
      omega
    obtain ⟨tau, htau, hnd, hfr, hpa⟩ := ih gnext p t (p::prior)
      (fun j => hl j ▸ hmax j)
      (fun j hj => hl j ▸ hlast j (by simpa only [List.getLast?_cons_cons] using hj))
      hchain.2
    refine ⟨p::tau, by simp [htau, p], List.nodup_cons.mpr ⟨?_, hnd⟩, ?_, ?_⟩
    · intro hp
      exact hfr p hp (by simp)
    · intro a ha
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        exact fresh_vertex hn
      · intro hau
        exact hfr a ha (List.mem_cons_of_mem _ hau)
    · exact ⟨edge_of_not_bad hns, hpa⟩

#print axioms lift_aux

def Follow (t : Template) (color : Bool) (i j : Fin 4) : Prop :=
  i ≠ j ∧ t.edge i j = color

private theorem edge_symm (t : Template) (i j : Fin 4) : t.edge i j = t.edge j i := by
  unfold Template.edge
  rw [Nat.min_comm, Nat.max_comm]

private theorem follow_symm (t : Template) (color : Bool) : Sym (Follow t color) := by
  intro i j h
  exact ⟨Ne.symm h.1, (edge_symm t j i).trans h.2⟩

def bounce (a b : Fin 4) : Nat → List (Fin 4)
  | 0 => []
  | n+1 => b :: a :: bounce a b n

private theorem bounce_length (a b : Fin 4) (n : Nat) :
    (bounce a b n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bounce, ih]; omega

private theorem bounce_count (a b j : Fin 4) (n : Nat) :
    (bounce a b n).count j = (if a = j then n else 0) + (if b = j then n else 0) := by
  induction n with
  | zero => simp [bounce]
  | succ n ih =>
    simp only [bounce, List.count_cons, ih, beq_iff_eq]
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha,hb] <;> omega

private theorem bounce_last (a b : Fin 4) (n : Nat) (hn : 0 < n) :
    (bounce a b n).getLast? = some a := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih (by omega)

private theorem bounce_chain (E : Fin 4 → Fin 4 → Prop) {a b z : Fin 4}
    (hab : E a b) (hba : E b a) (rest : List (Fin 4)) (h : Chain E a z rest) (n : Nat) :
    Chain E a z (bounce a b n ++ rest) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨hab, hba, ih⟩

structure Route (k : Nat) (E : Fin 4 → Fin 4 → Prop) (a z : Fin 4) (len : Nat) where
  word : List (Fin 4)
  hne : word ≠ []
  len_eq : word.length = len
  cap : ∀ j, (a::z::word).count j ≤ k+1
  close_cap : ∀ j, word.getLast? = some j → (a::z::word).count j ≤ k
  good : Chain E a z word

def direct_route {k : Nat} (hk : 2 ≤ k) {E : Fin 4 → Fin 4 → Prop}
    (hS : Sym E) {a b : Fin 4} (hab : E a b) (hne : a ≠ b) :
    Route k E a b (2*k-2) := by
  have hlen := bounce_length a b (k-1)
  refine ⟨bounce a b (k-1), ?_, by omega, ?_, ?_, ?_⟩
  · intro he
    simp [he] at hlen
    omega
  · intro j
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      simp [bounce_count, ha, hb] at * <;> omega
  · intro j hlast
    rw [bounce_last a b (k-1) (by omega)] at hlast
    have he : a = j := Option.some.inj hlast
    subst j
    simp [bounce_count, Ne.symm hne]
    omega
  · simpa only [List.append_nil] using bounce_chain E hab (hS _ _ hab) [] hab (k-1)

def three_route {k : Nat} (hk : 2 ≤ k) {E : Fin 4 → Fin 4 → Prop}
    (hS : Sym E) {a b c z : Fin 4}
    (hab : E a b) (hbc : E b c) (hcz : E c z)
    (d₁ : a ≠ b) (d₂ : a ≠ c) (d₃ : a ≠ z)
    (d₄ : b ≠ c) (d₅ : b ≠ z) (d₆ : c ≠ z) :
    Route k E a z (2*k-2) := by
  let word := bounce a b (k-2) ++ [b,c]
  have hlen : word.length = 2*k-2 := by simp [word,bounce_length]; omega
  refine ⟨word, ?_, hlen, ?_, ?_, ?_⟩
  · intro he
    simp [he] at hlen
    omega
  · intro j
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      by_cases hc : c = j <;> by_cases hz : z = j <;>
      simp [word, bounce_count, ha, hb, hc, hz] at * <;> omega
  · intro j hlast
    have he : c = j := by simpa [word] using hlast
    subst j
    simp [word, bounce_count, d₂, d₄, Ne.symm d₆]
    omega
  · exact bounce_chain E hab (hS _ _ hab) [b,c] ⟨hab,hbc,hcz⟩ _

def triangle_route {k : Nat} (hk : 2 ≤ k) {E : Fin 4 → Fin 4 → Prop}
    (hS : Sym E) {a b c : Fin 4}
    (hab : E a b) (hbc : E b c) (hca : E c a)
    (d₁ : a ≠ b) (d₂ : a ≠ c) (d₃ : b ≠ c) :
    Route k E a a (2*k) := by
  let word := bounce a b (k-1) ++ [b,c]
  have hlen : word.length = 2*k := by simp [word,bounce_length]; omega
  refine ⟨word, ?_, hlen, ?_, ?_, ?_⟩
  · intro he
    simp [he] at hlen
    omega
  · intro j
    by_cases ha : a = j <;> by_cases hb : b = j <;> by_cases hc : c = j <;>
      simp [word, bounce_count, ha, hb, hc] at * <;> omega
  · intro j hlast
    have he : c = j := by simpa [word] using hlast
    subst j
    simp [word, bounce_count, d₂, d₃]
    omega
  · exact bounce_chain E hab (hS _ _ hab) [b,c] ⟨hab,hbc,hca⟩ _

theorem lift_route {k d len : Nat} {R : Vertex (2*k) → Vertex (2*k) → Bool}
    {T : Fin 4 → Fin 4 → Prop} (hk : 0 < k) (hd : 2*d ≤ k)
    (hs : Sym (fun a b => R a b = true)) (ht : Sym T) (H : Dense R T d)
    {s t : Vertex (2*k)} (r : Route k T s.1 t.1 len) :
    ∃ tau : List (Vertex (2*k)), tau.length = len ∧ tau.Nodup ∧ s ∉ tau ∧ t ∉ tau ∧
      Chain (fun a b => R a b = true) s t tau := by
  rcases r with ⟨word,hne,hlen,hcap,hclose,hgood⟩
  cases word with
  | nil => contradiction
  | cons g tail =>
    obtain ⟨tau,hm,hn,hfr,hp⟩ := lift_aux hk hd R T hs ht H tail g s t [s,t]
      (by intro j; simpa [List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcap j)
      (by intro j hj; simpa [List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hclose j hj)
      hgood
    have hl := congrArg List.length hm
    simp only [List.length_map] at hl
    exact ⟨tau,hl.trans hlen,hn,fun h => hfr s h (by simp),fun h => hfr t h (by simp),hp⟩

#print axioms direct_route
#print axioms three_route
#print axioms triangle_route
#print axioms lift_route

inductive Shade where
  | green
  | rb (color : Bool)
  deriving DecidableEq

abbrev VWithApex (k : Nat) := Option (Vertex (2*k))

def ColSym {A : Type} (C : A → A → Shade) := ∀ x y, C x y = C y x

def MonoCycle {A : Type} (C : A → A → Shade) (len : Nat) :=
  ∃ color s tail, (s::tail).length = len ∧ (s::tail).Nodup ∧
    Chain (fun a b => C a b = color) s s tail

def BitEdges {k : Nat} (C : VWithApex k → VWithApex k → Shade)
    (color : Bool) (u v : Vertex (2*k)) : Bool := decide (C (some u) (some v) = .rb color)

private theorem bit_symm {k : Nat} {C : VWithApex k → VWithApex k → Shade}
    (S : ColSym C) (color : Bool) : Sym (fun a b => BitEdges C color a b = true) := by
  intro a b h
  simpa [BitEdges, S b a] using h

private theorem chain_map {A B : Type} {E : A → A → Prop} {F : B → B → Prop}
    (f : A → B) (h : ∀ x y, E x y → F (f x) (f y)) {s t : A} {l : List A}
    (hc : Chain E s t l) : Chain F (f s) (f t) (l.map f) := by
  induction l generalizing s with
  | nil => exact h _ _ hc
  | cons x xs ih => exact ⟨h _ _ hc.1, ih hc.2⟩

private theorem chain_snoc {A : Type} {E : A → A → Prop} {s u t : A} {l : List A}
    (H : Chain E s u l) (hextra : E u t) : Chain E s t (l++[u]) := by
  induction l generalizing s with
  | nil => exact ⟨H,hextra⟩
  | cons x xs ih => exact ⟨H.1,ih H.2⟩

private theorem lift_chain {k : Nat} {C : VWithApex k → VWithApex k → Shade}
    {color : Bool} {s t : Vertex (2*k)} {l : List (Vertex (2*k))}
    (hp : Chain (fun a b => BitEdges C color a b = true) s t l) :
    Chain (fun a b => C a b = .rb color) (some s) (some t) (l.map some) :=
  chain_map some (fun a b h => by simpa [BitEdges] using h) hp

private theorem lift_cycle {k : Nat} {C : VWithApex k → VWithApex k → Shade}
    {color : Bool} {s : Vertex (2*k)} {l : List (Vertex (2*k))}
    (hl : l.length = 2*k) (hn : l.Nodup) (hs : s ∉ l)
    (hp : Chain (fun a b => BitEdges C color a b = true) s s l) :
    MonoCycle C (2*k+1) := by
  refine ⟨.rb color, some s, l.map some, by simp [hl], ?_, lift_chain hp⟩
  change ((s::l).map some).Nodup
  exact (List.nodup_cons.mpr ⟨hs,hn⟩).map some (fun _ _ h he => h (Option.some.inj he))

private theorem lift_apex {k : Nat} (hk : 2 ≤ k) {C : VWithApex k → VWithApex k → Shade}
    (S : ColSym C) {color : Bool} {s t : Vertex (2*k)} {l : List (Vertex (2*k))}
    (hl : l.length = 2*k-2) (hn : l.Nodup) (hs : s ∉ l) (ht : t ∉ l) (hst : s ≠ t)
    (hp : Chain (fun a b => BitEdges C color a b = true) s t l)
    (hfrom : C none (some s) = .rb color) (hend : C none (some t) = .rb color) :
    MonoCycle C (2*k+1) := by
  let q := s :: (l ++ [t])
  have hnq : q.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · simp [hs,hst]
    · apply List.nodup_append.mpr
      refine ⟨hn, by simp, ?_⟩
      intro a ha b hb h
      simp at hb
      rw [hb] at h
      exact ht (h ▸ ha)
  refine ⟨.rb color, none, q.map some, ?_, ?_, ?_⟩
  · simp [q,hl]
    omega
  · apply List.nodup_cons.mpr
    refine ⟨?_, hnq.map some (fun _ _ h he => h (Option.some.inj he))⟩
    simp
  · change C none (some s) = .rb color ∧
      Chain (fun a b => C a b = .rb color) (some s) none ((l ++ [t]).map some)
    exact ⟨hfrom, by rw [List.map_append]; exact chain_snoc (lift_chain hp) ((S _ _).trans hend)⟩

private theorem eq_lab (L : Fin 4 → Bool) : L = lab (L 0) (L 1) (L 2) (L 3) := by
  funext u
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide +revert
  rcases h with h | h | h | h <;> subst u <;> rfl

private theorem all_template (t : Template) (L : Fin 4 → Bool) :
    Triangle t ∨ Direct t L ∨ Indirect t L := by
  rw [eq_lab L]
  cases t with
  | mk a b c d e f => exact template_alternatives a b c d e f _ _ _ _

/-- Green-path input is weaker than requiring a green clique in each block. -/
def GreenSpans {k : Nat} (C : VWithApex k → VWithApex k → Shade) :=
  ∀ g : Fin 4, ∃ s t : Vertex (2*k), ∃ l : List (Vertex (2*k)),
    (s::l++[t]).length = 2*k ∧ (s::l++[t]).Nodup ∧
      s.1 = g ∧ t.1 = g ∧ Chain (fun a b => C (some a) (some b) = .green) s t l

theorem robust_cycle {k d : Nat} (hk : 2 ≤ k) (hd : 2*d ≤ k)
    (t : Template) (C : VWithApex k → VWithApex k → Shade) (S : ColSym C)
    (H : ∀ color, Dense (BitEdges C color) (Follow t color) d)
    (Hgreen : GreenSpans C) : MonoCycle C (2*k+1) := by
  classical
  by_cases ha : ∀ g : Fin 4, ∃ i : Fin (2*k), ∃ b, C none (some (g,i)) = .rb b
  · let i (g : Fin 4) := Classical.choose (ha g)
    let L (g : Fin 4) := Classical.choose (Classical.choose_spec (ha g))
    have edgeA (g : Fin 4) : C none (some (g,i g)) = .rb (L g) :=
        Classical.choose_spec (Classical.choose_spec (ha g))
    rcases all_template t L with hΔ | hmatch | hodd
    · obtain ⟨a,b,c,hab,hbc,ha,hb⟩ := hΔ
      let color := t.edge a b
      have dab := Fin.ne_of_lt hab
      have dac := Fin.ne_of_lt (Fin.lt_trans hab hbc)
      have dbc := Fin.ne_of_lt hbc
      let plan := triangle_route hk (follow_symm t color)
        (show Follow t color a b from ⟨dab,rfl⟩)
        (show Follow t color b c from ⟨dbc,hb.symm⟩)
        (follow_symm t color a c ⟨dac,ha.symm⟩) dab dac dbc
      obtain ⟨l,hl,hn,hs,_,hp⟩ := lift_route (by omega) hd (bit_symm S color)
        (follow_symm t color) (H color) (s := (a,i a)) (t := (a,i a)) plan
      exact lift_cycle hl hn hs hp
    · obtain ⟨a,b,hab,hl,hr⟩ := hmatch
      let color := t.edge a b
      let plan := direct_route hk (follow_symm t color)
        (show Follow t color a b from ⟨Fin.ne_of_lt hab,rfl⟩) (Fin.ne_of_lt hab)
      obtain ⟨l,hLen,hn,hs,ht,hp⟩ := lift_route (by omega) hd (bit_symm S color)
        (follow_symm t color) (H color) (s := (a,i a)) (t := (b,i b)) plan
      exact lift_apex hk S hLen hn hs ht (fun h => Fin.ne_of_lt hab (congrArg Prod.fst h)) hp
        (by rw [edgeA a]; exact congrArg Shade.rb hl.symm)
        (by rw [edgeA b]; exact congrArg Shade.rb hr.symm)
    · obtain ⟨a,b,c,z,haz,d₁,d₂,d₄,d₅,d₆,h₁,h₂,h₃,hend⟩ := hodd
      let color := L a
      let plan := three_route hk (follow_symm t color)
        (show Follow t color a b from ⟨d₁,h₁⟩)
        (show Follow t color b c from ⟨d₄,h₂⟩)
        (show Follow t color c z from ⟨d₆,h₃⟩)
        d₁ d₂ (Fin.ne_of_lt haz) d₄ d₅ d₆
      obtain ⟨l,hLen,hn,hs,ht,hp⟩ := lift_route (by omega) hd (bit_symm S color)
        (follow_symm t color) (H color) (s := (a,i a)) (t := (z,i z)) plan
      exact lift_apex hk S hLen hn hs ht (fun h => Fin.ne_of_lt haz (congrArg Prod.fst h)) hp
        (edgeA a) (by rw [edgeA z]; exact congrArg Shade.rb hend.symm)
  · have hg₀ : ∃ g : Fin 4, ¬ ∃ i : Fin (2*k), ∃ b, C none (some (g,i)) = .rb b :=
      Classical.not_forall.mp ha
    obtain ⟨g,hg⟩ := hg₀
    have allgreen (i : Fin (2*k)) : C none (some (g,i)) = .green := by
      cases hh : C none (some (g,i)) with
      | green => rfl
      | rb b => exact (hg ⟨i,b,hh⟩).elim
    obtain ⟨s,z,l,hlen,hn,hs,hz,hchain⟩ := Hgreen g
    have hs' : C none (some s) = .green := by
      have es : (g,s.2) = s := Prod.ext hs.symm rfl
      rw [← es]
      exact allgreen _
    have hz' : C (some z) none = .green := by
      have ez : (g,z.2) = z := Prod.ext hz.symm rfl
      rw [S, ← ez]
      exact allgreen _
    let q := s::l++[z]
    have hnq : (q.map some).Nodup := hn.map some (fun _ _ h he => h (Option.some.inj he))
    refine ⟨.green, none, q.map some, by simpa [q] using congrArg Nat.succ hlen, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by simp, hnq⟩
    · change C none (some s) = .green ∧
        Chain (fun a b => C a b = .green) (some s) none ((l++[z]).map some)
      exact ⟨hs', by rw [List.map_append]; exact chain_snoc (chain_map some (fun _ _ h => h) hchain) hz'⟩

#print axioms robust_cycle

def GreenCliques {k : Nat} (C : VWithApex k → VWithApex k → Shade) :=
  ∀ g : Fin 4, ∀ i j : Fin (2*k), i ≠ j → C (some (g,i)) (some (g,j)) = .green

private theorem chain_clique {A : Type} {E : A → A → Prop} {s t : A} {l : List A}
    (hn : (s::l++[t]).Nodup)
    (hall : ∀ a ∈ s::l++[t], ∀ b ∈ s::l++[t], a ≠ b → E a b) :
    Chain E s t l := by
  induction l generalizing s with
  | nil => exact hall _ (by simp) _ (by simp) (by simpa using hn)
  | cons x xs ih =>
    have hxnot := (List.nodup_cons.mp hn).1
    have hne : s ≠ x := by
      intro he
      apply hxnot
      simp [he]
    exact ⟨hall _ (by simp) _ (by simp) hne,
      ih (List.nodup_cons.mp hn).2
        (fun a ha b hb => hall a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩

theorem span_of_clique {k : Nat} (hk : 2 ≤ k)
    {C : VWithApex k → VWithApex k → Shade} (H : GreenCliques C) : GreenSpans C := by
  intro g
  let v := (List.finRange (2*k)).map (fun i => (g,i))
  have hlen : v.length = 2*k := by simp [v]
  have hn : v.Nodup := (List.nodup_finRange (2*k)).map _
    (fun _ _ he he' => he (congrArg Prod.snd he'))
  have hm (u : Vertex (2*k)) (hu : u ∈ v) : u.1 = g := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hu
    exact (congrArg Prod.fst eq).symm
  cases hv : v with
  | nil => simp [hv] at hlen; omega
  | cons s rest =>
    cases hr : rest.reverse with
    | nil =>
      have hre : rest = [] := by simpa using congrArg List.reverse hr
      simp [hv,hre] at hlen; omega
    | cons z zs =>
      have hre : rest = zs.reverse ++ [z] := by
        simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse hr
      have eq : v = s::zs.reverse++[z] := hv.trans (congrArg (s::·) hre)
      refine ⟨s,z,zs.reverse, eq ▸ hlen, eq ▸ hn, hm _ (by simp [eq]),hm _ (by simp [eq]),?_⟩
      apply chain_clique (eq ▸ hn)
      intro a ha b hb hne
      have hag := hm a (eq.symm ▸ ha)
      have hbg := hm b (eq.symm ▸ hb)
      exact (show C (some a) (some b) = .green from
        (show (g,a.2) = a from Prod.ext hag.symm rfl) ▸
        (show (g,b.2) = b from Prod.ext hbg.symm rfl) ▸
        H g a.2 b.2 (fun h => hne (Prod.ext (hag.trans hbg.symm) h)))

theorem robust_cycle_cliques {k d : Nat} (hk : 2 ≤ k) (hd : 2*d ≤ k)
    (t : Template) (C : VWithApex k → VWithApex k → Shade) (S : ColSym C)
    (H : ∀ color, Dense (BitEdges C color) (Follow t color) d)
    (Hgreen : GreenCliques C) : MonoCycle C (2*k+1) :=
  robust_cycle hk hd t C S H (span_of_clique hk Hgreen)

theorem robust_C9 (t : Template) (C : VWithApex 4 → VWithApex 4 → Shade) (S : ColSym C)
    (H : ∀ color, Dense (BitEdges C color) (Follow t color) 2)
    (Hgreen : GreenCliques C) : MonoCycle C 9 :=
  robust_cycle_cliques (by decide) (by decide) t C S H Hgreen

#print axioms span_of_clique
#print axioms robust_cycle_cliques
#print axioms robust_C9

/-- At k=1 the same four-block class need not force C3. -/
def TinyTemplate : Template := ⟨true, false, true, true, false, false⟩

def index9 : VWithApex 1 → Fin 9
  | none => 8
  | some (g,i) => ⟨2*g.val+i.val, by omega⟩

def shade9 (x y : Fin 9) : Shade :=
  if hx : x.val = 8 then
    if y.val = 8 then .green else .rb (decide (4 ≤ y.val))
  else if hy : y.val = 8 then .rb (decide (4 ≤ x.val))
  else
    let g : Fin 4 := ⟨x.val/2, by omega⟩
    let j : Fin 4 := ⟨y.val/2, by omega⟩
    if g = j then .green else .rb (TinyTemplate.edge g j)

def TinyColor (x y : VWithApex 1) : Shade := shade9 (index9 x) (index9 y)

private theorem index9_injective {x y : VWithApex 1} (h : index9 x = index9 y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      rcases y with ⟨g,i⟩
      have hval := congrArg Fin.val h
      change 8 = 2*g.val+i.val at hval
      omega
  | some x =>
    rcases x with ⟨a,i⟩
    cases y with
    | none => exact (by
        have hval := congrArg Fin.val h
        change 2*a.val+i.val = 8 at hval
        omega)
    | some y =>
      rcases y with ⟨b,j⟩
      have hval := congrArg Fin.val h
      change 2*a.val+i.val = 2*b.val+j.val at hval
      have hag : a = b := Fin.ext (by omega)
      have hig : i = j := Fin.ext (by omega)
      simp [hag,hig]

theorem tiny_symmetry : ColSym TinyColor := by
  intro x y
  exact (show ∀ a b : Fin 9, shade9 a b = shade9 b a from by decide) (index9 x) (index9 y)

theorem tiny_green_cliques : GreenCliques TinyColor := by
  intro g i j h
  exact (show ∀ (g : Fin 4) (i j : Fin 2), i ≠ j →
    TinyColor (some (g,i)) (some (g,j)) = .green from by decide) g i j h

private instance (t : Template) (b : Bool) (g j : Fin 4) :
    Decidable (Follow t b g j) := by unfold Follow; infer_instance

theorem tiny_zero_defects : ∀ color, Dense (BitEdges TinyColor color) (Follow TinyTemplate color) 0 := by
  intro color v j h
  obtain ⟨g,i⟩ := v
  exact (show ∀ (b : Bool) (g : Fin 4) (i : Fin 2) (j : Fin 4), Follow TinyTemplate b g j →
    (Bad (BitEdges TinyColor b) (g,i) j).length ≤ 0 from by decide) color g i j h

private theorem tiny_no_triangle :
    ∀ x y z : Fin 9, x ≠ y → y ≠ z → z ≠ x →
      shade9 x y = shade9 y z → shade9 y z ≠ shade9 z x := by decide

theorem tiny_no_C3 : ¬ MonoCycle TinyColor 3 := by
  intro h
  obtain ⟨color,s,l,hl,hn,hc⟩ := h
  cases l with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil =>
        have hsx : s ≠ x := by
          intro hh
          exact (List.nodup_cons.mp hn).1 (by simp [hh])
        have hsy : s ≠ y := by
          intro hh
          exact (List.nodup_cons.mp hn).1 (by simp [hh])
        have hxy : x ≠ y := by
          intro hh
          exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [hh])
        obtain ⟨e₁,e₂,e₃⟩ := hc
        exact tiny_no_triangle _ _ _
          (fun h => hsx (index9_injective h))
          (fun h => hxy (index9_injective h))
          (fun h => hsy (index9_injective h).symm)
          (e₁.trans e₂.symm) (e₂.trans e₃.symm)
      | cons z zs => simp at hl

#print axioms tiny_symmetry
#print axioms tiny_green_cliques
#print axioms tiny_zero_defects
#print axioms tiny_no_C3

end OddCycle556
