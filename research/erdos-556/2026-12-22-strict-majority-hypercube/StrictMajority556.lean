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

/- Extension: arbitrary internal colours. Build after the credited Robust556.lean
   from science-prince/ai-math-research-2026#319 (unchanged). -/
namespace OddCycle556
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
set_option warningAsError true

private theorem triangle_free_both (t : Template) :
    ¬ Triangle t → ∀ color : Bool, ∀ i : Fin 4, ∃ j : Fin 4, Follow t color i j := by
  cases t with
  | mk a b c d e f =>
    exact (show ∀ a b c d e f : Bool,
      ¬ Triangle ⟨a,b,c,d,e,f⟩ →
      ∀ color : Bool, ∀ i : Fin 4, ∃ j : Fin 4, Follow ⟨a,b,c,d,e,f⟩ color i j
      from by decide) a b c d e f

private def inner_route {k : Nat} (hk : 2 ≤ k) {E : Fin 4 → Fin 4 → Prop}
    (hS : Sym E) {a b : Fin 4} (hab : E a b) (hne : a ≠ b) :
    Route k E a a (2*k-1) := by
  let word := bounce a b (k-1) ++ [b]
  have hlen : word.length = 2*k-1 := by simp [word,bounce_length]; omega
  refine ⟨word, ?_, hlen, ?_, ?_, ?_⟩
  · intro he
    simp [he] at hlen
    omega
  · intro j
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      simp [word, bounce_count, ha, hb] at * <;> omega
  · intro j hlast
    have he : b = j := by simpa [word] using hlast
    subst j
    simp [word, bounce_count, hne]
    omega
  · exact bounce_chain E hab (hS _ _ hab) [b] ⟨hab,hS _ _ hab⟩ _

private theorem close_inner_edge {k : Nat} (hk : 2 ≤ k)
    {C : VWithApex k → VWithApex k → Shade}
    {color : Bool} {s z : Vertex (2*k)} {l : List (Vertex (2*k))}
    (hl : l.length = 2*k-1) (hn : l.Nodup) (hs : s ∉ l) (hz : z ∉ l)
    (hsz : s ≠ z) (hp : Chain (fun a b => BitEdges C color a b = true) s z l)
    (he : C (some z) (some s) = .rb color) :
    MonoCycle C (2*k+1) := by
  have hfull : (s :: (l ++ [z])).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · simp [hs,hsz]
    · apply List.nodup_append.mpr
      refine ⟨hn, by simp, ?_⟩
      intro a ha b hb h
      simp at hb
      rw [hb] at h
      exact hz (h ▸ ha)
  refine ⟨.rb color, some s, (l ++ [z]).map some, ?_, ?_, ?_⟩
  · simp [hl]; omega
  · change ((s :: (l ++ [z])).map some).Nodup
    exact hfull.map some (fun _ _ h he => h (Option.some.inj he))
  · rw [List.map_append]
    exact chain_snoc (lift_chain hp) he

theorem triangle_or_no_inner {k d : Nat} (hk : 2 ≤ k) (hd : 2*d ≤ k)
    (t : Template) (C : VWithApex k → VWithApex k → Shade) (S : ColSym C)
    (H : ∀ color, Dense (BitEdges C color) (Follow t color) d) :
    MonoCycle C (2*k+1) ∨ GreenCliques C := by
  classical
  by_cases hex : MonoCycle C (2*k+1)
  · exact Or.inl hex
  refine Or.inr ?_
  have ht : ¬ Triangle t := by
    intro h
    apply hex
    obtain ⟨a,b,c,hab,hbc,ha,hb⟩ := h
    let color := t.edge a b
    have dab := Fin.ne_of_lt hab
    have dac := Fin.ne_of_lt (Fin.lt_trans hab hbc)
    have dbc := Fin.ne_of_lt hbc
    let plan := triangle_route hk (follow_symm t color)
      (show Follow t color a b from ⟨dab,rfl⟩)
      (show Follow t color b c from ⟨dbc,hb.symm⟩)
      (follow_symm t color a c ⟨dac,ha.symm⟩) dab dac dbc
    let i : Fin (2*k) := ⟨0, by omega⟩
    obtain ⟨l,hl,hn,hs,_,hp⟩ := lift_route (by omega) hd (bit_symm S color)
      (follow_symm t color) (H color) (s := (a,i)) (t := (a,i)) plan
    exact lift_cycle hl hn hs hp
  intro g i j hij
  cases he : C (some (g,i)) (some (g,j)) with
  | green => rfl
  | rb c =>
    exfalso
    apply hex
    obtain ⟨b,hb⟩ := triangle_free_both t ht c g
    let plan := inner_route hk (follow_symm t c) hb hb.1
    obtain ⟨l,hl,hn,hs,hz,hp⟩ := lift_route (by omega) hd (bit_symm S c)
      (follow_symm t c) (H c) (s := (g,i)) (t := (g,j)) plan
    exact close_inner_edge hk hl hn hs hz (fun h => hij (congrArg Prod.snd h)) hp
      ((S _ _).trans he)

theorem robust_cycle_arbitrary_inner {k d : Nat} (hk : 2 ≤ k) (hd : 2*d ≤ k)
    (t : Template) (C : VWithApex k → VWithApex k → Shade) (S : ColSym C)
    (H : ∀ color, Dense (BitEdges C color) (Follow t color) d) :
    MonoCycle C (2*k+1) := by
  rcases triangle_or_no_inner hk hd t C S H with h | hg
  · exact h
  · exact robust_cycle_cliques hk hd t C S H hg

#print axioms triangle_free_both
#print axioms inner_route
#print axioms close_inner_edge
#print axioms triangle_or_no_inner
#print axioms robust_cycle_arbitrary_inner
end OddCycle556

namespace OddCycle556
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
set_option warningAsError true

abbrev RV (k : Nat) := Vertex (2*k) → Vertex (2*k) → Bool

def PurePath {k : Nat} (R : RV k) (s z : Vertex (2*k)) (a b : Fin 4) (len : Nat) : Prop :=
  ∃ l : List (Vertex (2*k)), l.length = len ∧ l.Nodup ∧ s ∉ l ∧ z ∉ l ∧
    (∀ v ∈ l, v.1 = a ∨ v.1 = b) ∧ Chain (fun x y => R x y = true) s z l

def OppositePaths {k : Nat} (C : VWithApex k → VWithApex k → Shade) (t : Template) :=
  ∀ (color : Bool) (a b : Fin 4), Follow t color a b →
    ∀ (s z : Fin (2*k)) (j : Nat), 2 ≤ j → j ≤ k →
      PurePath (BitEdges C color) (a,s) (b,z) a b (2*j-2)

def SameSidePaths {k : Nat} (C : VWithApex k → VWithApex k → Shade) (t : Template) :=
  ∀ (color : Bool) (a b : Fin 4), Follow t color a b →
    ∀ (s z : Fin (2*k)), s ≠ z →
      PurePath (BitEdges C color) (a,s) (a,z) a b (2*k-1)

private theorem choose_one {k d : Nat} (hd : d < k) {R : RV k} {T : Fin 4 → Fin 4 → Prop}
    (H : Dense R T d) {s : Vertex (2*k)} {a : Fin 4} (ha : T s.1 a) :
    ∃ i : Fin (2*k), R s (a,i) = true := by
  have hh := H s a ha
  obtain ⟨i,hi⟩ := exists_fresh (Bad R s a) (by omega)
  exact ⟨i,edge_of_not_bad hi⟩

private theorem choose_joint {k d : Nat} (hd : d < k) {R : RV k} {T : Fin 4 → Fin 4 → Prop}
    (H : Dense R T d) {s z : Vertex (2*k)} {a : Fin 4} (hs : T s.1 a) (hz : T z.1 a) :
    ∃ i : Fin (2*k), R s (a,i) = true ∧ R z (a,i) = true := by
  have h₁ := H s a hs
  have h₂ := H z a hz
  obtain ⟨i,hi⟩ := exists_fresh (Bad R s a ++ Bad R z a) (by rw [List.length_append]; omega)
  exact ⟨i, edge_of_not_bad (fun h => hi (List.mem_append_left _ h)),
    edge_of_not_bad (fun h => hi (List.mem_append_right _ h))⟩

private theorem distinct_block {k : Nat} {a b : Vertex (2*k)} (h : a.1 ≠ b.1) : a ≠ b :=
  fun h' => h (congrArg Prod.fst h')

private theorem nodup_append_pair {A : Type} {l : List A} {u v : A}
    (hn : l.Nodup) (hu : u ∉ l) (hv : v ∉ l) (huv : u ≠ v) : (l ++ [u,v]).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hn, by simp [huv], ?_⟩
  intro a ha b hb e
  simp at hb
  rcases hb with hb | hb
  · exact hu ((e.trans hb) ▸ ha)
  · exact hv ((e.trans hb) ▸ ha)

private theorem dense_triangle {k d : Nat} (hk : 2 ≤ k) (hd : d < k)
    {C : VWithApex k → VWithApex k → Shade} {t : Template} (S : ColSym C)
    (H : ∀ color, Dense (BitEdges C color) (Follow t color) d)
    (opp : OppositePaths C t) (ht : Triangle t) : MonoCycle C (2*k+1) := by
  obtain ⟨a,b,c,hab,hbc,ha,hb⟩ := ht
  let color := t.edge a b
  have dab := Fin.ne_of_lt hab
  have dac := Fin.ne_of_lt (Fin.lt_trans hab hbc)
  have dbc := Fin.ne_of_lt hbc
  let i : Fin (2*k) := ⟨0,by omega⟩
  let s : Vertex (2*k) := (a,i)
  let z : Vertex (2*k) := (b,i)
  obtain ⟨l,hlen,hn,hs,hz,hm,hp⟩ := opp color a b ⟨dab,rfl⟩ i i k hk (by omega)
  obtain ⟨j,hsc,hzc⟩ := choose_joint hd (H color)
    (s := s) (z := z) (a := c) ⟨dac,ha.symm⟩ ⟨dbc,hb.symm⟩
  let v : Vertex (2*k) := (c,j)
  have hv : v ∉ l := by
    intro h
    rcases hm v h with h | h
    · exact dac h.symm
    · exact dbc h.symm
  have dsz : s ≠ z := distinct_block dab
  have dsv : s ≠ v := distinct_block dac
  have dzv : z ≠ v := distinct_block dbc
  have hs' : s ∉ l := hs
  refine lift_cycle (l := l++[z,v]) (s := s) (C := C) (color := color)
    (by simp [hlen]; omega) (nodup_append_pair hn hz hv dzv) (by simp [hs',dsz,dsv]) ?_
  simpa using chain_snoc
    (chain_snoc hp hzc) (bit_symm S color s v hsc)

private theorem dense_indirect {k d : Nat} (hk : 2 ≤ k) (hd : d < k)
    {C : VWithApex k → VWithApex k → Shade} {t : Template} (S : ColSym C)
    (H : ∀ color, Dense (BitEdges C color) (Follow t color) d)
    (opp : OppositePaths C t) {color : Bool}
    {a b c z : Fin 4} {i j : Fin (2*k)}
    (hab : Follow t color a b) (hbc : Follow t color b c) (hcz : Follow t color c z)
    (dac : a ≠ c) (daz : a ≠ z) (dbz : b ≠ z)
    (ha : C none (some (a,i)) = .rb color) (hz : C none (some (z,j)) = .rb color) :
    MonoCycle C (2*k+1) := by
  let s : Vertex (2*k) := (a,i)
  let w : Vertex (2*k) := (z,j)
  obtain ⟨p,hwp⟩ := choose_one hd (H color) (s := w) (a := c) (follow_symm t color _ _ hcz)
  let v : Vertex (2*k) := (c,p)
  have hvw : BitEdges C color v w = true := bit_symm S color _ _ hwp
  by_cases h2 : k = 2
  · obtain ⟨q,hsq,hvq⟩ := choose_joint hd (H color)
      (s := s) (z := v) (a := b) hab (follow_symm t color _ _ hbc)
    let u : Vertex (2*k) := (b,q)
    have dsu : s ≠ u := distinct_block hab.1
    have dsv : s ≠ v := distinct_block dac
    have dsw : s ≠ w := distinct_block daz
    have duv : u ≠ v := distinct_block hbc.1
    have dwu : w ≠ u := distinct_block (Ne.symm dbz)
    have dwv : w ≠ v := distinct_block (Ne.symm hcz.1)
    exact lift_apex hk S (s := s) (t := w) (l := [u,v]) (by simp [h2]) (by simp [duv])
      (by simp [dsu,dsv]) (by simp [dwu,dwv]) dsw
      ⟨hsq,bit_symm S color _ _ hvq,hvw⟩ ha hz
  · obtain ⟨q,hvq⟩ := choose_one hd (H color)
      (s := v) (a := b) (follow_symm t color _ _ hbc)
    let u : Vertex (2*k) := (b,q)
    obtain ⟨l,hlen,hn,hs,hu,hm,hp⟩ := opp color a b hab i q (k-1) (by omega) (by omega)
    have hv : v ∉ l := by
      intro hh
      rcases hm v hh with hh | hh
      · exact dac hh.symm
      · exact hbc.1 hh.symm
    have hw : w ∉ l := by
      intro hh
      rcases hm w hh with hh | hh
      · exact daz hh.symm
      · exact dbz hh.symm
    have dsu : s ≠ u := distinct_block hab.1
    have dsv : s ≠ v := distinct_block dac
    have dsw : s ≠ w := distinct_block daz
    have duv : u ≠ v := distinct_block hbc.1
    have dwu : w ≠ u := distinct_block (Ne.symm dbz)
    have dwv : w ≠ v := distinct_block (Ne.symm hcz.1)
    have hs' : s ∉ l := hs
    refine lift_apex hk S (s := s) (t := w) (l := l++[u,v]) (by simp [hlen]; omega)
      (nodup_append_pair hn hu hv duv) (by simp [hs',dsu,dsv]) (by simp [hw,dwu,dwv]) dsw ?_ ha hz
    simpa using chain_snoc (chain_snoc hp (bit_symm S color v u hvq)) hvw

private theorem green_apex_of_clique {k : Nat} (hk : 2 ≤ k)
    {C : VWithApex k → VWithApex k → Shade} (S : ColSym C) (H : GreenCliques C)
    {g : Fin 4} (ha : ∀ i : Fin (2*k), C none (some (g,i)) = .green) :
    MonoCycle C (2*k+1) := by
  obtain ⟨s,z,l,hlen,hn,hs,hz,hchain⟩ := span_of_clique hk H g
  have hs' : C none (some s) = .green := by
    have es : (g,s.2) = s := Prod.ext hs.symm rfl
    rw [← es]
    exact ha _
  have hz' : C (some z) none = .green := by
    have ez : (g,z.2) = z := Prod.ext hz.symm rfl
    rw [S, ← ez]
    exact ha _
  let q := s::l++[z]
  have hnq : (q.map some).Nodup := hn.map some (fun _ _ h he => h (Option.some.inj he))
  refine ⟨.green, none, q.map some, by simpa [q] using congrArg Nat.succ hlen, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨by simp, hnq⟩
  · change C none (some s) = .green ∧
      Chain (fun a b => C a b = .green) (some s) none ((l++[z]).map some)
    exact ⟨hs', by rw [List.map_append]; exact chain_snoc (chain_map some (fun _ _ h => h) hchain) hz'⟩

theorem cycle_from_bipanconnected_pairs {k d : Nat} (hk : 2 ≤ k) (hd : d < k)
    (t : Template) (C : VWithApex k → VWithApex k → Shade) (S : ColSym C)
    (H : ∀ color, Dense (BitEdges C color) (Follow t color) d)
    (opp : OppositePaths C t) (even : SameSidePaths C t) :
    MonoCycle C (2*k+1) := by
  classical
  by_cases hcycle : MonoCycle C (2*k+1)
  · exact hcycle
  exfalso
  have htri : ¬ Triangle t := fun h => hcycle (dense_triangle hk hd S H opp h)
  have hgreen : GreenCliques C := by
    intro g i j hij
    cases hh : C (some (g,i)) (some (g,j)) with
    | green => rfl
    | rb color =>
      exfalso
      apply hcycle
      obtain ⟨b,hb⟩ := triangle_free_both t htri color g
      obtain ⟨l,hl,hn,hs,hz,_,hp⟩ := even color g b hb i j hij
      exact close_inner_edge hk hl hn hs hz (fun h => hij (congrArg Prod.snd h)) hp ((S _ _).trans hh)
  apply hcycle
  by_cases ha : ∀ g : Fin 4, ∃ i : Fin (2*k), ∃ b, C none (some (g,i)) = .rb b
  · let i (g : Fin 4) := Classical.choose (ha g)
    let L (g : Fin 4) := Classical.choose (Classical.choose_spec (ha g))
    have edgeA (g : Fin 4) : C none (some (g,i g)) = .rb (L g) :=
        Classical.choose_spec (Classical.choose_spec (ha g))
    rcases all_template t L with hΔ | hmatch | hodd
    · exact (htri hΔ).elim
    · obtain ⟨a,b,hab,hl,hr⟩ := hmatch
      let color := t.edge a b
      obtain ⟨l,hLen,hn,hs,ht,_,hp⟩ := opp color a b
        ⟨Fin.ne_of_lt hab,rfl⟩ (i a) (i b) k hk (by omega)
      exact lift_apex hk S hLen hn hs ht (distinct_block (Fin.ne_of_lt hab)) hp
        (by rw [edgeA a]; exact congrArg Shade.rb hl.symm)
        (by rw [edgeA b]; exact congrArg Shade.rb hr.symm)
    · obtain ⟨a,b,c,z,haz,d₁,d₂,d₄,d₅,d₆,h₁,h₂,h₃,hend⟩ := hodd
      exact dense_indirect hk hd S H opp (t := t) (a := a) (b := b) (c := c) (z := z)
        (i := i a) (j := i z) ⟨d₁,h₁⟩ ⟨d₄,h₂⟩ ⟨d₆,h₃⟩ d₂ (Fin.ne_of_lt haz) d₅
        (edgeA a) (by rw [edgeA z]; exact congrArg Shade.rb hend.symm)
  · obtain ⟨g,hg⟩ := Classical.not_forall.mp ha
    apply green_apex_of_clique hk S hgreen (g := g)
    intro i
    cases h : C none (some (g,i)) with
    | green => rfl
    | rb b => exact (hg ⟨i,b,h⟩).elim

private theorem chain_label {A B : Type} {E : A → A → Prop} (f : A → B)
    (h : ∀ x y, E x y → f x = f y) {s z : A} {l : List A} :
    Chain E s z l → f s = f z := by
  induction l generalizing s with
  | nil => exact h _ _
  | cons x l ih =>
    intro hx
    exact (h _ _ hx.1).trans (ih hx.2)

def half {k : Nat} (u : Vertex (2*k)) : Bool := decide (u.2.val < k)

/-- At defect k the local path guarantee can fail. Not a Ramsey counterexample. -/
theorem half_defect_no_path {k : Nat} (hk : 0 < k) (a b : Fin 4) :
    let s : Vertex (2*k) := (a,⟨0,by omega⟩)
    let z : Vertex (2*k) := (b,⟨k,by omega⟩)
    ∀ l, ¬ Chain (fun u v : Vertex (2*k) => u.1 ≠ v.1 ∧ half u = half v) s z l := by
  dsimp only
  intro l h
  have e := chain_label half (fun _ _ he => he.2) h
  have hn : ¬ k < k := by omega
  simp [half,hk,hn] at e

#print axioms half_defect_no_path
#print axioms choose_one
#print axioms choose_joint
#print axioms nodup_append_pair
#print axioms dense_triangle
#print axioms dense_indirect
#print axioms green_apex_of_clique
#print axioms cycle_from_bipanconnected_pairs
end OddCycle556

namespace Cube556
set_option warningAsError true

def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

theorem length_cube (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_cube (n : Nat) (w : List Bool) : w ∈ cube n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [cube]
  | succ n ih =>
    cases w with
    | nil => simp [cube]
    | cons b tail =>
      cases b <;> simp [cube, ih]

def fill {r : Nat} (W : Fin r → Option Bool) (m : Fin r) (b : Bool) (i : Fin r) : Bool :=
  if i = m then b else (W i).getD false

private theorem fill_at {r : Nat} {W : Fin r → Option Bool} {m : Fin r} {b v : Bool}
    {i : Fin r} (hm : W m = none) (he : W i = some v) : fill W m b i = v := by
  by_cases hi : i = m
  · subst i
    simp [hm] at he
  · simp [fill,hi,he]

private theorem ofFn_point {r : Nat} {f g : Fin r → Bool}
    (he : List.ofFn f = List.ofFn g) (i : Fin r) : f i = g i := by
  have hh := congrArg (fun x : List Bool => x[i.val]?) he
  simpa [List.getElem?_ofFn,i.isLt] using hh

private def pairBlock {N : Nat} (u : Fin (2*N)) : Fin N :=
  ⟨u.val/2,by have h := u.isLt; omega⟩

private def pairFlag {N : Nat} (u : Fin (2*N)) : Bool :=
  decide (u.val%2 = 1)

private theorem same_pair {N : Nat} {u v : Fin (2*N)}
    (h₁ : pairBlock u = pairBlock v) (h₂ : pairFlag u = pairFlag v) : u = v := by
  apply Fin.ext
  have hq : u.val/2 = v.val/2 := congrArg Fin.val h₁
  have hb : (u.val%2 = 1) ↔ (v.val%2 = 1) := by simpa only [pairFlag, decide_eq_decide] using h₂
  omega

/-- Disjoint cubes with a free bit and a forced-zero mark cannot tile the cube. -/
theorem marked_capacity {r N : Nat} (W : Fin N → Fin r → Option Bool)
    (m : Fin N → Fin r) (hm : ∀ i, W i (m i) = none)
    (hsep : ∀ i j, i ≠ j → ∃ q b, W i q = some b ∧ W j q = some (!b))
    (hmark : ∀ i, ∃ q, W i q = some false) : 2*N < 2^r := by
  let F (u : Fin (2*N)) : List Bool := List.ofFn (fill (W (pairBlock u)) (m (pairBlock u)) (pairFlag u))
  have hinj (u v : Fin (2*N)) (h : F u = F v) : u = v := by
    by_cases e : pairBlock u = pairBlock v
    · apply same_pair e
      have hh := ofFn_point h (m (pairBlock u))
      simpa [fill,← e] using hh
    · obtain ⟨q,b,hq,hq'⟩ := hsep _ _ e
      have hh := ofFn_point h q
      have he := fill_at (b := pairFlag u) (hm _) hq
      have he' := fill_at (b := pairFlag v) (hm _) hq'
      rw [he,he'] at hh
      cases b <;> contradiction
  let entries := (List.finRange (2*N)).map F
  let ones := List.ofFn (fun _ : Fin r => true)
  have hn : entries.Nodup := (List.nodup_finRange _).map _ (fun x y h hf => h (hinj x y hf))
  have absent : ones ∉ entries := by
    intro he
    obtain ⟨u,_,he⟩ := List.mem_map.mp he
    obtain ⟨q,hq⟩ := hmark (pairBlock u)
    have e := ofFn_point he q
    have hq' := fill_at (b := pairFlag u) (hm _) hq
    rw [hq'] at e
    contradiction
  have sub : ones :: entries ⊆ cube r := by
    intro w hw
    apply (mem_cube r w).2
    rcases List.mem_cons.mp hw with he | he
    · subst w
      simp [ones]
    · obtain ⟨u,_,eq⟩ := List.mem_map.mp he
      rw [←eq]
      exact List.length_ofFn
  have le := (List.nodup_cons.mpr ⟨absent,hn⟩).length_le_of_subset sub
  simp [entries,length_cube] at le
  omega

#print axioms marked_capacity
end Cube556

namespace OddCycle556
namespace Majority
set_option maxRecDepth 100000
set_option maxHeartbeats 120000000
set_option warningAsError true

abbrev Hue := Fin 3
structure Template3 where
  ab : Hue
  ac : Hue
  ad : Hue
  bc : Hue
  bd : Hue
  cd : Hue

def Template3.edge (t : Template3) (i j : Fin 4) : Hue :=
  match min i.val j.val, max i.val j.val with
  | 0, 1 => t.ab
  | 0, 2 => t.ac
  | 0, 3 => t.ad
  | 1, 2 => t.bc
  | 1, 3 => t.bd
  | 2, 3 => t.cd
  | _, _ => 0

def channel (t : Template3) (color : Hue) (i j : Fin 4) : Prop :=
  i ≠ j ∧ t.edge i j = color

def sees (t : Template3) (i : Fin 4) (color : Hue) : Prop :=
  ∃ j, channel t color i j

def Tri (t : Template3) : Prop :=
  ∃ a b c : Fin 4, a < b ∧ b < c ∧
    t.edge a b = t.edge a c ∧ t.edge a b = t.edge b c

def Hot (t : Template3) : Prop := ∃ i, ∀ color, sees t i color

def Missing (t : Template3) (i : Fin 4) (c : Hue) : Prop :=
  ¬sees t i c ∧ ∀ b, b ≠ c → sees t i b

def Direct3 (t : Template3) (L : Fin 4 → Hue) : Prop :=
  ∃ a b : Fin 4, a < b ∧ t.edge a b = L a ∧ t.edge a b = L b

def Indirect3 (t : Template3) (L : Fin 4 → Hue) : Prop :=
  ∃ a b c d : Fin 4, a < d ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    t.edge a b = L a ∧ t.edge b c = L a ∧ t.edge c d = L a ∧ L a = L d

def tab3 (u v w x : Hue) (i : Fin 4) : Hue :=
  match i.val with
  | 0 => u
  | 1 => v
  | 2 => w
  | _ => x

instance (t : Template3) (c : Hue) (a b : Fin 4) : Decidable (channel t c a b) := by
  unfold channel; infer_instance
instance (t : Template3) (i : Fin 4) (c : Hue) : Decidable (sees t i c) := by
  unfold sees; infer_instance
instance (t : Template3) (i : Fin 4) (c : Hue) : Decidable (Missing t i c) := by
  unfold Missing; infer_instance
instance (t : Template3) : Decidable (Tri t) := by unfold Tri; infer_instance
instance (t : Template3) : Decidable (Hot t) := by unfold Hot; infer_instance
instance (t : Template3) (L : Fin 4 → Hue) : Decidable (Direct3 t L) := by unfold Direct3; infer_instance
instance (t : Template3) (L : Fin 4 → Hue) : Decidable (Indirect3 t L) := by unfold Indirect3; infer_instance

private theorem template_missing (t : Template3) :
    ¬ Tri t → ¬ Hot t → ∀ i, ∃ c, Missing t i c := by
  cases t with
  | mk a b c d e f =>
    exact (show ∀ a b c d e f : Hue,
      let t : Template3 := ⟨a,b,c,d,e,f⟩
      ¬ Tri t → ¬ Hot t → ∀ i, ∃ c, Missing t i c
      from by decide) a b c d e f

private theorem channel_symm (t : Template3) (c : Hue) : Sym (channel t c) := by
  intro a b h
  refine ⟨Ne.symm h.1, ?_⟩
  have e : t.edge b a = t.edge a b := by
    unfold Template3.edge
    rw [Nat.min_comm, Nat.max_comm]
  exact e.trans h.2

#print axioms template_missing
#print axioms channel_symm
end Majority
end OddCycle556

namespace OddCycle556
namespace Majority
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
set_option warningAsError true

def TrueTri (t : Template) : Prop :=
  ∃ a b c : Fin 4, a < b ∧ b < c ∧ t.edge a b = true ∧
    t.edge a c = true ∧ t.edge b c = true

def TrueEdge (t : Template) (M : Fin 4 → Bool) : Prop :=
  ∃ a b : Fin 4, a < b ∧ t.edge a b = true ∧ M a = true ∧ M b = true

def TrueThree (t : Template) (M : Fin 4 → Bool) : Prop :=
  ∃ a b c d : Fin 4, a < d ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    t.edge a b = true ∧ t.edge b c = true ∧ t.edge c d = true ∧ M a = true ∧ M d = true

def SideOK (t : Template) (M F : Fin 4 → Bool) : Prop :=
  (∀ a b, a ≠ b → t.edge a b = true → F a ≠ F b) ∧
  (∀ a, M a = true → F a = false)

instance (t : Template) : Decidable (TrueTri t) := by unfold TrueTri; infer_instance
instance (t : Template) (M : Fin 4 → Bool) : Decidable (TrueEdge t M) := by unfold TrueEdge; infer_instance
instance (t : Template) (M : Fin 4 → Bool) : Decidable (TrueThree t M) := by unfold TrueThree; infer_instance
instance (t : Template) (M F : Fin 4 → Bool) : Decidable (SideOK t M F) := by
  unfold SideOK; infer_instance


private def labelBits (n : Nat) : Fin 4 → Bool :=
  lab (n.testBit 3) (n.testBit 2) (n.testBit 1) (n.testBit 0)

private theorem side_witness (a b c d e f u v w x : Bool) :
    let t : Template := ⟨a,b,c,d,e,f⟩
    let M := lab u v w x
    ¬ TrueTri t → ¬ TrueEdge t M → ¬ TrueThree t M → ∃ F, SideOK t M F := by
  dsimp only
  intro nt ne ns
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
    · exact ⟨labelBits 0,by decide⟩
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨1,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 1,by decide⟩
    · exact ⟨labelBits 14,by decide⟩
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 1,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ns ⟨0,3,2,1,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ns ⟨0,3,1,2,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨1,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ns ⟨0,2,3,1,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 13,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 2,by decide⟩
    · exact ⟨labelBits 2,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ns ⟨0,2,1,3,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨1,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ns ⟨1,3,0,2,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ns ⟨1,2,0,3,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 3,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 12,by decide⟩
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 3,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact (ns ⟨0,1,3,2,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ns ⟨0,1,2,3,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 11,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact ⟨labelBits 4,by decide⟩
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨1,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact (ns ⟨1,0,3,2,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ns ⟨2,1,0,3,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 5,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 10,by decide⟩
    · exact ⟨labelBits 10,by decide⟩
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨1,2,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 5,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ns ⟨1,0,2,3,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ns ⟨2,0,1,3,by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨2,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 9,by decide⟩
    · exact (ne ⟨1,3,by decide,rfl,rfl,rfl⟩).elim
    · exact ⟨labelBits 6,by decide⟩
    · exact ⟨labelBits 6,by decide⟩
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩).elim
  · cases u <;> cases v <;> cases w <;> cases x
    · exact ⟨labelBits 7,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 8,by decide⟩
    · exact ⟨labelBits 7,by decide⟩
    · exact (ne ⟨0,3,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,2,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
    · exact (ne ⟨0,1,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,2,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,3,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩).elim
  · exact (nt ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩).elim

theorem one_color_sides (t : Template) (M : Fin 4 → Bool) :
    ¬ TrueTri t → ¬ TrueEdge t M → ¬ TrueThree t M → ∃ F, SideOK t M F := by
  rw [eq_lab M]
  cases t with
  | mk a b c d e f =>
    exact side_witness a b c d e f (M 0) (M 1) (M 2) (M 3)

#print axioms one_color_sides
end Majority
end OddCycle556

namespace OddCycle556
namespace Majority
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option warningAsError true

def project (t : Template3) (c : Hue) : Template :=
  ⟨decide (t.ab = c),decide (t.ac = c),decide (t.ad = c),
    decide (t.bc = c),decide (t.bd = c),decide (t.cd = c)⟩

private theorem project_eq (t : Template3) (c : Hue) {a b : Fin 4} (h : a ≠ b) :
    (project t c).edge a b = true ↔ t.edge a b = c := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide +revert
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by decide +revert
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    subst a <;> subst b
  all_goals first | contradiction | exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Exact finite trichotomy proved through the general cube-capacity lemma. -/
theorem template_paths (t : Template3) (L : Fin 4 → Hue)
    (Nt : ¬Tri t) (Nh : ¬Hot t) (mark : ∀ i, sees t i (L i)) :
    Direct3 t L ∨ Indirect3 t L := by
  classical
  by_cases ht : Direct3 t L ∨ Indirect3 t L
  · exact ht
  exfalso
  let tagged (c : Hue) (i : Fin 4) : Bool := decide (L i = c)
  have Z (c : Hue) : ∃ F, SideOK (project t c) (tagged c) F := by
    apply one_color_sides
    · rintro ⟨a,b,g,hab,hbg,p,q,r⟩
      have hp := (project_eq t c (Fin.ne_of_lt hab)).1 p
      have hq := (project_eq t c (Fin.ne_of_lt (Fin.lt_trans hab hbg))).1 q
      have hr := (project_eq t c (Fin.ne_of_lt hbg)).1 r
      exact Nt ⟨a,b,g,hab,hbg,hp.trans hq.symm,hp.trans hr.symm⟩
    · rintro ⟨a,b,hab,he,ha,hb⟩
      have h := (project_eq t c (Fin.ne_of_lt hab)).1 he
      have ha' : L a = c := of_decide_eq_true ha
      have hb' : L b = c := of_decide_eq_true hb
      exact ht (Or.inl ⟨a,b,hab,h.trans ha'.symm,h.trans hb'.symm⟩)
    · rintro ⟨a,b,g,z,haz,d₁,d₂,d₄,d₅,d₆,p,q,r,ha,hz⟩
      have hp := (project_eq t c d₁).1 p
      have hq := (project_eq t c d₄).1 q
      have hr := (project_eq t c d₆).1 r
      have ha' : L a = c := of_decide_eq_true ha
      have hz' : L z = c := of_decide_eq_true hz
      exact ht (Or.inr ⟨a,b,g,z,haz,d₁,d₂,d₄,d₅,d₆,
        hp.trans ha'.symm,hq.trans ha'.symm,hr.trans ha'.symm,ha'.trans hz'.symm⟩)
  let B (c : Hue) : Fin 4 → Bool := Classical.choose (Z c)
  have Bspec (c : Hue) : SideOK (project t c) (tagged c) (B c) := Classical.choose_spec (Z c)
  let m (i : Fin 4) : Hue := Classical.choose (template_missing t Nt Nh i)
  have hm (i : Fin 4) : Missing t i (m i) := Classical.choose_spec (template_missing t Nt Nh i)
  let W (i : Fin 4) (c : Hue) : Option Bool := if sees t i c then some (B c i) else none
  have hfree (i : Fin 4) : W i (m i) = none := by simp [W,(hm i).1]
  have hsep (i j : Fin 4) (hne : i ≠ j) : ∃ c b, W i c = some b ∧ W j c = some (!b) := by
    let c := t.edge i j
    have Cij : channel t c i j := ⟨hne,rfl⟩
    have hi : sees t i c := ⟨j,Cij⟩
    have hj : sees t j c := ⟨i,channel_symm t c _ _ Cij⟩
    have opp := (Bspec c).1 i j hne ((project_eq t c hne).2 rfl)
    have eq : B c j = !(B c i) := by cases hbi : B c i <;> cases hbj : B c j <;> simp_all
    exact ⟨c,B c i,by simp [W,hi],by simp [W,hj,eq]⟩
  have hmark (i : Fin 4) : ∃ q, W i q = some false := by
    refine ⟨L i,?_⟩
    have hz := (Bspec (L i)).2 i (by simp [tagged])
    simp [W,mark i,hz]
  exact (by decide : ¬ 2 * 4 < 2^3) (Cube556.marked_capacity W m hfree hsep hmark)

#print axioms project_eq
#print axioms template_paths
end Majority
end OddCycle556

namespace OddCycle556
namespace Majority
set_option maxRecDepth 100000
set_option maxHeartbeats 120000000
set_option warningAsError true

abbrev Coloring (k : Nat) := VWithApex k → VWithApex k → Hue
def CSym {k : Nat} (C : Coloring k) := ∀ x y, C x y = C y x
def CompleteCycle {k : Nat} (C : Coloring k) (len : Nat) :=
  ∃ color s tail, (s::tail).length = len ∧ (s::tail).Nodup ∧
    Chain (fun a b => C a b = color) s s tail

def typedEdges {k : Nat} (C : Coloring k)
    (color : Hue) (u v : Vertex (2*k)) : Bool := decide (C (some u) (some v) = color)

private theorem typed_symm {k : Nat} {C : Coloring k}
    (S : CSym C) (color : Hue) : Sym (fun a b => typedEdges C color a b = true) := by
  intro a b h
  simpa [typedEdges, S b a] using h


def Opposite {k : Nat} (C : Coloring k) (t : Template3) :=
  ∀ (color : Hue) (a b : Fin 4), channel t color a b →
    ∀ (s z : Fin (2*k)) (j : Nat), 2 ≤ j → j ≤ k →
      PurePath (typedEdges C color) (a,s) (b,z) a b (2*j-2)

def SameSide {k : Nat} (C : Coloring k) (t : Template3) :=
  ∀ (color : Hue) (a b : Fin 4), channel t color a b →
    ∀ (s z : Fin (2*k)), s ≠ z →
      PurePath (typedEdges C color) (a,s) (a,z) a b (2*k-1)
private theorem typed_chain {k : Nat} {C : Coloring k}
    {color : Hue} {s t : Vertex (2*k)} {l : List (Vertex (2*k))}
    (hp : Chain (fun a b => typedEdges C color a b = true) s t l) :
    Chain (fun a b => C a b = color) (some s) (some t) (l.map some) :=
  chain_map some (fun a b h => by simpa [typedEdges] using h) hp

private theorem typed_cycle {k : Nat} {C : Coloring k}
    {color : Hue} {s : Vertex (2*k)} {l : List (Vertex (2*k))}
    (hl : l.length = 2*k) (hn : l.Nodup) (hs : s ∉ l)
    (hp : Chain (fun a b => typedEdges C color a b = true) s s l) :
    CompleteCycle C (2*k+1) := by
  refine ⟨color, some s, l.map some, by simp [hl], ?_, typed_chain hp⟩
  change ((s::l).map some).Nodup
  exact (List.nodup_cons.mpr ⟨hs,hn⟩).map some (fun _ _ h he => h (Option.some.inj he))

private theorem typed_apex {k : Nat} (hk : 2 ≤ k) {C : Coloring k}
    (S : CSym C) {color : Hue} {s t : Vertex (2*k)} {l : List (Vertex (2*k))}
    (hl : l.length = 2*k-2) (hn : l.Nodup) (hs : s ∉ l) (ht : t ∉ l) (hst : s ≠ t)
    (hp : Chain (fun a b => typedEdges C color a b = true) s t l)
    (hfrom : C none (some s) = color) (hend : C none (some t) = color) :
    CompleteCycle C (2*k+1) := by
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
  refine ⟨color, none, q.map some, ?_, ?_, ?_⟩
  · simp [q,hl]
    omega
  · apply List.nodup_cons.mpr
    refine ⟨?_, hnq.map some (fun _ _ h he => h (Option.some.inj he))⟩
    simp
  · change C none (some s) = color ∧
      Chain (fun a b => C a b = color) (some s) none ((l ++ [t]).map some)
    exact ⟨hfrom, by rw [List.map_append]; exact chain_snoc (typed_chain hp) ((S _ _).trans hend)⟩

private theorem typed_inner {k : Nat} (hk : 2 ≤ k)
    {C : Coloring k}
    {color : Hue} {s z : Vertex (2*k)} {l : List (Vertex (2*k))}
    (hl : l.length = 2*k-1) (hn : l.Nodup) (hs : s ∉ l) (hz : z ∉ l)
    (hsz : s ≠ z) (hp : Chain (fun a b => typedEdges C color a b = true) s z l)
    (he : C (some z) (some s) = color) :
    CompleteCycle C (2*k+1) := by
  have hfull : (s :: (l ++ [z])).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · simp [hs,hsz]
    · apply List.nodup_append.mpr
      refine ⟨hn, by simp, ?_⟩
      intro a ha b hb h
      simp at hb
      rw [hb] at h
      exact hz (h ▸ ha)
  refine ⟨color, some s, (l ++ [z]).map some, ?_, ?_, ?_⟩
  · simp [hl]; omega
  · change ((s :: (l ++ [z])).map some).Nodup
    exact hfull.map some (fun _ _ h he => h (Option.some.inj he))
  · rw [List.map_append]
    exact chain_snoc (typed_chain hp) he

private theorem triangle3 {k d : Nat} (hk : 2 ≤ k) (hd : d < k)
    {C : Coloring k} {t : Template3} (S : CSym C)
    (H : ∀ color, Dense (typedEdges C color) (channel t color) d)
    (opp : Opposite C t) (ht : Tri t) : CompleteCycle C (2*k+1) := by
  obtain ⟨a,b,c,hab,hbc,ha,hb⟩ := ht
  let color := t.edge a b
  have dab := Fin.ne_of_lt hab
  have dac := Fin.ne_of_lt (Fin.lt_trans hab hbc)
  have dbc := Fin.ne_of_lt hbc
  let i : Fin (2*k) := ⟨0,by omega⟩
  let s : Vertex (2*k) := (a,i)
  let z : Vertex (2*k) := (b,i)
  obtain ⟨l,hlen,hn,hs,hz,hm,hp⟩ := opp color a b ⟨dab,rfl⟩ i i k hk (by omega)
  obtain ⟨j,hsc,hzc⟩ := choose_joint hd (H color)
    (s := s) (z := z) (a := c) ⟨dac,ha.symm⟩ ⟨dbc,hb.symm⟩
  let v : Vertex (2*k) := (c,j)
  have hv : v ∉ l := by
    intro h
    rcases hm v h with h | h
    · exact dac h.symm
    · exact dbc h.symm
  have dsz : s ≠ z := distinct_block dab
  have dsv : s ≠ v := distinct_block dac
  have dzv : z ≠ v := distinct_block dbc
  have hs' : s ∉ l := hs
  refine typed_cycle (l := l++[z,v]) (s := s) (C := C) (color := color)
    (by simp [hlen]; omega) (nodup_append_pair hn hz hv dzv) (by simp [hs',dsz,dsv]) ?_
  simpa using chain_snoc
    (chain_snoc hp hzc) (typed_symm S color s v hsc)

private theorem indirect3 {k d : Nat} (hk : 2 ≤ k) (hd : d < k)
    {C : Coloring k} {t : Template3} (S : CSym C)
    (H : ∀ color, Dense (typedEdges C color) (channel t color) d)
    (opp : Opposite C t) {color : Hue}
    {a b c z : Fin 4} {i j : Fin (2*k)}
    (hab : channel t color a b) (hbc : channel t color b c) (hcz : channel t color c z)
    (dac : a ≠ c) (daz : a ≠ z) (dbz : b ≠ z)
    (ha : C none (some (a,i)) = color) (hz : C none (some (z,j)) = color) :
    CompleteCycle C (2*k+1) := by
  let s : Vertex (2*k) := (a,i)
  let w : Vertex (2*k) := (z,j)
  obtain ⟨p,hwp⟩ := choose_one hd (H color) (s := w) (a := c) (channel_symm t color _ _ hcz)
  let v : Vertex (2*k) := (c,p)
  have hvw : typedEdges C color v w = true := typed_symm S color _ _ hwp
  by_cases h2 : k = 2
  · obtain ⟨q,hsq,hvq⟩ := choose_joint hd (H color)
      (s := s) (z := v) (a := b) hab (channel_symm t color _ _ hbc)
    let u : Vertex (2*k) := (b,q)
    have dsu : s ≠ u := distinct_block hab.1
    have dsv : s ≠ v := distinct_block dac
    have dsw : s ≠ w := distinct_block daz
    have duv : u ≠ v := distinct_block hbc.1
    have dwu : w ≠ u := distinct_block (Ne.symm dbz)
    have dwv : w ≠ v := distinct_block (Ne.symm hcz.1)
    exact typed_apex hk S (s := s) (t := w) (l := [u,v]) (by simp [h2]) (by simp [duv])
      (by simp [dsu,dsv]) (by simp [dwu,dwv]) dsw
      ⟨hsq,typed_symm S color _ _ hvq,hvw⟩ ha hz
  · obtain ⟨q,hvq⟩ := choose_one hd (H color)
      (s := v) (a := b) (channel_symm t color _ _ hbc)
    let u : Vertex (2*k) := (b,q)
    obtain ⟨l,hlen,hn,hs,hu,hm,hp⟩ := opp color a b hab i q (k-1) (by omega) (by omega)
    have hv : v ∉ l := by
      intro hh
      rcases hm v hh with hh | hh
      · exact dac hh.symm
      · exact hbc.1 hh.symm
    have hw : w ∉ l := by
      intro hh
      rcases hm w hh with hh | hh
      · exact daz hh.symm
      · exact dbz hh.symm
    have dsu : s ≠ u := distinct_block hab.1
    have dsv : s ≠ v := distinct_block dac
    have dsw : s ≠ w := distinct_block daz
    have duv : u ≠ v := distinct_block hbc.1
    have dwu : w ≠ u := distinct_block (Ne.symm dbz)
    have dwv : w ≠ v := distinct_block (Ne.symm hcz.1)
    have hs' : s ∉ l := hs
    refine typed_apex hk S (s := s) (t := w) (l := l++[u,v]) (by simp [hlen]; omega)
      (nodup_append_pair hn hu hv duv) (by simp [hs',dsu,dsv]) (by simp [hw,dwu,dwv]) dsw ?_ ha hz
    simpa using chain_snoc (chain_snoc hp (typed_symm S color v u hvq)) hvw


private theorem apex_clique {k : Nat} (hk : 2 ≤ k) {C : Coloring k} (S : CSym C)
    {color : Hue} {g : Fin 4} (H : ∀ i j : Fin (2*k), i ≠ j →
      C (some (g,i)) (some (g,j)) = color)
    (Ha : ∀ i : Fin (2*k), C none (some (g,i)) = color) :
    CompleteCycle C (2*k+1) := by
  let q : List (VWithApex k) := (List.finRange (2*k)).map (fun i => some (g,i))
  have hq : q.length = 2*k := by simp [q]
  have hnq : q.Nodup := (List.nodup_finRange (2*k)).map _
    (fun i j h he => h (congrArg Prod.snd (Option.some.inj he)))
  have coord {u : VWithApex k} (hu : u ∈ q) : ∃ i, u = some (g,i) := by
    obtain ⟨i,_,he⟩ := List.mem_map.mp hu
    exact ⟨i,he.symm⟩
  have hno : none ∉ q := by
    intro he
    obtain ⟨_,hh⟩ := coord he
    cases hh
  have hnend : (q++[none]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnq,by simp,?_⟩
    intro a ha b hb e
    simp at hb
    exact hno ((e.trans hb) ▸ ha)
  rcases eq : q with _ | ⟨x,xs⟩
  · simp [eq] at hq
    omega
  rw [eq] at hq hnq hno hnend
  have coord' {u : VWithApex k} (hu : u ∈ x::xs) : ∃ i, u = some (g,i) := coord (eq.symm ▸ hu)
  refine ⟨color, none,x::xs, congrArg Nat.succ hq, List.nodup_cons.mpr ⟨hno,hnq⟩, ?_⟩
  obtain ⟨i,hi⟩ := coord' (u := x) (by simp)
  refine ⟨?_, chain_clique hnend ?_⟩
  · change C none x = color
    rw [hi]
    exact Ha i
  · intro a ha b hb hne
    rcases List.mem_append.mp ha with ha | ha <;>
      rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨u,hu⟩ := coord' ha
      obtain ⟨v,hv⟩ := coord' hb
      subst a
      subst b
      exact H u v (fun h => hne (by simp [h]))
    · obtain ⟨u,hu⟩ := coord' ha
      simp at hb
      rw [hu,hb,S]
      exact Ha u
    · obtain ⟨v,hv⟩ := coord' hb
      simp at ha
      rw [ha,hv]
      exact Ha v
    · simp at ha hb
      exact (hne (ha.trans hb.symm)).elim

theorem glue3 {k d : Nat} (hk : 2 ≤ k) (hd : d < k)
    (t : Template3) (C : Coloring k) (S : CSym C)
    (H : ∀ color, Dense (typedEdges C color) (channel t color) d)
    (opp : Opposite C t) (even : SameSide C t) : CompleteCycle C (2*k+1) := by
  classical
  by_cases hex : CompleteCycle C (2*k+1)
  · exact hex
  exfalso
  have ht : ¬Tri t := fun h => hex (triangle3 hk hd S H opp h)
  have forbid (g : Fin 4) (c : Hue) (hc : sees t g c) (i j : Fin (2*k)) (hne : i ≠ j) :
      C (some (g,i)) (some (g,j)) ≠ c := by
    intro he
    obtain ⟨b,hb⟩ := hc
    obtain ⟨l,hl,hn,hs,hz,_,hp⟩ := even c g b hb i j hne
    exact hex (typed_inner hk hl hn hs hz (fun h => hne (congrArg Prod.snd h)) hp ((S _ _).trans he))
  have hh : ¬Hot t := by
    rintro ⟨g,h⟩
    let i : Fin (2*k) := ⟨0,by omega⟩
    let j : Fin (2*k) := ⟨1,by omega⟩
    have hne : i ≠ j := by
      intro he
      have e := congrArg Fin.val he
      change 0 = 1 at e
      omega
    let hue := C (some (g,i)) (some (g,j))
    exact forbid g hue (h hue) i j hne rfl
  let M (g : Fin 4) := Classical.choose (template_missing t ht hh g)
  have Mprop (g : Fin 4) : Missing t g (M g) := Classical.choose_spec (template_missing t ht hh g)
  have Cliq (g : Fin 4) (i j : Fin (2*k)) (hne : i ≠ j) :
      C (some (g,i)) (some (g,j)) = M g := by
    apply Classical.byContradiction
    intro hn
    let hue := C (some (g,i)) (some (g,j))
    exact forbid g hue ((Mprop g).2 hue hn) i j hne rfl
  apply hex
  by_cases ha : ∀ g : Fin 4, ∃ i : Fin (2*k), C none (some (g,i)) ≠ M g
  · let i (g : Fin 4) := Classical.choose (ha g)
    let L (g : Fin 4) := C none (some (g,i g))
    have hL (g : Fin 4) : sees t g (L g) := (Mprop g).2 _ (Classical.choose_spec (ha g))
    rcases template_paths t L ht hh hL with hmatch | hodd
    · obtain ⟨a,b,hab,hl,hr⟩ := hmatch
      let color := t.edge a b
      obtain ⟨l,hLen,hn,hs,hz,_,hp⟩ := opp color a b
        ⟨Fin.ne_of_lt hab,rfl⟩ (i a) (i b) k hk (by omega)
      exact typed_apex hk S hLen hn hs hz (distinct_block (Fin.ne_of_lt hab)) hp hl.symm hr.symm
    · obtain ⟨a,b,c,z,haz,d₁,d₂,d₄,d₅,d₆,h₁,h₂,h₃,hend⟩ := hodd
      exact indirect3 hk hd S H opp (t := t) (a := a) (b := b) (c := c) (z := z)
        (i := i a) (j := i z) ⟨d₁,h₁⟩ ⟨d₄,h₂⟩ ⟨d₆,h₃⟩ d₂ (Fin.ne_of_lt haz) d₅
        rfl hend.symm
  · obtain ⟨g,hg⟩ := Classical.not_forall.mp ha
    exact apex_clique hk S (Cliq g)
      (fun i => Classical.byContradiction (fun h => hg ⟨i,h⟩))

private theorem bounce_support (a b : Fin 4) (n : Nat) :
    ∀ g ∈ bounce a b n, g = a ∨ g = b := by
  induction n with
  | zero => simp [bounce]
  | succ n ih =>
    intro g hg
    simp only [bounce,List.mem_cons] at hg
    rcases hg with hg | hg | hg
    · exact Or.inr hg
    · exact Or.inl hg
    · exact ih _ hg

private def widen {j k len : Nat} {E : Fin 4 → Fin 4 → Prop} {a b : Fin 4}
    (hj : j ≤ k) (r : Route j E a b len) : Route k E a b len where
  word := r.word
  hne := r.hne
  len_eq := r.len_eq
  cap := fun g => Nat.le_trans (r.cap g) (by omega)
  close_cap := fun g h => Nat.le_trans (r.close_cap g h) hj
  good := r.good

private theorem pure_lift {k d len : Nat} {R : RV k} {E : Fin 4 → Fin 4 → Prop}
    (hk : 0 < k) (hd : 2*d ≤ k) (hR : Sym (fun a b => R a b = true))
    (hE : Sym E) (H : Dense R E d) {s z : Vertex (2*k)} {a b : Fin 4}
    (r : Route k E s.1 z.1 len)
    (hmem : ∀ j ∈ r.word, j = a ∨ j = b) :
    PurePath R s z a b len := by
  rcases r with ⟨word,hne,hlen,hcap,hclose,hgood⟩
  cases word with
  | nil => contradiction
  | cons g tail =>
    obtain ⟨l,hm,hn,hfr,hp⟩ := lift_aux hk hd R E hR hE H tail g s z [s,z]
      (by intro j; simpa [List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcap j)
      (by intro j hj; simpa [List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hclose j hj)
      hgood
    have hl := congrArg List.length hm
    simp only [List.length_map] at hl
    refine ⟨l,hl.trans hlen,hn,fun h => hfr s h (by simp),fun h => hfr z h (by simp),?_,hp⟩
    intro v hv
    apply hmem v.1
    change v.1 ∈ g::tail
    rw [← hm]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩

theorem unconditional3 {k d : Nat} (hk : 2 ≤ k) (hd : 2*d ≤ k)
    (t : Template3) (C : Coloring k) (S : CSym C)
    (H : ∀ color, Dense (typedEdges C color) (channel t color) d) :
    CompleteCycle C (2*k+1) := by
  apply glue3 hk (by omega) t C S H
  · intro color a b hab i z j hj hkj
    let r := direct_route hj (channel_symm t color) hab hab.1
    exact pure_lift (by omega) hd (typed_symm S color) (channel_symm t color) (H color)
      (s := (a,i)) (z := (b,z)) (widen hkj r) (bounce_support a b (j-1))
  · intro color a b hab i z hne
    let r := inner_route hk (channel_symm t color) hab hab.1
    apply pure_lift (by omega) hd (typed_symm S color) (channel_symm t color) (H color)
      (s := (a,i)) (z := (a,z)) r
    intro w hw
    change w ∈ bounce a b (k-1) ++ [b] at hw
    rcases List.mem_append.mp hw with hm | hm
    · exact bounce_support a b (k-1) w hm
    · exact Or.inr (by simpa using hm)

#print axioms typed_cycle
#print axioms typed_apex
#print axioms typed_inner
#print axioms triangle3
#print axioms indirect3
#print axioms apex_clique
#print axioms glue3
#print axioms pure_lift
#print axioms unconditional3
end Majority
end OddCycle556
