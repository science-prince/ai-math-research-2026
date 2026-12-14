import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Lowest-common-ancestor closure, stated intrinsically.
   Lower means closer to the root, so the ancestors of a vertex are a chain. -/
namespace Branching
open scoped Classical
variable {V : Type}

structure Tree (V : Type) where
  meet : V → V → V
  idem : ∀ x, meet x x = x
  comm : ∀ x y, meet x y = meet y x
  assoc : ∀ x y z, meet (meet x y) z = meet x (meet y z)
  chain : ∀ x y z, meet x z = x → meet y z = y → meet x y = x ∨ meet x y = y

namespace Tree
variable (T : Tree V)
abbrev anc (x y : V) := T.meet x y = x

theorem leLeft (x y : V) : T.anc (T.meet x y) x := by
  unfold anc
  rw [T.comm _ x,← T.assoc,T.idem]

theorem leRight (x y : V) : T.anc (T.meet x y) y := by
  unfold anc
  rw [T.assoc,T.idem]

theorem trans {a b c : V} (h : T.anc a b) (k : T.anc b c) : T.anc a c := by
  have e := T.assoc a b c
  rw [h,k,h] at e
  exact e

theorem antisymm {a b : V} (h : T.anc a b) (k : T.anc b a) : a = b :=
  h.symm.trans ((T.comm a b).trans k)

theorem common {a b c : V} (h : T.anc a b) (k : T.anc a c) :
    T.anc a (T.meet b c) := by
  unfold anc; rw [← T.assoc,h,k]

theorem both (x y z : V) :
    T.meet (T.meet x y) (T.meet x z) = T.meet x (T.meet y z) := by
  rw [← T.assoc,T.leLeft,T.assoc]

theorem fork (x y z : V) :
    T.meet x (T.meet y z) = T.meet x y ∨ T.meet x (T.meet y z) = T.meet x z := by
  rw [← T.both]
  exact T.chain _ _ x (T.leLeft _ _) (T.leLeft _ _)

-- Pushing down one branch does not change its meet with a different branch.
theorem slide {a b u : V} (h : T.anc a u) (n : T.meet a b ≠ a) :
    T.meet u b = T.meet a b := by
  have e : T.meet u (T.meet a b) = T.meet a b := by
    rw [← T.assoc,T.comm u a,h]
  have r := T.fork u a b
  rw [e,T.comm u a,h] at r
  exact (r.resolve_left n).symm

def spans (S : List V) (z : V) :=
  ∃ x ∈ S, ∃ y ∈ S, T.meet x y = z

def closed (S : List V) := ∀ x ∈ S, ∀ y ∈ S, T.meet x y ∈ S

theorem seed {S : List V} {x : V} (h : x ∈ S) : T.spans S x :=
  ⟨x,h,x,h,T.idem x⟩

theorem spanMono {S U : List V} (h : S ⊆ U) {z : V} (hz : T.spans S z) :
    T.spans U z := by
  obtain ⟨x,hx,y,hy,e⟩ := hz
  exact ⟨x,h hx,y,h hy,e⟩

-- Pairwise meets already give the entire iterated closure.
theorem spanClosed {S : List V} {x y : V} (hx : T.spans S x) (hy : T.spans S y) :
    T.spans S (T.meet x y) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨c,hc,d,hd,rfl⟩ := hy
  have e (u : V) (h : u ∈ S) : T.spans S (T.meet (T.meet a b) u) := by
    rw [T.comm _ u]
    rcases T.fork u a b with r|r
    · exact ⟨u,h,a,ha,r.symm⟩
    · exact ⟨u,h,b,hb,r.symm⟩
  rcases T.fork (T.meet a b) c d with r|r
  · rw [r]; exact e c hc
  · rw [r]; exact e d hd

theorem minimal {S : List V} {A : V → Prop} (h : ∀ x ∈ S, A x)
    (c : ∀ x y, A x → A y → A (T.meet x y)) {z : V} (hz : T.spans S z) :
    A z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := hz
  exact c x y (h x hx) (h y hy)

def deepest (x : V) (S : List V) (p : V) :=
  p ∈ S ∧ ∀ y ∈ S, T.anc (T.meet x y) (T.meet x p)

theorem nearest (x : V) (S : List V) (h : S ≠ []) :
    ∃ p, T.deepest x S p := by
  induction S with
  | nil => contradiction
  | cons a S ih =>
    by_cases z : S = []
    · subst S
      refine ⟨a,List.mem_cons_self,?_⟩
      intro y hy
      simp only [List.mem_singleton] at hy
      rw [hy]; exact T.idem _
    obtain ⟨p,hp,k⟩ := ih z
    rcases T.chain _ _ x (T.leLeft x a) (T.leLeft x p) with t|t
    · refine ⟨p,List.mem_cons_of_mem _ hp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact t
      · exact k y hy
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact T.idem _
      · exact T.trans (k y hy) (show T.anc (T.meet x p) (T.meet x a) by rw [anc,T.comm]; exact t)

theorem reuse {x p y : V} {S : List V} (h : T.deepest x S p) (hy : y ∈ S) :
    T.meet x y = T.meet x p ∨ T.meet x y = T.meet p y := by
  have a := h.2 y hy
  have b : T.anc (T.meet x y) p := T.trans a (T.leRight _ _)
  have e := T.fork p x y
  rw [T.comm p (T.meet x y),b,T.comm p x] at e
  exact e

theorem increment {x p z : V} {S : List V} (h : T.deepest x S p) :
    T.spans (x :: S) z ↔ z = x ∨ z = T.meet x p ∨ T.spans S z := by
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rcases List.mem_cons.mp ha with rfl|hA <;> rcases List.mem_cons.mp hb with rfl|hB
    · exact .inl (T.idem _)
    · exact .inr ((T.reuse h hB).imp_right fun e => ⟨_,h.1,_,hB,e.symm⟩)
    · rw [T.comm]; exact .inr ((T.reuse h hA).imp_right fun e => ⟨_,h.1,_,hA,e.symm⟩)
    · exact .inr (.inr ⟨_,hA,_,hB,rfl⟩)
  · rintro (rfl | rfl | e)
    · exact T.seed List.mem_cons_self
    · exact ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem x h.1,rfl⟩
    · exact T.spanMono (fun _ hi => List.mem_cons_of_mem _ hi) e

def graph (S U : List V) := U.Nodup ∧ ∀ z, z ∈ U ↔ T.spans S z

-- Every seed list has a distinct-vertex list realizing the closure.
theorem realize (S : List V) : ∃ U, T.graph S U := by
  let P := S.flatMap fun i => S.map (T.meet i)
  have e : ∀ z, z ∈ P ↔ T.spans S z := by
    intro z
    simp [P,List.mem_flatMap,List.mem_map,spans]
  have d (L : List V) : ∃ U : List V, U.Nodup ∧ ∀ z, z ∈ U ↔ z ∈ L := by
    induction L with
    | nil => exact ⟨[],.nil,fun _ => Iff.rfl⟩
    | cons x L ih =>
      obtain ⟨U,hU,t⟩ := ih
      by_cases h : x ∈ U
      · refine ⟨U,hU,fun z => ?_⟩
        rw [List.mem_cons,← t]
        exact ⟨.inr,fun q => q.elim (fun e => e.symm ▸ h) id⟩
      · exact ⟨x::U,List.nodup_cons.mpr ⟨h,hU⟩,fun z => by rw [List.mem_cons,List.mem_cons,t]⟩
  obtain ⟨U,h,t⟩ := d P
  exact ⟨U,h,fun z => (t z).trans (e z)⟩

-- A partial cover of any nonempty base extends by at most two vertices per extra seed.
theorem extendCover (R : List V) {S W : List V} (h : S ≠ [])
    (c : ∀ z, T.spans S z → z ∈ W) :
    ∃ U : List V, U.length ≤ W.length+2*R.length ∧ ∀ z, T.spans (R++S) z → z ∈ U := by
  induction R with
  | nil => exact ⟨W,by simp,c⟩
  | cons x R ih =>
    obtain ⟨U,hu,e⟩ := ih
    obtain ⟨p,hp⟩ := T.nearest x (R++S) (by simp [h])
    refine ⟨x::T.meet x p::U,by simp only [List.length_cons]; omega,?_⟩
    intro z hz
    rw [List.cons_append,T.increment hp] at hz
    rw [List.mem_cons,List.mem_cons]
    exact hz.imp_right fun r => r.imp_right (e z)

theorem fromCover {L U R S W : List V} (g : T.graph L U) (h : S ≠ []) (b : L ⊆ R++S)
    (c : ∀ z, T.spans S z → z ∈ W) : U.length ≤ W.length + 2*R.length := by
  obtain ⟨Y,hy,e⟩ := T.extendCover R h c
  apply Nat.le_trans _ hy
  apply g.1.length_le_of_subset
  intro z hz
  exact e z (T.spanMono b ((g.2 z).mp hz))

theorem bound {S U : List V} (g : T.graph S U) :
    U.length ≤ 2*S.length - 1 := by
  cases S with
  | nil =>
    have e : U = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨x,hx,_⟩ := (g.2 z).mp hz
      contradiction
    rw [e]; exact Nat.zero_le _
  | cons x S =>
    have sub : x::S ⊆ S++[x] := by
      intro z hz
      simp only [List.mem_cons] at hz
      simp only [List.mem_append,List.mem_singleton]
      exact hz.symm
    have c : ∀ z, T.spans [x] z → z ∈ [x] := by
      intro z hz
      simp [spans,T.idem] at hz
      simp [hz]
    have d := T.fromCover g (by simp) sub c
    simp only [List.length_cons,List.length_nil] at d ⊢
    omega

-- Distinct seeds must be incomparable, and three seeds must not split from
-- a single branching point along three different branches.
def free (S : List V) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → T.meet x y ≠ x
def binary (S : List V) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
    T.meet x y = T.meet x z → T.meet x y ≠ T.meet y z

theorem fresh {x p : V} {S : List V} (hx : x ∉ S)
    (f : T.free (x::S)) (b : T.binary (x::S)) (h : T.deepest x S p) :
    x ≠ T.meet x p ∧ ¬ T.spans S x ∧ ¬ T.spans S (T.meet x p) := by
  have nz {y : V} (hy : y ∈ S) : x ≠ y := fun e => hx (e.symm ▸ hy)
  have n {y : V} (hy : y ∈ S) : T.meet x y ≠ x :=
    f x List.mem_cons_self y (List.mem_cons_of_mem _ hy) (nz hy)
  refine ⟨Ne.symm (n h.1),?_,?_⟩
  · rintro ⟨a,ha,y,_,e⟩
    have l := T.leLeft a y
    rw [e] at l
    exact n ha l
  · rintro ⟨a,ha,c,hc,e⟩
    have eq {y : V} (hy : y ∈ S) (m : T.anc (T.meet x p) y) :
        T.meet x y = T.meet x p := T.antisymm (h.2 _ hy) (T.common (T.leLeft _ _) m)
    have ea := eq ha (by rw [← e]; exact T.leLeft _ _)
    have ec := eq hc (by rw [← e]; exact T.leRight _ _)
    have ac : a ≠ c := by
      intro r
      subst c
      rw [T.idem] at e
      apply f a (List.mem_cons_of_mem _ ha) x List.mem_cons_self (Ne.symm (nz ha))
      rw [T.comm,ea,e]
    exact b x List.mem_cons_self a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc)
      (nz ha) (nz hc) ac (ea.trans ec.symm) (ea.trans e.symm)

theorem reaches {S U : List V} (d : S.Nodup) (g : T.graph S U)
    (f : T.free S) (b : T.binary S) : U.length = 2*S.length-1 := by
  apply Nat.le_antisymm (T.bound g)
  induction S generalizing U with
  | nil => exact Nat.zero_le _
  | cons x S ih =>
    by_cases z : S = []
    · subst S
      have m : x ∈ U := (g.2 x).mpr (T.seed List.mem_cons_self)
      exact List.length_pos_of_mem m
    obtain ⟨hx,d⟩ := List.nodup_cons.mp d
    obtain ⟨p,hp⟩ := T.nearest x S z
    obtain ⟨W,w⟩ := T.realize S
    have t := ih d w (fun a ha y hy =>
        f a (List.mem_cons_of_mem _ ha) y (List.mem_cons_of_mem _ hy))
      (fun a ha y hy c hc => b a (List.mem_cons_of_mem _ ha)
        y (List.mem_cons_of_mem _ hy) c (List.mem_cons_of_mem _ hc))
    obtain ⟨a,e,m⟩ := T.fresh hx f b hp
    have r : (x::T.meet x p::W).Nodup := by
      rw [List.nodup_cons,List.nodup_cons,List.mem_cons,w.2,w.2]
      exact ⟨fun q => q.elim a e,m,w.1⟩
    have sub : x::T.meet x p::W ⊆ U := by
      intro y hy
      rw [g.2,T.increment hp]
      rwa [List.mem_cons,List.mem_cons,w.2] at hy
    have j := r.length_le_of_subset sub
    simp only [List.length_cons] at j ⊢
    omega

theorem necessary {S U : List V} (d : S.Nodup) (g : T.graph S U)
    (t : U.length = 2*S.length-1) : T.free S ∧ T.binary S := by
  constructor
  · intro x hx y hy xy e
    let R := (S.erase x).erase y
    have a : y ∈ S.erase x := d.mem_erase_iff.mpr ⟨Ne.symm xy,hy⟩
    have l : R.length = S.length-1-1 := by
      unfold R; rw [List.length_erase_of_mem a,List.length_erase_of_mem hx]
    have low := List.length_pos_of_mem a
    rw [List.length_erase_of_mem hx] at low
    have sub : S ⊆ R++[x,y] := by
      intro i hi
      simp only [R,List.mem_append,(d.erase x).mem_erase_iff,d.mem_erase_iff,
        List.mem_cons,List.not_mem_nil]
      grind
    have c : ∀ z, T.spans [x,y] z → z ∈ [x,y] := by
      rintro z ⟨i,hi,j,hj,rfl⟩
      simp only [List.mem_cons,List.not_mem_nil] at hi hj ⊢
      have ex := T.comm x y
      have ix := T.idem x
      have iy := T.idem y
      grind
    have h := T.fromCover g (by simp) sub c
    simp only [List.length_cons,List.length_nil] at h
    omega
  · intro x hx y hy z hz xy xz yz e f
    let R := ((S.erase x).erase y).erase z
    have a : y ∈ S.erase x := d.mem_erase_iff.mpr ⟨Ne.symm xy,hy⟩
    have b : z ∈ (S.erase x).erase y := (d.erase x).mem_erase_iff.mpr
      ⟨Ne.symm yz,d.mem_erase_iff.mpr ⟨Ne.symm xz,hz⟩⟩
    have l : R.length = S.length-1-1-1 := by
      unfold R; rw [List.length_erase_of_mem b,List.length_erase_of_mem a,List.length_erase_of_mem hx]
    have low := List.length_pos_of_mem b
    rw [List.length_erase_of_mem a,List.length_erase_of_mem hx] at low
    have sub : S ⊆ R++[x,y,z] := by
      intro i hi
      simp only [R,List.mem_append,((d.erase x).erase y).mem_erase_iff,(d.erase x).mem_erase_iff,
        d.mem_erase_iff,List.mem_cons,List.not_mem_nil]
      grind
    have c : ∀ u, T.spans [x,y,z] u → u ∈ [x,y,z,T.meet x y] := by
      rintro u ⟨i,hi,j,hj,rfl⟩
      simp only [List.mem_cons,List.not_mem_nil] at hi hj ⊢
      have h₁ := T.comm x y
      have h₂ := T.comm x z
      have h₃ := T.comm y z
      have i₁ := T.idem x
      have i₂ := T.idem y
      have i₃ := T.idem z
      grind
    have h := T.fromCover g (by simp) sub c
    simp only [List.length_cons,List.length_nil] at h
    omega

theorem sharpIff {S U : List V} (d : S.Nodup) (g : T.graph S U) :
    U.length = 2*S.length-1 ↔ T.free S ∧ T.binary S :=
  ⟨T.necessary d g,fun h => T.reaches d g h.1 h.2⟩

-- No endpoint or unary vertex can be synthesized from the others.
def essential (U : List V) (a : V) := a ∈ U ∧
  ¬ ∃ x ∈ U, ∃ y ∈ U, T.meet x y = a ∧ x ≠ a ∧ y ≠ a

theorem top (U : List V) (a : V) :
    ∃ z, T.anc a z ∧ (z = a ∨ z ∈ U) ∧ ∀ w ∈ U, T.anc z w → w = z := by
  induction U with
  | nil => exact ⟨a,T.idem _,.inl rfl,fun _ h => (False.elim (List.not_mem_nil h))⟩
  | cons x U ih =>
    obtain ⟨z,hz,hm,hw⟩ := ih
    by_cases h : T.anc z x
    · refine ⟨x,T.trans hz h,.inr List.mem_cons_self,?_⟩
      intro w h₁ h₂
      rcases List.mem_cons.mp h₁ with e|r
      · exact e
      · have e := hw w r (T.trans h h₂)
        rw [e] at h₂ ⊢
        exact T.antisymm h h₂
    · refine ⟨z,hz,hm.imp_right (List.mem_cons_of_mem x),?_⟩
      intro w h₁ h₂
      rcases List.mem_cons.mp h₁ with rfl|r
      · contradiction
      · exact hw _ r h₂

theorem lift {U : List V} {a : V} (ha : a ∈ U) :
    ∃ z, T.essential U z ∧ T.anc a z := by
  obtain ⟨z,l,q,h⟩ := T.top U a
  have m : z ∈ U := q.elim (fun e => e.symm ▸ ha) id
  refine ⟨z,⟨m,?_⟩,l⟩
  rintro ⟨x,hx,y,_,rfl,n,_⟩
  exact n (h x hx (T.leLeft _ _))

theorem generateIff {S U : List V} (c : T.closed U) (sub : S ⊆ U) :
    (∀ z, z ∈ U ↔ T.spans S z) ↔ (∀ a, T.essential U a → a ∈ S) := by
  constructor
  · intro h a ha
    obtain ⟨x,hx,y,hy,e⟩ := (h a).mp ha.1
    apply Classical.byContradiction
    intro n
    exact ha.2 ⟨x,sub hx,y,sub hy,e,fun f => n (f ▸ hx),fun f => n (f ▸ hy)⟩
  · intro h z
    constructor
    · intro hz
      by_cases b : T.essential U z
      · exact T.seed (h z b)
      have q : ∃ x ∈ U, ∃ y ∈ U, T.meet x y = z ∧ x ≠ z ∧ y ≠ z :=
        Classical.byContradiction fun n => b ⟨hz,n⟩
      obtain ⟨x,hx,y,hy,e,n,m⟩ := q
      obtain ⟨w,hw,l⟩ := T.lift hx
      obtain ⟨v,hv,r⟩ := T.lift hy
      have f : T.meet w y = z := (T.slide l (fun u => n (u.symm.trans e))).trans e
      have j : T.meet y w = z := (T.comm _ _).trans f
      exact ⟨w,h w hw,v,h v hv,(T.comm _ _).trans
        ((T.slide r (fun u => m (u.symm.trans j))).trans j)⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact c _ (sub hx) _ (sub hy)

noncomputable def base (U : List V) := U.filter (fun i => decide (T.essential U i))

theorem uniqueBase {U : List V} (c : T.closed U) :
    (∀ z, z ∈ U ↔ T.spans (T.base U) z) ∧
    ∀ S : List V, S ⊆ U → (∀ z, z ∈ U ↔ T.spans S z) → T.base U ⊆ S := by
  constructor
  · exact (T.generateIff (S := T.base U) c (fun _ h => (List.mem_filter.mp h).1)).mpr
      fun _ h => List.mem_filter.mpr ⟨h.1,decide_eq_true h⟩
  · intro S sub h a ha
    exact (T.generateIff c sub).mp h a (of_decide_eq_true (List.mem_filter.mp ha).2)

-- Enumerate subsets in the fixed vertex order, then weight every
-- generating subset by an arbitrary natural-valued function of its size.
def subs : List V → List (List V)
 | [] => [[]]
 | x::L => subs L ++ (subs L).map (List.cons x)

theorem subsMem {U S : List V} : S ∈ subs U ↔ S.Sublist U := by
  induction U generalizing S with
  | nil => simp [subs]
  | cons x U ih =>
    simp only [subs,List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
    exact or_congr Iff.rfl ⟨fun ⟨r,h,e⟩ => ⟨r,e.symm,h⟩,fun ⟨r,e,h⟩ => ⟨r,h,e.symm⟩⟩

theorem subsNd {U : List V} (d : U.Nodup) : (subs U).Nodup := by
  induction U with
  | nil => simp [subs]
  | cons x U ih =>
    obtain ⟨hx,d⟩ := List.nodup_cons.mp d
    rw [subs,List.nodup_append]
    refine ⟨ih d,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) (ih d)
    · rintro A h B k rfl
      obtain ⟨S,_,rfl⟩ := List.mem_map.mp k
      exact hx ((subsMem.mp h).subset List.mem_cons_self)

theorem canonical {U A B : List V} (d : U.Nodup) (ha : A ∈ subs U) (hb : B ∈ subs U)
    (h : ∀ i, i ∈ A ↔ i ∈ B) : A = B := by
  induction U generalizing A B with
  | nil => simp [subs] at ha hb; rw [ha,hb]
  | cons x U ih =>
    obtain ⟨hx,d⟩ := List.nodup_cons.mp d
    rw [subsMem,List.sublist_cons_iff] at ha hb
    rcases ha with a|⟨A,rfl,a⟩ <;> rcases hb with b|⟨B,rfl,b⟩
    · exact ih d (subsMem.mpr a) (subsMem.mpr b) h
    · exact (hx (a.subset ((h x).mpr List.mem_cons_self))).elim
    · exact (hx (b.subset ((h x).mp List.mem_cons_self))).elim
    · apply congrArg (List.cons x)
      apply ih d (subsMem.mpr a) (subsMem.mpr b)
      intro i
      by_cases e : i=x
      · subst i
        exact ⟨fun h => (hx (a.subset h)).elim,fun h => (hx (b.subset h)).elim⟩
      · simpa [e] using h i

theorem complete {U S : List V} (sub : S ⊆ U) :
    ∃ A ∈ subs U, ∀ i, i ∈ S ↔ i ∈ A := by
  refine ⟨U.filter (fun i => decide (i ∈ S)),subsMem.mpr (List.filter_sublist),?_⟩
  intro i
  rw [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨sub h,h⟩,And.right⟩

def wants (P : V → Prop) (U S : List V) := ∀ i ∈ U, P i → i ∈ S

noncomputable def weight (P : V → Prop) (f : Nat → Nat) (U S : List V) (a : Nat) :=
  if wants P U S then f (a+S.length) else 0

noncomputable def score (P : V → Prop) (f : Nat → Nat) (U : List V) (a : Nat) :=
  ((subs U).map fun S => weight P f U S a).sum

def pascal (f : Nat → Nat) : Nat → Nat → Nat
  | 0,a => f a
  | k+1,a => pascal f k a + pascal f k (a+1)

noncomputable def needed (P : V → Prop) (U : List V) :=
  (U.filter (fun i => decide (P i))).length

theorem nextScore {x : V} {U : List V} (h : x ∉ U) (P : V → Prop) (f : Nat → Nat) (a : Nat) :
    score P f (x::U) a = (if P x then 0 else score P f U a) + score P f U (a+1) := by
  have lo : ∀ S ∈ subs U, weight P f (x::U) S a =
      if P x then 0 else weight P f U S a := by
    intro S hs
    have t : x ∉ S := fun e => h ((subsMem.mp hs).subset e)
    have e : wants P (x::U) S ↔ ¬ P x ∧ wants P U S := by
      unfold wants; simp only [List.mem_cons]; grind
    unfold weight; rw [e]; grind
  have hi : ∀ S ∈ subs U, weight P f (x::U) (x::S) a = weight P f U S (a+1) := by
    intro S _
    have e : wants P (x::U) (x::S) ↔ wants P U S := by
      unfold wants; simp only [List.mem_cons]; grind
    unfold weight; rw [e,List.length_cons,show a+(S.length+1)=a+1+S.length by omega]
  unfold score
  rw [subs,List.map_append,List.sum_append,List.map_map,List.map_congr_left lo]
  have j : ((subs U).map ((fun S => weight P f (x::U) S a) ∘ List.cons x)) =
      (subs U).map (fun S => weight P f U S (a+1)) := List.map_congr_left hi
  rw [j]
  by_cases p : P x
  · simp only [p,if_true]
    have z (L : List (List V)) : (L.map (fun _ => 0 : List V → Nat)).sum = 0 := by
      induction L <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add]
    rw [z]
  · simp [p]

theorem scoreClosed (P : V → Prop) (f : Nat → Nat) {U : List V} (d : U.Nodup) (a : Nat) :
    score P f U a = pascal f (U.length-needed P U) (a+needed P U) := by
  induction U generalizing a with
  | nil =>
    have h : wants P [] [] := by simp [wants]
    simp [score,weight,subs,needed,h,pascal]
  | cons x U ih =>
    obtain ⟨hx,d⟩ := List.nodup_cons.mp d
    rw [nextScore hx]
    have le : needed P U ≤ U.length := List.length_filter_le _ _
    by_cases p : P x
    · have h : needed P (x::U) = needed P U + 1 := by simp [needed,p]
      rw [if_pos p,Nat.zero_add,h,List.length_cons,Nat.add_sub_add_right,
        ih d (a+1),show a+1+needed P U = a+(needed P U+1) by omega]
    · have h : needed P (x::U) = needed P U := by simp [needed,p]
      rw [if_neg p,h,List.length_cons,show U.length+1-needed P U = U.length-needed P U+1 by omega,
        pascal,ih d a,ih d (a+1),show a+1+needed P U = a+needed P U+1 by omega]

noncomputable def gen (U : List V) (f : Nat → Nat) :=
  ((subs U).map fun S => if (∀ z, z ∈ U ↔ T.spans S z) then f S.length else 0).sum

theorem genFormula {U : List V} (d : U.Nodup) (c : T.closed U) (f : Nat → Nat) :
    T.gen U f = pascal f (U.length-(T.base U).length) (T.base U).length := by
  have e : T.gen U f = score (T.essential U) f U 0 := by
    unfold gen score
    apply congrArg List.sum
    apply List.map_congr_left
    intro S hS
    have iff : (∀ z, z ∈ U ↔ T.spans S z) ↔ wants (T.essential U) U S := by
      rw [T.generateIff c (subsMem.mp hS).subset]
      exact ⟨fun h i _ => h i,fun h i hi => h i hi.1 hi⟩
    unfold weight
    rw [iff,Nat.zero_add]
  rw [e,scoreClosed _ _ d,Nat.zero_add]; rfl

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => choose n (k+1)+choose n k

theorem pascalOne (k j m : Nat) :
    pascal (fun r => if r=k then 1 else 0) j m =
      if m ≤ k then choose j (k-m) else 0 := by
  induction j generalizing m with
  | zero =>
    rw [pascal]
    by_cases a : m=k
    · subst m; simp [choose]
    · by_cases b : m≤k
      · rw [if_neg a,if_pos b,show k-m=k-m-1+1 by omega,choose]
      · rw [if_neg a,if_neg b]
  | succ j ih =>
    rw [pascal,ih,ih]
    by_cases a : m<k
    · rw [if_pos (show m≤k by omega),if_pos (show m+1≤k by omega),
        if_pos (show m≤k by omega),show k-m=k-(m+1)+1 by omega,choose]
    · by_cases b : m=k
      · subst m; simp [choose]
      · rw [if_neg (show ¬m≤k by omega),if_neg (show ¬m+1≤k by omega),
          if_neg (show ¬m≤k by omega)]

-- Among generating subsets of size k all m indispensable vertices must be
-- present; the remaining k-m slots are chosen freely from the other n-m.
theorem countK {U : List V} (d : U.Nodup) (c : T.closed U) (k : Nat) :
    T.gen U (fun r => if r=k then 1 else 0) =
      if (T.base U).length ≤ k then choose (U.length-(T.base U).length) (k-(T.base U).length)
      else 0 := by rw [T.genFormula d c,pascalOne]

theorem pascalPow (z j m : Nat) :
    pascal (fun r => z^r) j m = z^m*(1+z)^j := by
  induction j generalizing m with
  | zero => simp [pascal]
  | succ j ih =>
    rw [pascal,ih,ih,Nat.pow_succ z,Nat.pow_succ (1+z)]
    grind

theorem generatingPolynomial {U : List V} (d : U.Nodup) (c : T.closed U) (z : Nat) :
    T.gen U (fun k => z^k) = z^(T.base U).length * (1+z)^(U.length-(T.base U).length) := by
  rw [T.genFormula d c,pascalPow]

end Tree
end Branching

#print axioms Branching.Tree.realize
#print axioms Branching.Tree.spanClosed
#print axioms Branching.Tree.increment
#print axioms Branching.Tree.bound
#print axioms Branching.Tree.sharpIff
#print axioms Branching.Tree.uniqueBase
#print axioms Branching.Tree.subsNd
#print axioms Branching.Tree.canonical
#print axioms Branching.Tree.complete
#print axioms Branching.Tree.countK
#print axioms Branching.Tree.generatingPolynomial

namespace Branching

-- Conversion from the usual poset definition: ancestors below a vertex
-- are comparable and the given LCA is their greatest common lower bound.
structure Ancestors (V : Type) where
  below : V → V → Prop
  self : ∀ x, below x x
  antisymm : ∀ x y, below x y → below y x → x = y
  chain : ∀ x y z, below x z → below y z → below x y ∨ below y x
  lca : V → V → V
  glb : ∀ a x y, below a (lca x y) ↔ below a x ∧ below a y

namespace Ancestors
variable {V : Type} (P : Ancestors V)

theorem extLe {a b : V} (h : ∀ x, P.below x a ↔ P.below x b) : a = b :=
  P.antisymm _ _ ((h _).mp (P.self _)) ((h _).mpr (P.self _))

theorem low {x y : V} (h : P.below x y) : P.lca x y = x :=
  P.antisymm _ _ ((P.glb _ x y).mp (P.self _)).1 ((P.glb _ _ _).mpr ⟨P.self _,h⟩)

theorem swap (x y : V) : P.lca x y = P.lca y x :=
  P.extLe fun a => by rw [P.glb,P.glb,and_comm]

def asTree : Tree V where
  meet := P.lca
  idem := fun _ => P.low (P.self _)
  comm := P.swap
  assoc := fun x y z => P.extLe fun a => by simp only [P.glb,and_assoc]
  chain := by
    intro x y z a b
    have h (u : V) (t : P.lca u z = u) : P.below u z :=
      ((P.glb u u z).mp (by rw [t]; exact P.self _)).2
    exact (P.chain _ _ _ (h _ a) (h _ b)).imp (fun w => P.low w)
      (fun w => (P.swap _ _).trans (P.low w))
end Ancestors

-- One infinite rooted comb realizes every possible seed/closure size pair.
inductive Comb where
  | spine : Nat → Comb
  | leaf : Nat → Comb

namespace Comb

def below : Comb → Comb → Prop
  | spine a,spine b => a ≤ b
  | spine a,leaf b => a ≤ b
  | leaf _,spine _ => False
  | leaf a,leaf b => a = b

def meet : Comb → Comb → Comb
  | spine a,spine b => spine (min a b)
  | spine a,leaf b => spine (min a b)
  | leaf a,spine b => spine (min a b)
  | leaf a,leaf b => if a=b then leaf a else spine (min a b)

def order : Ancestors Comb where
  below := below
  lca := meet
  self := by intro x; cases x <;> simp [below]
  antisymm := by intro x y; cases x <;> cases y <;> simp [below] <;> omega
  chain := by intro x y z; cases x <;> cases y <;> cases z <;> simp [below] <;> omega
  glb := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp only [meet] <;>
      (try split) <;> simp [below] <;> omega

abbrev tree := order.asTree

def block (u h k : Nat) := (List.range u).map spine ++ (List.range' h (k-h)).map leaf

theorem blockNd (u h k : Nat) : (block u h k).Nodup := by
  rw [block,List.nodup_append]
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · exact List.Pairwise.imp (fun h e => h (spine.inj e)) List.nodup_range
  · exact List.Pairwise.imp (fun h e => h (leaf.inj e)) (List.nodup_range' 1)
  · rintro a ha b hb e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    contradiction

@[simp] theorem memSpine (i u h k : Nat) : spine i ∈ block u h k ↔ i < u := by
  simp [block]

theorem memLeaf (i u h k : Nat) (e : h ≤ k) : leaf i ∈ block u h k ↔ h ≤ i ∧ i < k := by
  simp [block,List.mem_range'_1,Nat.add_sub_of_le e]

theorem covers {h k : Nat} (p : h < k) : tree.graph (block h h k) (block (k-1) h k) := by
  have r : h ≤ k := Nat.le_of_lt p
  refine ⟨blockNd _ _ _,fun z => ⟨?_,?_⟩⟩
  · intro hz
    cases z with
    | spine i =>
      have c := (memSpine _ _ _ _).mp hz
      by_cases e : i < h
      · exact tree.seed ((memSpine _ _ _ _).mpr e)
      · refine ⟨leaf i,(memLeaf _ _ _ _ r).mpr (by omega),
          leaf (k-1),(memLeaf _ _ _ _ r).mpr (by omega),?_⟩
        change meet (leaf i) (leaf (k-1)) = _
        rw [meet,if_neg (by omega),Nat.min_eq_left (by omega)]
    | leaf i => exact tree.seed ((memLeaf _ _ _ _ r).mpr ((memLeaf _ _ _ _ r).mp hz))
  · rintro ⟨x,hx,y,hy,rfl⟩
    change meet x y ∈ _
    cases x <;> cases y <;>
      simp only [memSpine,memLeaf _ _ _ _ r] at hx hy <;> simp only [meet] <;>
      (try split) <;> simp only [memSpine,memLeaf _ _ _ _ r] <;> omega

theorem spectrum (k n : Nat) :
    (∃ S U : List Comb, S.Nodup ∧ tree.graph S U ∧ S.length=k ∧ U.length=n) ↔
    k ≤ n ∧ n ≤ 2*k-1 := by
  constructor
  · rintro ⟨S,U,d,g,rfl,rfl⟩
    exact ⟨d.length_le_of_subset fun x hx => (g.2 x).mpr (tree.seed hx),tree.bound g⟩
  · rintro ⟨l,u⟩
    by_cases z : k=0
    · have v : n=0 := by omega
      subst k; subst n
      exact ⟨[],[],.nil,⟨.nil,fun _ => by simp [Tree.spans]⟩,rfl,rfl⟩
    let h := 2*k-1-n
    have p : h < k := by unfold h; omega
    refine ⟨_,_,blockNd _ _ _,covers p,?_,?_⟩
    all_goals simp only [block,List.length_append,List.length_map,List.length_range,List.length_range']
    all_goals unfold h; omega

end Comb
end Branching
#print axioms Branching.Comb.spectrum


