import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Lowest-common-ancestor closure, stated intrinsically.
   Lower means closer to the root, so the ancestors of a vertex are a chain. -/
namespace Projection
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


def closed (C : List V) := ∀ a ∈ C, ∀ b ∈ C, T.meet a b ∈ C
def tagged (x : V) (C : List V) (v : V) :=
  v = x ∨ (∃ i ∈ C, T.meet x i = v) ∨ v ∈ C

-- The only order-specific argument in the projection proof.
theorem uniqueShadow (x : V) {C : List V} (cl : T.closed C)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C)
    (na : T.meet x a ∉ C) (nb : T.meet x b ∉ C) : T.meet x a = T.meet x b := by
  have flip (i j : V) (hi : i ∈ C) (hj : j ∈ C)
      (n : T.meet x i ∉ C) (e : T.anc (T.meet x i) (T.meet x j)) :
      T.anc (T.meet x j) (T.meet x i) := by
    rcases T.chain (T.meet x j) (T.meet i j) j (T.leRight _ _) (T.leRight _ _) with f | f
    · exact T.common (T.leLeft _ _) (T.trans f (T.leLeft _ _))
    · have z : T.anc (T.meet i j) (T.meet x j) := (T.comm _ _).trans f
      have eq : T.meet x i = T.meet i j :=
        T.antisymm (T.common (T.leRight _ _) (T.trans e (T.leRight _ _)))
          (T.common (T.trans z (T.leLeft _ _)) (T.leLeft _ _))
      exact (n (eq.symm ▸ cl i hi j hj)).elim
  rcases T.chain (T.meet x a) (T.meet x b) x (T.leLeft _ _) (T.leLeft _ _) with e | e
  · exact T.antisymm e (flip a b ha hb na e)
  · have z : T.anc (T.meet x b) (T.meet x a) := (T.comm _ _).trans e
    exact T.antisymm (flip b a hb ha nb z) z

theorem taggedClosed (x : V) {C : List V} (cl : T.closed C)
    {a b : V} (ha : T.tagged x C a) (hb : T.tagged x C b) :
    T.tagged x C (T.meet a b) := by
  have proj {v} (h : v ∈ C) : T.tagged x C (T.meet x v) := .inr (.inl ⟨v,h,rfl⟩)
  rcases ha with rfl | ⟨i,hi,rfl⟩ | hi <;> rcases hb with rfl | ⟨j,hj,rfl⟩ | hj
  · exact .inl (T.idem _)
  · rw [← T.assoc,T.idem]; exact proj hj
  · exact proj hj
  · rw [T.comm,← T.assoc,T.idem]; exact proj hi
  · rw [← T.assoc,T.leLeft,T.assoc]; exact proj (cl i hi j hj)
  · rw [T.assoc]; exact proj (cl i hi _ hj)
  · rw [T.comm]; exact proj hi
  · rw [T.comm,T.assoc]; exact proj (cl j hj _ hi)
  · exact .inr (.inr (cl _ hi _ hj))

theorem extend (x : V) {C : List V} (cl : T.closed C) :
    ∃ W : List V, W.length ≤ 2 ∧ x ∈ W ∧ T.closed (W++C) := by
  have finish (W : List V)
      (cover : ∀ a, a ∈ W ++ C ↔ T.tagged x C a) : T.closed (W++C) :=
    fun a ha b hb => (cover _).mpr (T.taggedClosed x cl ((cover a).mp ha) ((cover b).mp hb))
  by_cases fresh : ∃ a ∈ C, T.meet x a ∉ C
  · obtain ⟨a, ha, na⟩ := fresh
    refine ⟨[x,T.meet x a],Nat.le_refl _,List.mem_cons_self,finish _ ?_⟩
    intro v
    simp only [List.cons_append,List.nil_append,List.mem_cons]
    constructor
    · rintro (rfl|rfl|e)
      · exact .inl rfl
      · exact .inr (.inl ⟨a,ha,rfl⟩)
      · exact .inr (.inr e)
    · rintro (rfl|⟨b,hb,rfl⟩|e)
      · exact .inl rfl
      · by_cases nb : T.meet x b ∈ C
        · exact .inr (.inr nb)
        · exact .inr (.inl (T.uniqueShadow x cl hb ha nb na))
      · exact .inr (.inr e)
  · refine ⟨[x],by simp,List.mem_cons_self,finish _ ?_⟩
    intro v
    simp only [List.cons_append,List.nil_append,List.mem_cons]
    constructor
    · exact fun h => h.imp_right Or.inr
    · rintro (rfl|⟨b,hb,rfl⟩|e)
      · exact .inl rfl
      · exact .inr (Classical.byContradiction (fun nb => fresh ⟨b,hb,nb⟩))
      · exact .inr e

theorem grow (R : List V) {C : List V} (cl : T.closed C) :
    ∃ W : List V, W.length ≤ 2*R.length ∧ R ⊆ W ∧ T.closed (W++C) := by
  induction R with
  | nil => exact ⟨[],Nat.le_refl _,List.Subset.refl _,cl⟩
  | cons x R ih =>
    obtain ⟨W, hw, rw', cw⟩ := ih
    obtain ⟨K, hk, kx, ck⟩ := T.extend x cw
    refine ⟨K++W,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons]; omega
    · intro z hz
      rw [List.mem_append]
      exact (List.mem_cons.mp hz).imp (fun (e : z=x) => e.symm ▸ kx) (fun h => rw' h)
    · rw [List.append_assoc]
      exact ck

def reaches (S : List V) : Nat → V → Prop
  | 0, z => z ∈ S
  | m+1, z => reaches S m z ∨ ∃ a b, reaches S m a ∧ reaches S m b ∧ T.meet a b = z

theorem protectedBy {S C : List V} (s : S ⊆ C) (cl : T.closed C)
    {m : Nat} {z : V} (hz : T.reaches S m z) : z ∈ C := by
  induction m generalizing z with
  | zero => exact s hz
  | succ m ih =>
    rcases hz with h|⟨a,b,ha,hb,rfl⟩
    · exact ih h
    · exact cl a (ih ha) b (ih hb)

theorem bound (S U : List V) (d : U.Nodup)
    (cover : ∀ z ∈ U, ∃ m, T.reaches S m z) : U.length ≤ 2*S.length-1 := by
  cases S with
  | nil =>
    have e : U ⊆ ([] : List V) := by
      intro z hz
      obtain ⟨_,q⟩ := cover z hz
      exact T.protectedBy (List.Subset.refl _) (by simp [closed]) q
    exact d.length_le_of_subset e
  | cons x S =>
    obtain ⟨W,hw,sub,cl⟩ := T.grow S (C:=[x]) (by simp [closed,T.idem])
    have s : x::S ⊆ W++[x] := by
      intro z hz
      simp only [List.mem_append,List.mem_singleton]
      exact (List.mem_cons.mp hz).symm.imp_left (fun h => sub h)
    have e : U ⊆ W++[x] := by
      intro z hz
      obtain ⟨_,q⟩ := cover z hz
      exact T.protectedBy s cl q
    have t := d.length_le_of_subset e
    simp only [List.length_append,List.length_cons,List.length_nil] at t ⊢
    omega

def reached (S : List V) (z : V) := ∃ m, T.reaches S m z

theorem later {S : List V} {a : V} {m n : Nat} (h : T.reaches S m a) (e : m ≤ n) :
    T.reaches S n a := by
  induction e with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem realize (S : List V) :
    ∃ C : List V, T.closed C ∧ ∀ z, z ∈ C ↔ T.reached S z := by
  obtain ⟨W,_,sub,cl⟩ := T.grow S (C:=[]) (by simp [closed])
  rw [List.append_nil] at cl
  let C := W.filter fun z => decide (T.reached S z)
  have eq (z) : z ∈ C ↔ T.reached S z := by
    simp only [C,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,q⟩ := h
    exact T.protectedBy sub cl q
  refine ⟨C,?_,eq⟩
  intro a ha b hb
  obtain ⟨m,u⟩ := (eq _).mp ha
  obtain ⟨n,v⟩ := (eq _).mp hb
  exact (eq _).mpr ⟨m+n+1,.inr ⟨a,b,T.later u (by omega),T.later v (by omega),rfl⟩⟩

-- The directional difference may count only seeds not already in the other closure.
theorem lipschitz (A B U : List V) (d : U.Nodup)
    (cover : ∀ z ∈ U, T.reached A z ∧ ¬T.reached B z) :
    U.length ≤ 2 * (A.filter fun z => decide (¬T.reached B z)).length := by
  obtain ⟨C,cl,eq⟩ := T.realize B
  obtain ⟨W,b,sub,cw⟩ := T.grow (A.filter fun z => decide (¬T.reached B z)) cl
  have s : A ⊆ W++C := by
    intro z hz
    rw [List.mem_append]
    by_cases h : T.reached B z
    · exact .inr ((eq z).mpr h)
    · exact .inl (sub (List.mem_filter.mpr ⟨hz,decide_eq_true h⟩))
  apply Nat.le_trans _ b
  apply d.length_le_of_subset
  intro z hz
  obtain ⟨⟨_,q⟩,n⟩ := cover z hz
  exact (List.mem_append.mp (T.protectedBy s cw q)).resolve_right (fun t => n ((eq z).mp t))

theorem anti {C : List V} (cl : T.closed C) {x y : V} (n : y ∉ C)
    (hy : T.reached (x::C) y) : T.anc y x := by
  obtain ⟨m,e⟩ := hy
  have h : T.tagged x C y := by
    clear n
    induction m generalizing y with
    | zero =>
      exact (List.mem_cons.mp e).imp_right Or.inr
    | succ m ih =>
      rcases e with e|⟨a,b,ha,hb,rfl⟩
      · exact ih e
      · exact T.taggedClosed x cl (ih ha) (ih hb)
  rcases h with rfl|⟨a,_,rfl⟩|h
  · exact T.idem _
  · exact T.leLeft _ _
  · contradiction

theorem antiExchange {C : List V} (cl : T.closed C)
    {x y : V} (hx : x ∉ C) (hy : y ∉ C) (ne : x ≠ y)
    (h : T.reached (x::C) y) : ¬ T.reached (y::C) x :=
  fun e => ne (T.antisymm (T.anti cl hx e) (T.anti cl hy h))

end Tree
end Projection

#print axioms Projection.Tree.uniqueShadow
#print axioms Projection.Tree.taggedClosed
#print axioms Projection.Tree.bound
#print axioms Projection.Tree.lipschitz
#print axioms Projection.Tree.antiExchange
