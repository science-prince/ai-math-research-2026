import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Std.Tactic

namespace TriangleFreeBoundary628

theorem triangleFreeDoubleDegree {V : Type} (F : V → V → Prop) [DecidableRel F]
    (noTri : ∀ ⦃u v w⦄, F u v → F u w → ¬ F v w)
    (D : Finset V) {x y : V} (hxy : F x y) :
    (D.filter (F x)).card + (D.filter (F y)).card ≤ D.card := by
  classical
  have hd : Disjoint (D.filter (F x)) (D.filter (F y)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact noTri hxy (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz').2
  have hs : ((D.filter (F x)) ∪ (D.filter (F y))) ⊆ D :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h := Finset.card_le_card hs
  rwa [Finset.card_union_of_disjoint hd] at h

theorem triangleFreeLinkImpossible {r n d₁ d₂ : Nat}
    (hw : 4 ≤ r) (hs : n ≤ r+3) (h₁ : r ≤ d₁) (h₂ : r ≤ d₂)
    (hd : d₁+d₂ ≤ n) : False := by omega

theorem lightBudget {b a k h t d beta : Nat}
    (hs : t = b+2) (hk : a+b=k+1) (hh : h+1=k)
    (hd : d ≤ t) (hfail : h < d+beta) :
    a ≤ beta+3 := by omega

theorem independentShoreCases {a b h t d : Nat}
    (ha : 3 ≤ a) (hs : t = b+2) (hh : h+2 = a+b)
    (hd : d ≤ t) (hc : d ≤ h) (hfail : h < d+1) :
    (a=3 ∧ d+1=t) ∨ (a=4 ∧ d=t) := by omega

theorem bipartiteShoreCases {b h t d : Nat}
    (hs : t=b+2) (hh : h=b+1) (hc : d≤h) (hfail : h<d+2) :
    d+1=t ∨ d+2=t := by omega

theorem splitHeavy {b d k : Nat} (hk : k=b+2) (hn : k≤ max d 2+2) (hb : 3≤b) :
    b≤d := by omega

theorem tauFourContradictsTriangleFree {n omega tau : Nat}
    (hn : 8 ≤ n) (ht : tau ≤ 4) (h : tau+omega=n) (hω : omega≤2) :
    False := by omega

/-- Exact extension predicate on an independent pure shore. -/
theorem independentCanExtend {V C : Type} (adj : V → V → Prop)
    (B S : V → Prop) [DecidablePred B] (f : V → C)
    (noB : ∀ ⦃u v⦄, B u → B v → ¬ adj u v)
    (cover : ∀ ⦃u v⦄, adj u v → (B u ∧ S v) ∨ (S u ∧ B v) ∨ (¬ B u ∧ ¬ B v))
    (good : ∀ ⦃u v⦄, ¬ B u → ¬ B v → adj u v → f u ≠ f v)
    (allowed : ∀ u, B u → ∃ c, ∀ v, S v → (adj u v ∨ adj v u) → c ≠ f v) :
    ∃ g : V → C, (∀ x, ¬ B x → g x = f x) ∧
      (∀ ⦃u v⦄, adj u v → g u ≠ g v) := by
  classical
  let g : V → C := fun x => if hx : B x then Classical.choose (allowed x hx) else f x
  have gout (x : V) (hx : ¬ B x) : g x = f x := by simp [g,hx]
  have hin (u v : V) (hu : B u) (hv : S v) (hrel : adj u v ∨ adj v u) :
      g u ≠ f v := by
    simpa [g,hu] using Classical.choose_spec (allowed u hu) v hv hrel
  refine ⟨g,gout,?_⟩
  intro u v huv
  rcases cover huv with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have nbv : ¬ B v := fun h => noB hu h huv
    simpa only [gout v nbv] using hin u v hu hv (.inl huv)
  · have nbu : ¬ B u := fun h => noB h hv huv
    simpa only [gout u nbu] using (hin v u hv hu (.inr huv)).symm
  · simpa only [gout u hu,gout v hv] using good hu hv huv

/-- If the opposite bipartite class shares a safe label, failure of the
uniform-side extension forces a neighbor port with a singleton list. -/
theorem uniformExtensionBlocked {V C : Type}
    (U L : V → Prop) (link : V → V → Prop) (allowed : V → C → Prop) (c : C)
    (hU : ∀ v, U v → allowed v c)
    (hL : ∀ v, L v → ∃ d, allowed v d)
    (blocked : ¬ ∃ f : V → C,
       (∀ v, U v → f v = c ∧ allowed v (f v)) ∧
       (∀ v, L v → allowed v (f v)) ∧
       (∀ u v, U u → L v → link u v → f u ≠ f v))
    (disj : ∀ v, L v → ¬ U v) :
    ∃ v, L v ∧ (∃ u, U u ∧ link u v) ∧ allowed v c ∧ ∀ d, allowed v d → d=c := by
  classical
  by_contra hnone
  have opt (v : V) (hv : L v) :
      ∃ d, allowed v d ∧ ((∃ u, U u ∧ link u v) → d ≠ c) := by
    by_cases hne : ∃ u, U u ∧ link u v
    · have h : ∃ d, allowed v d ∧ d ≠ c := by
        by_contra hh
        have hf (d : C) (hd : allowed v d) : d = c :=
          by_contra (fun hdiff => hh ⟨d,hd,hdiff⟩)
        obtain ⟨d,hd⟩ := hL v hv
        exact hnone ⟨v,hv,hne,hf d hd ▸ hd,hf⟩
      obtain ⟨d,hd,hd'⟩ := h
      exact ⟨d,hd,fun _ => hd'⟩
    · obtain ⟨d,hd⟩ := hL v hv
      exact ⟨d,hd,fun h => (hne h).elim⟩
  let f : V → C := fun v =>
    if U v then c else if hv : L v then Classical.choose (opt v hv) else c
  have fu (u : V) (hu : U u) : f u = c := by simp [f,hu]
  have fl (v : V) (hv : L v) :
      allowed v (f v) ∧ ((∃ u, U u ∧ link u v) → f v ≠ c) := by
    simpa [f,disj v hv,hv] using Classical.choose_spec (opt v hv)
  exact blocked ⟨f, fun u hu => ⟨fu u hu, by simpa [fu u hu] using hU u hu⟩,
    fun v hv => (fl v hv).1,
    fun u v hu hv huv => by simpa [fu u hu] using ((fl v hv).2 ⟨u,hu,huv⟩).symm⟩

theorem forcedSingletonPortsInject {V C : Type} (allowed : V → C → Prop)
    (colors : Finset C) (ports : Finset V)
    (must : ∀ c ∈ colors, ∃ v ∈ ports, allowed v c ∧ ∀ d, allowed v d → d = c) :
    colors.card ≤ ports.card := by
  classical
  let ch (c : ↑colors) := Classical.choose (must c c.property)
  have spec (c : ↑colors) := Classical.choose_spec (must c c.property)
  let f : ↑colors → ↑ports := fun c => ⟨ch c,(spec c).1⟩
  have inj : Function.Injective f := by
    intro c d he
    have hcd : ch c = ch d := congrArg Subtype.val he
    have ha : allowed (ch c) d := by
      rw [hcd]
      exact (spec d).2.1
    exact Subtype.ext (((spec c).2.2 d ha).symm)
  simpa using Fintype.card_le_of_injective f inj

theorem inclusionMinimalPairCover {V : Type} (family : Finset V → Prop)
    (M : Finset V)
    (critical : ∀ z ∈ M, ∃ P, family P ∧ z ∈ P ∧ ∀ x, x ∈ P → x ∈ M → x=z) :
    ∀ N ⊂ M, ¬ ∀ P, family P → ∃ x, x ∈ P ∧ x ∈ N := by
  classical
  intro N hN hHit
  obtain ⟨z,hz,hzn⟩ := Finset.exists_of_ssubset hN
  obtain ⟨P,hP,_hp,hu⟩ := critical z hz
  obtain ⟨x,hx,hxn⟩ := hHit P hP
  exact hzn ((hu x hx (hN.1 hxn)) ▸ hxn)

end TriangleFreeBoundary628
#print axioms TriangleFreeBoundary628.triangleFreeDoubleDegree
#print axioms TriangleFreeBoundary628.triangleFreeLinkImpossible
#print axioms TriangleFreeBoundary628.lightBudget
#print axioms TriangleFreeBoundary628.independentShoreCases
#print axioms TriangleFreeBoundary628.bipartiteShoreCases
#print axioms TriangleFreeBoundary628.splitHeavy
#print axioms TriangleFreeBoundary628.tauFourContradictsTriangleFree
#print axioms TriangleFreeBoundary628.independentCanExtend
#print axioms TriangleFreeBoundary628.uniformExtensionBlocked
#print axioms TriangleFreeBoundary628.forcedSingletonPortsInject
#print axioms TriangleFreeBoundary628.inclusionMinimalPairCover
