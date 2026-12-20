import Lean

namespace ReflectionRigid

def inside (p x : Nat) : Prop := 0 < x ∧ x < p
def sep (x y : Nat) : Nat := (x-y)+(y-x)
def same {α : Type} (x y u v : α) : Prop :=
  (x=u ∧ y=v) ∨ (x=v ∧ y=u)

theorem sep_mirror {p x y : Nat} (hx : inside p x) (hy : inside p y) :
    sep (p-x) (p-y) = sep x y := by
  unfold inside at hx hy
  unfold sep
  omega

def DistinctDists (p : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y u v, inside p x → inside p y → inside p u → inside p v →
    R x y → R u v → sep x y = sep u v → same x y u v

def Stable (p : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, inside p x → inside p y → R x y → R (p-x) (p-y)

theorem forced {p x y : Nat} {R : Nat → Nat → Prop}
    (hD : DistinctDists p R) (hS : Stable p R)
    (hx : inside p x) (hy : inside p y)
    (_hxy : x ≠ y) (h : R x y) : x+y = p := by
  have hmx : inside p (p-x) := by unfold inside at *; omega
  have hmy : inside p (p-y) := by unfold inside at *; omega
  have hr := hD x y (p-x) (p-y) hx hy hmx hmy h (hS x y hx hy h)
    (sep_mirror hx hy).symm
  unfold same at hr
  unfold inside at hx hy
  rcases hr with h1 | h2 <;> omega

def Covers (p : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ x, inside p x → ∃ y, inside p y ∧ x ≠ y ∧ R x y

theorem antipodal {p : Nat} {R : Nat → Nat → Prop}
    (hD : DistinctDists p R) (hS : Stable p R) (hC : Covers p R)
    {x y : Nat} (hx : inside p x) (hy : inside p y) (hxy : x ≠ y) :
    R x y ↔ x+y = p := by
  constructor
  · exact forced hD hS hx hy hxy
  · intro hz
    obtain ⟨z,hz',hxz,hR⟩ := hC x hx
    have hz'' := forced hD hS hx hz' hxz hR
    have he : z=y := by omega
    exact he ▸ hR

theorem two_matchings_overlap {p : Nat} {R S : Nat → Nat → Prop}
    (hp : 3 ≤ p)
    (hRD : DistinctDists p R) (hRS : Stable p R) (hRC : Covers p R)
    (hSD : DistinctDists p S) (hSS : Stable p S) (hSC : Covers p S) :
    R 1 (p-1) ∧ S 1 (p-1) := by
  have hx : inside p 1 := by unfold inside; omega
  have hy : inside p (p-1) := by unfold inside; omega
  have hn : 1 ≠ p-1 := by omega
  have hsum : 1+(p-1)=p := by omega
  exact ⟨(antipodal hRD hRS hRC hx hy hn).2 hsum,
    (antipodal hSD hSS hSC hx hy hn).2 hsum⟩

theorem atMostOneFixed {p : Nat} {ι : Type}
    (M : ι → Nat → Nat → Prop) (fixed : ι → Prop) (hp : 3 ≤ p)
    (hD : ∀ i, DistinctDists p (M i)) (hS : ∀ i, fixed i → Stable p (M i))
    (hC : ∀ i, Covers p (M i))
    (hDisj : ∀ ⦃i j x y⦄, i ≠ j → M i x y → ¬ M j x y)
    {i j : ι} (hi : fixed i) (hj : fixed j) : i=j := by
  classical
  by_cases hn : i = j
  · exact hn
  · obtain ⟨hr,hs⟩ := two_matchings_overlap hp (hD i) (hS i hi) (hC i)
      (hD j) (hS j hj) (hC j)
    exact (hDisj hn hr hs).elim

theorem noOrderFour (p s t : Nat) (h1 : p = 4*s+1) (h2 : p = 4*t+3) : False := by
  omega

end ReflectionRigid
#print axioms ReflectionRigid.forced
#print axioms ReflectionRigid.antipodal
#print axioms ReflectionRigid.atMostOneFixed
