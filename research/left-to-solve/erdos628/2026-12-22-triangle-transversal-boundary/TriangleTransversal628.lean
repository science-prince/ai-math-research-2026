import Std

namespace TriangleTransversal628

def ColorOK {V : Type} (E : V → V → Prop) (S : V → Prop) (r : Nat)
    (f : V → Nat) : Prop :=
  (∀ x, S x → f x < r) ∧
  ∀ {x y}, S x → S y → E x y → f x ≠ f y

def shrink (j x : Nat) : Nat := if x < j then x else x - 1

theorem shrink_lt {r j x : Nat} (hj : j < r) (hx : x < r)
    (hne : x ≠ j) : shrink j x < r-1 := by
  unfold shrink
  split <;> omega

theorem shrink_injective {j x y : Nat} (hx : x ≠ j) (hy : y ≠ j)
    (h : shrink j x = shrink j y) : x = y := by
  unfold shrink at h
  split at h <;> split at h <;> omega

theorem packetColor {V : Type} {E : V → V → Prop} (symm : ∀ ⦃v w⦄, E v w → E w v)
    {S : V → Prop} {a r j : Nat} {f g : V → Nat}
    (hf : ColorOK E S a f) (hg : ColorOK E (fun x => ¬ S x) r g) (hj : j < r)
    (missing : ∀ v, ¬ S v → g v = j →
      ∃ i, i < a ∧ ∀ w, S w → f w = i → ¬ E v w) :
    ∃ c, ColorOK E (fun _ => True) (a + (r-1)) c := by
  classical
  let special (v : V) (h : ¬ S v ∧ g v = j) : Nat :=
    Classical.choose (missing v h.1 h.2)
  have hs (v : V) (h : ¬ S v ∧ g v = j) :
      special v h < a ∧ ∀ w, S w → f w = special v h → ¬ E v w :=
    Classical.choose_spec (missing v h.1 h.2)
  let c (v : V) : Nat :=
    if S v then f v
    else if h : ¬ S v ∧ g v = j then special v h else a + shrink j (g v)
  refine ⟨c, ?_, ?_⟩
  · intro x _
    by_cases hx : S x
    · have hfx := hf.1 x hx
      simp only [c, if_pos hx]
      omega
    · by_cases gx : g x = j
      · have hsp := (hs x ⟨hx,gx⟩).1
        simp only [c, if_neg hx, dif_pos (show ¬ S x ∧ g x = j from ⟨hx,gx⟩)]
        omega
      · simpa only [c, if_neg hx, dif_neg (show ¬ (¬S x ∧ g x = j) from fun h => gx h.2)]
          using Nat.add_lt_add_left (shrink_lt hj (hg.1 x hx) gx) a
  · intro x y _ _ edge eq
    by_cases hx : S x <;> by_cases hy : S y
    · exact hf.2 hx hy edge (by simpa only [c, if_pos hx, if_pos hy] using eq)
    · by_cases gy : g y = j
      · have hY : ¬ S y ∧ g y = j := ⟨hy,gy⟩
        exact (hs y hY).2 x hx
          (by simpa only [c, if_pos hx, if_neg hy, dif_pos hY] using eq) (symm edge)
      · have hb := hf.1 x hx
        simp only [c, if_pos hx, if_neg hy,
          dif_neg (show ¬ (¬ S y ∧ g y = j) from fun h => gy h.2)] at eq
        omega
    · by_cases gx : g x = j
      · have hX : ¬ S x ∧ g x = j := ⟨hx,gx⟩
        exact (hs x hX).2 y hy
          (by simpa only [c, if_neg hx, if_pos hy, dif_pos hX] using eq.symm) edge
      · have hb := hf.1 y hy
        simp only [c, if_neg hx, if_pos hy,
          dif_neg (show ¬ (¬ S x ∧ g x = j) from fun h => gx h.2)] at eq
        omega
    · have n := hg.2 hx hy edge
      by_cases gx : g x = j <;> by_cases gy : g y = j
      · exact n (gx.trans gy.symm)
      · have hX : ¬ S x ∧ g x = j := ⟨hx,gx⟩
        have hsp := (hs x hX).1
        simp only [c, if_neg hx, if_neg hy, dif_pos hX,
          dif_neg (show ¬ (¬ S y ∧ g y = j) from fun h => gy h.2)] at eq
        omega
      · have hY : ¬ S y ∧ g y = j := ⟨hy,gy⟩
        have hsp := (hs y hY).1
        simp only [c, if_neg hx, if_neg hy, dif_pos hY,
          dif_neg (show ¬ (¬ S x ∧ g x = j) from fun h => gx h.2)] at eq
        omega
      · simp only [c, if_neg hx, if_neg hy,
          dif_neg (show ¬ (¬ S x ∧ g x = j) from fun h => gx h.2),
          dif_neg (show ¬ (¬ S y ∧ g y = j) from fun h => gy h.2)] at eq
        exact n (shrink_injective gx gy (by omega))

theorem rainbow {V : Type} {E : V → V → Prop} (symm : ∀ ⦃v w⦄, E v w → E w v)
    {S : V → Prop} {a r j : Nat} {f g : V → Nat}
    (hf : ColorOK E S a f) (hg : ColorOK E (fun x => ¬ S x) r g) (hj : j < r)
    (noColor : ¬ ∃ c, ColorOK E (fun _ => True) (a + (r-1)) c) :
    ∃ v, ¬ S v ∧ g v = j ∧ ∀ i, i < a → ∃ w, S w ∧ f w = i ∧ E v w := by
  classical
  apply Classical.byContradiction
  intro no
  apply noColor
  apply packetColor symm hf hg hj
  intro v hv hgj
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨v,hv,hgj,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro z
  apply fail
  exact ⟨i,hi,fun w hw hwf we => z ⟨w,hw,hwf,we⟩⟩

def tri {V : Type} (x y u v : V) : Prop := v = x ∨ v = y ∨ v = u

theorem rainbowTriangle {V : Type} {E : V → V → Prop} (symm : ∀ ⦃v w⦄, E v w → E w v)
    (loopfree : ∀ v, ¬ E v v)
    {x y u : V} (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) {r j : Nat}
    {g : V → Nat} (hg : ColorOK E (fun v => ¬ tri x y u v) r g) (hj : j < r)
    (noColor : ¬ ∃ c, ColorOK E (fun _ => True) (3 + (r-1)) c) :
    ∃ v, ¬ tri x y u v ∧ g v = j ∧ E v x ∧ E v y ∧ E v u := by
  classical
  let f (v : V) : Nat := if v=x then 0 else if v=y then 1 else 2
  have hfx : f x = 0 := by simp [f]
  have hfy : f y = 1 := by simp [f,Ne.symm hxy]
  have hfu : f u = 2 := by simp [f,Ne.symm hxu,Ne.symm hyu]
  have hc : ColorOK E (tri x y u) 3 f := by
    refine ⟨?_,?_⟩
    · intro v hv
      rcases hv with rfl | rfl | rfl <;> simp_all
    · intro v w hv hw he
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first | exact (loopfree _ he).elim | simp [hfx,hfy,hfu]
  obtain ⟨v,hn,hv,hall⟩ := rainbow symm hc hg hj noColor
  have atX := hall 0 (by decide)
  have atY := hall 1 (by decide)
  have atU := hall 2 (by decide)
  refine ⟨v,hn,hv,?_,?_,?_⟩
  · rcases atX with ⟨w,hw,hwf,he⟩
    rcases hw with rfl | rfl | rfl <;> simp_all
  · rcases atY with ⟨w,hw,hwf,he⟩
    rcases hw with rfl | rfl | rfl <;> simp_all
  · rcases atU with ⟨w,hw,hwf,he⟩
    rcases hw with rfl | rfl | rfl <;> simp_all

theorem distinctMisses {V : Type} {R M : V → Prop} (hR : ∃ u, R u)
    (swap : ∀ u, R u → ∃ w, R w ∧ M w ∧ u ≠ w) :
    ∃ v w, R v ∧ R w ∧ M v ∧ M w ∧ v ≠ w := by
  obtain ⟨u,hu⟩ := hR
  obtain ⟨v,hv,hmv,_⟩ := swap u hu
  obtain ⟨w,hw,hmw,hvw⟩ := swap v hv
  exact ⟨v,w,hv,hw,hmv,hmw,hvw⟩

theorem fourMisses {V : Type} {M N : V → Prop}
    (hM : ∃ a b, M a ∧ M b ∧ ¬ N a ∧ ¬ N b ∧ a ≠ b)
    (hN : ∃ c d, N c ∧ N d ∧ ¬ M c ∧ ¬ M d ∧ c ≠ d) :
    ∃ a b c d, M a ∧ M b ∧ N c ∧ N d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a,b,ha,hb,hna,hnb,hab⟩ := hM
  obtain ⟨c,d,hc,hd,_,_,hcd⟩ := hN
  exact ⟨a,b,c,d,ha,hb,hc,hd,hab,
    (fun h => hna (h ▸ hc)),(fun h => hna (h ▸ hd)),
    (fun h => hnb (h ▸ hc)),(fun h => hnb (h ▸ hd)),hcd⟩

theorem smallTGap {b t j : Nat} (ht : t ≤ b+4)
    (hj : b+1 ≤ j) (hu : 4 ≤ t-j) : False := by
  omega

theorem edgeBootstrap {b t degX degY : Nat}
    (hX : b+1 ≤ degX) (hY : b-1 ≤ degY) (hb : 1 ≤ b)
    (ht : t < 2*b) : t < degX+degY := by
  omega

theorem tall6eleven {h : Nat} (hh : 1 ≤ h) (ineq : 5*(2*h+1) ≤ 11*(h-1)) :
    33 ≤ 2*h+1 := by
  omega

theorem tall6twelve {h : Nat} (hh : 1 ≤ h) (ineq : 5*(2*h+1) ≤ 12*(h-1)) :
    19 ≤ 2*h+1 := by
  omega

theorem matchingAtMostThree {m : Nat} (h : 2*m ≤ 7) : m ≤ 3 := by omega
theorem b6no7common {m : Nat} (h : 2*m ≤ 7) (free : 7-m+2 < 6) : False := by omega

theorem exact8Link {p q s : Nat} (total : 3*p+5*q+2*s = 8)
    (cover : p+2*q+s ≤ 3) :
    (p=1 ∧ q=1 ∧ s=0) ∨ (p=2 ∧ q=0 ∧ s=1) := by omega

#print axioms shrink_lt
#print axioms shrink_injective
#print axioms packetColor
#print axioms rainbow
#print axioms rainbowTriangle
#print axioms distinctMisses
#print axioms fourMisses
#print axioms smallTGap
#print axioms edgeBootstrap
#print axioms tall6eleven
#print axioms tall6twelve
#print axioms matchingAtMostThree
#print axioms b6no7common
#print axioms exact8Link

def sideCommon {V : Type} (E : V → V → Prop) (A : V → Prop) (x y v : V) : Prop :=
  ¬ A v ∧ E v x ∧ E v y

theorem actualSideMisses {V : Type} {E : V → V → Prop} {A : V → Prop}
    (symm : ∀ ⦃v w⦄, E v w → E w v) (loopfree : ∀ v, ¬ E v v)
    {x y z : V} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hz : A z)
    (noThird : ∀ v, A v → E v x → E v y → False)
    (hR : ∃ u, sideCommon E A x y u)
    {r : Nat}
    (triColor : ∀ u, sideCommon E A x y u →
      ∃ g, ColorOK E (fun v => ¬ tri x y u v) r g)
    (noColor : ¬ ∃ c, ColorOK E (fun _ => True) (3+(r-1)) c) :
    ∃ u v, sideCommon E A x y u ∧ sideCommon E A x y v ∧
      ¬ E z u ∧ ¬ E z v ∧ u ≠ v := by
  apply distinctMisses hR
  intro u h
  obtain ⟨g,hg⟩ := triColor u h
  have hzu : z ≠ u := fun eq => h.1 (eq ▸ hz)
  have houtside : ¬ tri x y u z := by
    intro h'
    rcases h' with e | e | e
    · exact hzx e
    · exact hzy e
    · exact hzu e
  have hr := hg.1 z houtside
  have hxu : x ≠ u := fun e => loopfree u (e ▸ h.2.1)
  have hyu : y ≠ u := fun e => loopfree u (e ▸ h.2.2)
  obtain ⟨v,hv,hgval,hvx,hvy,_⟩ :=
    rainbowTriangle symm loopfree hxy hxu hyu hg hr noColor
  refine ⟨v,⟨fun ha => noThird v ha hvx hvy,hvx,hvy⟩, ?_, ?_⟩
  · intro ez
    exact hg.2 houtside hv ez hgval.symm
  · intro e
    exact hv (Or.inr (Or.inr e.symm))

theorem noThreeOddCycleAttachments {len x y z : Nat}
    (hlen : 5 ≤ len) (ho : len % 2 = 1)
    (hxy : x < y) (hyz : y < z) (hz : z < len)
    (h₁ : y-x = 2 ∨ y-x = len-2)
    (h₂ : z-y = 2 ∨ z-y = len-2)
    (h₃ : z-x = 2 ∨ z-x = len-2) :
    False := by
  cases h₁ <;> cases h₂ <;> cases h₃ <;> omega

theorem sharpSaturation {t l m n : Nat}
    (room : t ≤ l+4) (h₁ : 2 ≤ n) (h₂ : m+n+ l ≤ t)
    (h₃ : 2 ≤ m) : t=l+4 ∧ m=2 ∧ n=2 := by
  omega

#print axioms actualSideMisses
#print axioms noThreeOddCycleAttachments
#print axioms sharpSaturation

end TriangleTransversal628

