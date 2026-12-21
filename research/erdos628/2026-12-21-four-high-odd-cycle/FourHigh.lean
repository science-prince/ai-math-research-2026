import Std

namespace FourHigh

theorem oldColorTransfer {V : Type} {r : Nat} (C A : V → Prop)
    (edge : V → V → Prop) (symm : ∀ {u w}, edge u w → edge w u)
    (alpha : Fin r) (old : V → Fin r) (two : V → Fin 2)
    (properOld : ∀ u w, ¬ C u → ¬ C w → edge u w → old u ≠ old w)
    (indep : ∀ u w, A u → A w → ¬ edge u w)
    (properTwo : ∀ u w, C u → C w → ¬ A u → ¬ A w → edge u w → two u ≠ two w)
    (avoid : ∀ w, ¬ C w → old w = alpha → (∃ u, A u ∧ edge u w) →
      ∃ j : Fin 2, ∀ v, C v → ¬ A v → edge v w → two v ≠ j) :
    ∃ col : V → Nat, (∀ u, col u < r+2) ∧
      ∀ u w, edge u w → col u ≠ col w := by
  classical
  let M (w : V) := ¬ C w ∧ old w = alpha ∧ ∃ u, A u ∧ edge u w
  let q (w : V) : Fin 2 :=
    if h : M w then Classical.choose (avoid w h.1 h.2.1 h.2.2) else 0
  have qavoid (w v : V) (h : M w) (hc : C v) (ha : ¬ A v) (he : edge v w) :
      two v ≠ q w := by
    simpa [q, h] using Classical.choose_spec (avoid w h.1 h.2.1 h.2.2) v hc ha he
  let f (u : V) : Nat :=
    if C u then if A u then alpha.val else r+(two u).val
    else if M u then r+(q u).val else (old u).val
  have bound (u : V) : f u < r+2 := by
    by_cases hc : C u <;> by_cases ha : A u <;> by_cases hm : M u <;>
     simp [f, hc, ha, hm]
    all_goals first | have := alpha.isLt; omega | have := (old u).isLt; omega
  have mixed (u w : V) (hc : C u) (hw : ¬ C w) (e : edge u w) :
      f u ≠ f w := by
    by_cases ha : A u <;> by_cases hm : M w
    · simp [f, hc, hw, ha, hm]
      have := alpha.isLt
      omega
    · intro bad
      have h : old w = alpha := Fin.ext ((by simpa [f, hc, hw, ha, hm] using bad) :
        alpha.val = (old w).val).symm
      exact hm ⟨hw, h, ⟨u,ha,e⟩⟩
    · intro bad
      have h : (two u).val = (q w).val := by simpa [f,hc,hw,ha,hm] using bad
      exact qavoid w u hm hc ha e (Fin.ext h)
    · simp [f,hc,hw,ha,hm]
      have := (old w).isLt
      omega
  refine ⟨f, bound, ?_⟩
  intro u w e
  by_cases cu : C u <;> by_cases cw : C w
  · by_cases au : A u <;> by_cases aw : A w
    · exact (indep u w au aw e).elim
    · simp [f,cu,cw,au,aw]
      have := alpha.isLt
      omega
    · simp [f,cu,cw,au,aw]
      have := alpha.isLt
      omega
    · intro bad
      have h : (two u).val = (two w).val := by simpa [f,cu,cw,au,aw] using bad
      exact properTwo u w cu cw au aw e (Fin.ext h)
  · exact mixed u w cu cw e
  · exact (mixed w u cw cu (symm e)).symm
  · by_cases mu : M u <;> by_cases mw : M w
    · exact (properOld u w cu cw e (mu.2.1.trans mw.2.1.symm)).elim
    · simp [f,cu,cw,mu,mw]
      have := (old w).isLt
      omega
    · simp [f,cu,cw,mu,mw]
      have := (old u).isLt
      omega
    · intro bad
      exact properOld u w cu cw e (Fin.ext (by simpa [f,cu,cw,mu,mw] using bad))

theorem odd_gap (xs : List Nat) (h : xs.sum % 2 = 1) :
    ∃ n ∈ xs, n % 2 = 1 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x % 2 = 1
    · exact ⟨x, by simp, hx⟩
    · have hsum : xs.sum % 2 = 1 := by
        simp at h
        omega
      obtain ⟨n, hn, hnodd⟩ := ih hsum
      exact ⟨n, by simp [hn], hnodd⟩

theorem four_high_budget {k r h : Nat} (hk : k = r+3) (hl : h ≤ 3) :
    (k-1-2 = r) ∧ r+2 < k ∧ h+1 ≤ 4 := by omega

#print axioms oldColorTransfer
#print axioms odd_gap
#print axioms four_high_budget
end FourHigh
