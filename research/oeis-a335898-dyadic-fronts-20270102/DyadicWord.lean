import DyadicTags

/-! Typed shape of a two-state left collar, independent of the echo sequence. -/
namespace A335898DyadicWord

open A335898DyadicTags

def Shape (a : Nat → Nat) (v D : Nat) : Prop :=
  a (D-2)=v ∧ a (D-1)=v-1 ∧ a D=v-1 ∧ a (D+1)=v

private theorem sub_tag (m x y : Nat) (hm : 0<m) :
    (if m-(x+y)=m then 1 else 0)=nextTag x y := by
  have e : m-(x+y)=m ↔ x=0 ∧ y=0 := by omega
  simp [nextTag,e]

private theorem end_even
    (z : Nat → Nat) (L : Nat) (hL : 8≤L) (rL : L%3=1)
    (val : ∀ j, 2≤j → j<L+2 → z j=(if (j-2)%3=0 then 1 else 0)) :
    z (L-1)=0 ∧ z L=0 ∧ z (L+1)=1 := by
  refine ⟨?_,?_,?_⟩
  · rw [val _ (by omega) (by omega)]
    simp [show ((L-1)-2)%3≠0 by omega]
  · rw [val _ (by omega) (by omega)]
    simp [show (L-2)%3≠0 by omega]
  · rw [val _ (by omega) (by omega)]
    simp [show (L-1)%3=0 by omega]

private theorem end_odd
    (z : Nat → Nat) (L : Nat) (hL : 8≤L) (rL : L%3=2)
    (val : ∀ j, 2≤j → j<L+2 → z j=(if (j-2)%3=0 then 1 else 0)) :
    z (L-2)=0 ∧ z (L-1)=0 ∧ z L=1 ∧ z (L+1)=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [val _ (by omega) (by omega)]
    simp [show ((L-2)-2)%3≠0 by omega]
  · rw [val _ (by omega) (by omega)]
    simp [show ((L-1)-2)%3≠0 by omega]
  · rw [val _ (by omega) (by omega)]
    simp [show (L-2)%3=0 by omega]
  · rw [val _ (by omega) (by omega)]
    simp [show (L-1)%3≠0 by omega]

set_option maxHeartbeats 500000 in
theorem word_shape
    (f z : Nat → Nat) (m L : Nat) (hm : 0<m) (hL : 8≤L)
    (rem : L%3=1 ∨ L%3=2)
    (z0 : z 0=0) (z1 : z 1=0) (zE : z (L+2)=0) (zF : z (L+3)=0)
    (tag_eq : ∀ j, j<L → z (j+2) = (if f (j+2)=m then 1 else 0))
    (evolve : ∀ j, j≤L+2 → f (j+2) = m-(z j+z (j+1))) :
    Shape f m (L+2+(if L%3=1 then 1 else 0)) := by
  let w (j : Nat) := z (j+2)
  have w0 : w 0=1 := by
    change z (0+2)=1
    rw [tag_eq _ (by omega),evolve _ (by omega),z0,z1]
    simp
  have w1 : w 1=0 := by
    change z (1+2)=0
    have z2 : z 2=1 := w0
    rw [tag_eq _ (by omega),evolve _ (by omega),z1,z2]
    simp [show m-1≠m by omega]
  have step (j : Nat) (hj : j+2<L) :
      w (j+2)=nextTag (w j) (w (j+1)) := by
    change z (j+2+2)=nextTag (w j) (w (j+1))
    rw [tag_eq _ hj, evolve _ (by omega)]
    exact sub_tag m _ _ hm
  have zmod (j : Nat) (hj : 2≤j) (hjl : j<L+2) :
      z j=if (j-2)%3=0 then 1 else 0 := by
    have h := forced_tags w L w0 w1 step (j-2) (by omega)
    simpa only [w,show j-2+2=j by omega,tag] using h
  rcases rem with re | ro
  · obtain ⟨za,zb,zc⟩ := end_even z L hL re zmod
    have F0 : f (L+1)=m := by
      simpa [show L-1+2=L+1 by omega,za,show L-1+1=L by omega,zb]
        using evolve (L-1) (by omega)
    have F1 : f (L+2)=m-1 := by simpa [zb,zc] using evolve L (by omega)
    have F2 : f (L+3)=m-1 := by
      simpa [show L+1+2=L+3 by omega,zc,show L+1+1=L+2 by omega,zE]
        using evolve (L+1) (by omega)
    have F3 : f (L+4)=m := by
      simpa [show L+2+2=L+4 by omega,zE,show L+2+1=L+3 by omega,zF]
        using evolve (L+2) (Nat.le_refl _)
    simpa [Shape,re,show L+2+1-2=L+1 by omega,show L+2+1-1=L+2 by omega,
      show L+2+1=L+3 by omega,show L+3+1=L+4 by omega]
      using And.intro F0 (And.intro F1 (And.intro F2 F3))
  · obtain ⟨za,zb,zc,zd⟩ := end_odd z L hL ro zmod
    have F0 : f L=m := by
      simpa [show L-2+2=L by omega,za,show L-2+1=L-1 by omega,zb]
        using evolve (L-2) (by omega)
    have F1 : f (L+1)=m-1 := by
      simpa [show L-1+2=L+1 by omega,zb,show L-1+1=L by omega,zc]
        using evolve (L-1) (by omega)
    have F2 : f (L+2)=m-1 := by simpa [zc,zd] using evolve L (by omega)
    have F3 : f (L+3)=m := by
      simpa [show L+1+2=L+3 by omega,zd,show L+1+1=L+2 by omega,zE]
        using evolve (L+1) (by omega)
    simpa [Shape,ro,show L+2-2=L by omega,show L+2-1=L+1 by omega,
      show L+2+1=L+3 by omega] using And.intro F0 (And.intro F1 (And.intro F2 F3))

#print axioms A335898DyadicWord.word_shape
end A335898DyadicWord
