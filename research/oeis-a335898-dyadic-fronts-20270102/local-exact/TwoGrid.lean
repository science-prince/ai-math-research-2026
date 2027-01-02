import Init.Omega

/-! Arithmetic kernel check of the three-cell overlap used for dyadic ±2. -/
namespace A335898TwoGrid

def overlap (B C d : Int) : Int := min B (d+C) - max 0 d

private theorem keep_one (r s : Nat) : ∃ j : Nat, j≤2 ∧ j≠r ∧ j≠s := by
  by_cases a : r=0
  · by_cases b : s=1
    · exact ⟨2,by decide,by omega,by omega⟩
    · exact ⟨1,by decide,by omega,by omega⟩
  · by_cases b : s=0
    · by_cases c : r=1
      · exact ⟨2,by decide,by omega,by omega⟩
      · exact ⟨1,by decide,by omega,by omega⟩
    · exact ⟨0,by decide,by omega,by omega⟩

theorem overlap_right {B C d e : Int}
    (hB : 0<B) (he : e=C-B) (eh0 : 0≤e) (eh1 : 64*e≤B)
    (hd0 : 0≤d) (hd1 : 2*d≤B+4*e) :
    2*B≤5*overlap B C d := by
  have q1 : B ≤ d+C := by omega
  unfold overlap
  omega

theorem overlap_left {B C d e : Int}
    (hB : 0<B) (he : e=C-B) (eh0 : 0≤e) (eh1 : 64*e≤B)
    (hd0 : B<2*d) (hd1 : d≤C+2*e) :
    2*B≤5*overlap B C (d-C) := by
  unfold overlap
  omega

private theorem drift (j : Nat) (hj : j≤2) (e : Int) (he : 0≤e) :
    0≤(j:Int)*e ∧ (j:Int)*e≤2*e := by
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with h|h|h <;> subst j <;> simp <;> omega

/-- Match corresponding cells to the right, or the preceding cells to the
left. No choice of the two bad residues can obstruct all three matches. -/
theorem matched_interval
    (B C d e : Int) (hB : 0<B) (eBC : e=C-B)
    (he0 : 0≤e) (he1 : 64*e≤B) (hd0 : 0≤d) (hd1 : d<C)
    (badFirst badSecond : Nat) :
    ∃ j : Nat, j≤2 ∧ j≠badFirst ∧ j≠badSecond ∧
      2*B≤5*overlap B C
        (if 2*d≤B then d+(j:Int)*e else d+(j:Int)*e-C) := by
  obtain ⟨j,hj,h1,h2⟩ := keep_one badFirst badSecond
  have lim := drift j hj e he0
  refine ⟨j,hj,h1,h2,?_⟩
  by_cases h : 2*d≤B
  · simp only [h,if_true]
    exact overlap_right hB eBC he0 he1 (by omega) (by omega)
  · simp only [h,if_false]
    exact overlap_left hB eBC he0 he1 (by omega) (by omega)

#print axioms A335898TwoGrid.matched_interval

end A335898TwoGrid
