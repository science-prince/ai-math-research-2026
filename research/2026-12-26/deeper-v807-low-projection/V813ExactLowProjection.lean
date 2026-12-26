import V811FullLowTriangle
import V812BCapRows
namespace A023393LowProjection
open Set
noncomputable section

theorem larger_lt_1850 {m θ : Nat→ℝ} (P : Projection m θ)
    (W : media.Pairwise (fun i j=>θ i≤θ j)) (Z : θ 6=0) (A : 1000≤m 0) :
    m 1<1850 := by
  by_contra! B
  obtain ⟨w,F,H⟩ := observed_seven_word W (fun i=>(P.phases i).1) Z
  rw [←b_cap_word_inventory] at F
  obtain ⟨q,Q,rfl⟩ := List.mem_map.mp F
  by_cases D : m 0≤1200
  · have R : region seamRow3 m := ⟨⟨A,D⟩,⟨B,P.lowHi⟩⟩
    exact program_real_sound P b_cap_ready_3.1 R H (List.all_eq_true.mp b_cap_ready_3.2 q Q)
  · have A' := (smaller_lt_1420 P W Z).le
    have R : region seamRow4 m := ⟨⟨le_of_not_ge D,A'⟩,⟨B,P.lowHi⟩⟩
    exact program_real_sound P b_cap_ready_4.1 R H (List.all_eq_true.mp b_cap_ready_4.2 q Q)

theorem only_two_exact_seams {m θ : Nat→ℝ} (P : Projection m θ)
    (W : media.Pairwise (fun i j=>θ i≤θ j)) (Z : θ 6=0) (A : 1000≤m 0) :
    m 0<1420 ∧ m 1<1850 ∧
      (seamEarly.Pairwise (fun i j=>θ i≤θ j) ∨ seamLate.Pairwise (fun i j=>θ i≤θ j)) := by
  have a := smaller_lt_1420 P W Z
  have b := larger_lt_1850 P W Z A
  refine ⟨a,b,?_⟩
  obtain ⟨w,F,H⟩ := observed_seven_word W (fun i=>(P.phases i).1) Z
  by_cases E : w=seamEarly
  · exact Or.inl (E ▸ H)
  by_cases T : w=seamLate
  · exact Or.inr (T ▸ H)
  exfalso
  have e : w∈sevenWords.filter (fun w=>!admittedSeam w) :=
    List.mem_filter.mpr ⟨F,by simp [admittedSeam,E,T]⟩
  rw [←wrong_word_inventory] at e
  obtain ⟨p,P0,rfl⟩ := List.mem_map.mp e
  by_cases v : m 1≤1550
  · have C : region seamRow0 m :=
      ⟨⟨smaller_ge_1263_when_larger_le_1550 P v,a.le⟩,⟨larger_ge_1414 P,v⟩⟩
    exact program_real_sound P ruling_out_seam_0.1 C H (List.all_eq_true.mp ruling_out_seam_0.2 p P0)
  by_cases y : m 1≤1700
  · have C : region seamRow1 m := ⟨⟨A,a.le⟩,⟨le_of_not_ge v,y⟩⟩
    exact broad_b_sound (by decide +kernel) P ruling_out_seam_1.1 C H
      (List.all_eq_true.mp ruling_out_seam_1.2 p P0)
  · have C : region seamRow2 m := ⟨⟨A,a.le⟩,⟨le_of_not_ge y,b.le⟩⟩
    exact broad_b_sound (by decide +kernel) P ruling_out_seam_2.1 C H
      (List.all_eq_true.mp ruling_out_seam_2.2 p P0)

end
end A023393LowProjection
#print axioms A023393LowProjection.larger_lt_1850
#print axioms A023393LowProjection.only_two_exact_seams
