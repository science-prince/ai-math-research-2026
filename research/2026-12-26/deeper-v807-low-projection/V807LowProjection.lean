import V803CoarseRefinement

namespace A023393LowProjection
open Set A023393CoarseFlat A023393CoarseCycles A023393RealCirculation
open A023393LiteralChartOrders A023393LiteralRealGateBridge
open A023393SignedClosureFixture (scale scale_add)

noncomputable section

def media : List Nat := [2,3,4,5]

def oneInsert (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys)::(oneInsert x ys).map (y::·)

noncomputable def realInsert (θ : Nat→ℝ) (x : Nat) : List Nat→List Nat
  | [] => [x]
  | y::ys =>
    if θ x ≤ θ y then x::y::ys else y::realInsert θ x ys

theorem real_insert_member (θ : Nat→ℝ) (x : Nat) (ys : List Nat) :
    realInsert θ x ys∈oneInsert x ys := by
  induction ys with
  | nil => simp [realInsert,oneInsert]
  | cons y ys ih =>
    unfold realInsert oneInsert
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=(y::·)) ih)

theorem real_insert_membership {θ : Nat→ℝ} {x z : Nat} {ys : List Nat}
    (H : z∈realInsert θ x ys) : z=x ∨ z∈ys := by
  induction ys with
  | nil => exact Or.inl (List.mem_singleton.mp H)
  | cons y ys ih =>
    unfold realInsert at H
    split at H
    · exact List.mem_cons.mp H
    · rcases List.mem_cons.mp H with eq | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
      · rcases ih h with eq | h'
        · exact Or.inl eq
        · exact Or.inr (List.mem_cons_of_mem _ h')

theorem real_insert_sorted {θ : Nat→ℝ} {x : Nat} {ys : List Nat}
    (W : ys.Pairwise (fun i j=>θ i≤θ j)) : (realInsert θ x ys).Pairwise (fun i j=>θ i≤θ j) := by
  induction ys with
  | nil => simp [realInsert]
  | cons y ys ih =>
    have Z := List.pairwise_cons.mp W
    unfold realInsert
    split
    next h => exact List.pairwise_cons.mpr ⟨fun i I => by
      rcases List.mem_cons.mp I with rfl | I
      · exact h
      · exact h.trans (Z.1 i I), W⟩
    next h =>
      refine List.pairwise_cons.mpr ⟨?_,ih Z.2⟩
      intro i I
      rcases real_insert_membership I with rfl | I
      · exact le_of_not_ge h
      · exact Z.1 i I

def sevenWords : List (List Nat) :=
  ((oneInsert 0 media).flatMap (oneInsert 1)).map (6::·)

theorem observed_seven_word {θ : Nat→ℝ}
    (W : media.Pairwise (fun i j=>θ i≤θ j)) (T : ∀ i,0≤θ i) (H : θ 6=0) :
    ∃ w∈sevenWords,w.Pairwise (fun i j=>θ i≤θ j) := by
  let u := realInsert θ 0 media
  let v := realInsert θ 1 u
  have A := real_insert_member θ 0 media
  have B := real_insert_member θ 1 u
  have E : v ∈ (oneInsert 0 media).flatMap (oneInsert 1) := List.mem_flatMap.mpr ⟨u,A,B⟩
  have V := real_insert_sorted (x:=1) (real_insert_sorted (x:=0) W)
  refine ⟨6::v,List.mem_map_of_mem (f:=(6::·)) E,List.pairwise_cons.mpr ⟨?_,V⟩⟩
  intro i _
  rw [H]
  exact T i

theorem word_count : sevenWords.length=30 := by decide +kernel

structure Projection (m θ : Nat→ℝ) : Prop where
  positive : ∀ i,0<m i
  phases : ∀ i,θ i∈Icc 0 Real.pi
  lowOrder : m 0≤m 1
  lowHi : m 1≤1960
  medial : ∀ (i : Nat), 2 ≤ i → i < 6 → m i∈Icc 2000 3195
  highOrder : ∀ (i : Nat), 2 ≤ i → i < 6 → m i≤m 6
  highHi : m 6≤3796
  sep : ∀ i j,i<7 → j<7 → i≠j → A023393RealCirculation.sep (radius m i) (radius m j) (θ j-θ i)

theorem angle_symm (x y : ℝ) : angle x y=angle y x := by
  have E : A023393RealCirculation.cap x y=A023393RealCirculation.cap y x := by
    unfold A023393RealCirculation.cap
    congr 1 <;> ring
  simp only [angle,E]

theorem scaled_angle {m : Nat→ℝ} {a b : Nat} {G : Bound}
    (M : m a∈Icc (G.lower:ℝ) (G.upper:ℝ)) (O : m a≤m b) (U : m b≤(G.partner:ℝ))
    (H : boundOK G=true) : (G.ticks:ℝ)*oneTick≤angle (radius m a) (radius m b) := by
  exact actual_flat_bound H ⟨div_le_div_of_nonneg_right M.1 (by norm_num), div_le_div_of_nonneg_right M.2 (by norm_num)⟩
    (div_le_div_of_nonneg_right O (by norm_num)) (div_le_div_of_nonneg_right U (by norm_num))

private theorem middle_gate : boundOK ⟨2000,3195,3195,202660⟩=true := by decide +kernel

theorem medium_lower {m θ : Nat→ℝ} (p : Projection m θ) {i j : Nat}
    (I : 2 ≤ i ∧ i < 6) (J : 2 ≤ j ∧ j < 6) : 202660*oneTick≤angle (radius m i) (radius m j) := by
  have pI := p.medial i I.1 I.2
  have pJ := p.medial j J.1 J.2
  rcases le_total (m i) (m j) with h | h
  · exact scaled_angle pI h pJ.2 middle_gate
  · rw [angle_symm]
    exact scaled_angle pJ h pI.2 middle_gate

structure TickEdge where
  a : Arc Nat
  k : Nat

def tickStep (e : TickEdge) : Int := Int.ofNat e.k-if e.a.wrap then 1000000 else 0

def hop (u : Nat) : List TickEdge→Option Nat
  | [] => some u
  | e::es => if e.a.src=u then hop e.a.dst es else none

def ticks : List TickEdge→Int
  | [] => 0
  | e::es => tickStep e+ticks es

def orderedEdge (w : List Nat) (e : TickEdge) : Bool :=
  decide (e.a.src<7 ∧ e.a.dst<7 ∧ e.a.src≠e.a.dst) &&
  (if e.a.wrap then before e.a.dst e.a.src w else before e.a.src e.a.dst w)

def closes (w : List Nat) (u : Nat) (es : List TickEdge) : Bool :=
  decide (hop u es=some u ∧ 0<ticks es) && es.all (orderedEdge w)

private theorem step_eq (e : TickEdge) :
    scale oneTick (tickStep e)=gapCost e.a ((e.k:ℝ)*oneTick) := by
  cases h:e.a.wrap
  · simp [scale,tickStep,gapCost,h]
  · have E : ((1000000:Int):ℝ)*oneTick=Real.pi := oneTurn
    simp only [scale,tickStep,gapCost,h,if_true,Int.cast_sub]
    rw [sub_mul,E,show ((Int.ofNat e.k:Int):ℝ)=(e.k:ℝ) from Int.cast_natCast _]

theorem linear_trace {m θ : Nat→ℝ} (P : Projection m θ) {w : List Nat}
    (W : w.Pairwise (fun a b=>θ a≤θ b)) {es : List TickEdge} {u v : Nat}
    (H : hop u es=some v) (O : es.all (orderedEdge w)=true)
    (L : ∀ e∈es,(e.k:ℝ)*oneTick≤angle (radius m e.a.src) (radius m e.a.dst)) :
    scale oneTick (ticks es)≤θ v-θ u := by
  induction es generalizing u with
  | nil =>
    have h : u=v := Option.some.inj H
    subst v
    simp [ticks,scale]
  | cons e es ih =>
    change (if e.a.src=u then hop e.a.dst es else none)=some v at H
    split at H
    next h =>
      subst u
      rw [List.all_cons] at O
      have U := Bool.and_eq_true_iff.mp O
      have F := Bool.and_eq_true_iff.mp U.1
      obtain ⟨i,j,k⟩ : e.a.src<7 ∧ e.a.dst<7 ∧ e.a.src≠e.a.dst := of_decide_eq_true F.1
      have z : if e.a.wrap then θ e.a.dst≤θ e.a.src else θ e.a.src≤θ e.a.dst := by
        cases K:e.a.wrap
        · exact before_sound (by simpa only [K, Bool.false_eq_true,if_false] using F.2) W
        · exact before_sound (by simpa only [K,if_true] using F.2) W
      have pp (i : Nat) : 0<radius m i := div_pos (P.positive i) (by norm_num)
      have C := gap_cost_le (pp _) (pp _) (P.phases _) (P.phases _) z (P.sep _ _ i j k) (L e List.mem_cons_self)
      have rest := ih H U.2 (fun q hq=>L q (List.mem_cons_of_mem _ hq))
      rw [ticks,scale_add,step_eq]
      linarith only [C,rest]
    next => contradiction

theorem positive_cycle_absurd {m θ : Nat→ℝ} (P : Projection m θ) {w : List Nat}
    (W : w.Pairwise (fun a b=>θ a≤θ b)) {es : List TickEdge} {u : Nat}
    (H : closes w u es=true)
    (L : ∀ e∈es,(e.k:ℝ)*oneTick≤angle (radius m e.a.src) (radius m e.a.dst)) : False := by
  have Q := Bool.and_eq_true_iff.mp H
  obtain ⟨C,D⟩ : hop u es=some u ∧ 0<ticks es := of_decide_eq_true Q.1
  have E := linear_trace P W C Q.2 L
  have Z : 0<scale oneTick (ticks es) := mul_pos (by exact_mod_cast D) oneTick_pos
  linarith only [E,Z]

end
end A023393LowProjection
#print axioms A023393LowProjection.observed_seven_word
#print axioms A023393LowProjection.medium_lower
#print axioms A023393LowProjection.positive_cycle_absurd
#print axioms A023393LowProjection.word_count
