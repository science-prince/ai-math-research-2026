import Lean

namespace CrossCoordinate

universe u
variable {I : Type u}

def EdgeOrder (P : I → I → Prop) (x : I → Nat) : Prop :=
  ∀ ⦃i j⦄, P i j → x i ≤ x j

def Compare (E : I → I → Prop) (x y : I → Nat) : Prop :=
  ∀ ⦃i j⦄, E i j → x i < y j

def Close (P E : I → I → Prop) (i j : I) : Prop :=
  ∃ a b, P i a ∧ E a b ∧ P b j

def LeftClosed (P F : I → I → Prop) : Prop :=
  ∀ ⦃i a j⦄, P i a → F a j → F i j

def RightClosed (P F : I → I → Prop) : Prop :=
  ∀ ⦃i b j⦄, F i b → P b j → F i j

def Factors (F : I → I → Prop) : Prop :=
  ∀ ⦃i j⦄, F i j → ∃ k, F i k ∧ F k j

def AllTrans (P F : I → I → Prop) : Prop :=
  ∀ x y z : I → Nat, EdgeOrder P x → EdgeOrder P y → EdgeOrder P z →
    Compare F x y → Compare F y z → Compare F x z

def Test5Trans (P F : I → I → Prop) : Prop :=
  ∀ x y z : I → Nat, (∀ i, x i < 5 ∧ y i < 5 ∧ z i < 5) →
    EdgeOrder P x → EdgeOrder P y → EdgeOrder P z →
    Compare F x y → Compare F y z → Compare F x z

def AllIrrefl (P F : I → I → Prop) : Prop :=
  ∀ x : I → Nat, EdgeOrder P x → ¬Compare F x x

theorem close_left (P E : I → I → Prop) (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k) :
    LeftClosed P (Close P E) := by
  intro i a j h h'
  rcases h' with ⟨c,d,hac,hcd,hdj⟩
  exact ⟨c,d,ht h hac,hcd,hdj⟩

theorem close_right (P E : I → I → Prop) (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k) :
    RightClosed P (Close P E) := by
  intro i b j h' h
  rcases h' with ⟨c,d,hic,hcd,hdb⟩
  exact ⟨c,d,hic,hcd,ht hdb h⟩

theorem compare_close (P E : I → I → Prop) (hr : ∀ i, P i i) {x y : I → Nat}
    (hx : EdgeOrder P x) (hy : EdgeOrder P y) :
    Compare E x y ↔ Compare (Close P E) x y := by
  constructor
  · intro h i j hf
    rcases hf with ⟨a,b,hia,hab,hbj⟩
    exact Nat.lt_of_le_of_lt (hx hia) (Nat.lt_of_lt_of_le (h hab) (hy hbj))
  · intro h i j he
    exact h ⟨i,j,hr i,he,hr j⟩

theorem factors_trans (P F : I → I → Prop) (hf : Factors F) : AllTrans P F := by
  intro x y z _ _ _ hxy hyz i j hij
  rcases hf hij with ⟨k,hik,hkj⟩
  exact Nat.lt_trans (hxy hik) (hyz hkj)

theorem five_level_witness (P F : I → I → Prop)
    (hr : ∀ i, P i i) (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k)
    (hL : LeftClosed P F) (hR : RightClosed P F)
    {a b : I} (hab : F a b) (hgap : ¬∃ k, F a k ∧ F k b) :
    ∃ x y z : I → Nat, (∀ i, x i < 5 ∧ y i < 5 ∧ z i < 5) ∧
      EdgeOrder P x ∧ EdgeOrder P y ∧ EdgeOrder P z ∧
      Compare F x y ∧ Compare F y z ∧ ¬Compare F x z := by
  classical
  let x : I → Nat := fun i => if P a i then 2 else 0
  let y : I → Nat := fun i => if F a i then 3 else 1
  let z : I → Nat := fun i => if P i b then 2 else 4
  refine ⟨x,y,z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [x,y,z]
    split <;> split <;> split <;> decide
  · intro i j hij
    by_cases hi : P a i
    · simp [x,hi,ht hi hij]
    · simp [x,hi]
  · intro i j hij
    by_cases hi : F a i
    · simp [y,hi,hR hi hij]
    · simp only [y,if_neg hi]
      split <;> decide
  · intro i j hij
    by_cases hj : P j b
    · simp [z,hj,ht hij hj]
    · simp only [z,if_neg hj]
      split <;> decide
  · intro i j hij
    by_cases hi : P a i
    · simp [x,y,hi,hL hi hij]
    · simp only [x,y,if_neg hi]
      split <;> decide
  · intro i j hij
    by_cases hj : P j b
    · have hna : ¬F a i := fun hai => hgap ⟨i,hai,hR hij hj⟩
      simp [y,z,hj,hna]
    · simp only [y,z,if_neg hj]
      split <;> decide
  · intro hxz
    have hf := hxz hab
    simp [x,z,hr a,hr b] at hf

theorem test5_factors (P F : I → I → Prop)
    (hr : ∀ i, P i i) (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k)
    (hL : LeftClosed P F) (hR : RightClosed P F) (h : Test5Trans P F) :
    Factors F := by
  classical
  intro a b hab
  apply Classical.byContradiction
  intro hgap
  rcases five_level_witness P F hr ht hL hR hab hgap with ⟨x,y,z,hb,hx,hy,hz,hxy,hyz,hn⟩
  exact hn (h x y z hb hx hy hz hxy hyz)

theorem trans_iff_factors (P E : I → I → Prop)
    (hr : ∀ i, P i i) (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k) :
    AllTrans P E ↔ Factors (Close P E) := by
  constructor
  · intro h
    apply test5_factors P (Close P E) hr ht (close_left P E ht) (close_right P E ht)
    intro x y z _ hx hy hz hxy hyz
    exact (compare_close P E hr hx hz).mp
      (h x y z hx hy hz ((compare_close P E hr hx hy).mpr hxy) ((compare_close P E hr hy hz).mpr hyz))
  · intro hf x y z hx hy hz hxy hyz
    exact (compare_close P E hr hx hz).mpr
      (factors_trans P (Close P E) hf x y z hx hy hz
        ((compare_close P E hr hx hy).mp hxy) ((compare_close P E hr hy hz).mp hyz))

theorem test5_equiv_all (P E : I → I → Prop)
    (hr : ∀ i, P i i) (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k) :
    Test5Trans P E ↔ AllTrans P E := by
  constructor
  · intro h
    apply (trans_iff_factors P E hr ht).mpr
    apply test5_factors P (Close P E) hr ht (close_left P E ht) (close_right P E ht)
    intro x y z hb hx hy hz hxy hyz
    exact (compare_close P E hr hx hz).mp
      (h x y z hb hx hy hz ((compare_close P E hr hx hy).mpr hxy) ((compare_close P E hr hy hz).mpr hyz))
  · intro h x y z _ hx hy hz hxy hyz
    exact h x y z hx hy hz hxy hyz

theorem factors_no_self (F : I → I → Prop) (hf : Factors F)
    {x : I → Nat} (hx : Compare F x x) : ¬∃ i j, F i j := by
  have descend : ∀ d : Nat, ∀ i j, F i j → x j - x i = d → False := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hij hd
      rcases hf hij with ⟨k,hik,hkj⟩
      have hxi := hx hik
      have hxj := hx hkj
      exact ih (x k - x i) (by omega) i k hik rfl
  rintro ⟨i,j,hij⟩
  exact descend (x j - x i) i j hij rfl

theorem strict_order_iff (P E : I → I → Prop)
    (hr : ∀ i, P i i) (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k) :
    (AllTrans P E ∧ AllIrrefl P E) ↔ (Factors (Close P E) ∧ ∃ i j, E i j) := by
  constructor
  · rintro ⟨hT,hI⟩
    refine ⟨(trans_iff_factors P E hr ht).mp hT,?_⟩
    classical
    apply Classical.byContradiction
    intro h
    have hz : EdgeOrder P (fun _ => 0) := by
      unfold EdgeOrder
      intros
      exact Nat.le_refl 0
    apply hI (fun _ => 0) hz
    intro i j hij
    exact False.elim (h ⟨i,j,hij⟩)
  · rintro ⟨hf,i,j,hij⟩
    refine ⟨(trans_iff_factors P E hr ht).mpr hf,?_⟩
    intro x hx h
    exact factors_no_self (Close P E) hf ((compare_close P E hr hx hx).mp h)
      ⟨i,j,i,j,hr i,hij,hr j⟩

theorem missing_edge_separates (P F : I → I → Prop) (hr : ∀ i, P i i)
    (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k)
    (hl : LeftClosed P F) (hR : RightClosed P F) {a b : I} (h : ¬ F a b) :
    ∃ x y : I → Nat, EdgeOrder P x ∧ EdgeOrder P y ∧ Compare F x y ∧ ¬ x a < y b := by
  classical
  let x : I → Nat := fun i => if P a i then 1 else 0
  let y : I → Nat := fun j => if P j b then 1 else 2
  refine ⟨x,y,?_,?_,?_,?_⟩
  · intro i j hij
    by_cases hi : P a i
    · simp [x,hi,ht hi hij]
    · simp [x,hi]
  · intro i j hij
    by_cases hj : P j b
    · simp [y,hj,ht hij hj]
    · simp only [y,if_neg hj]
      split <;> decide
  · intro i j hij
    by_cases hi : P a i <;> by_cases hj : P j b
    · exact False.elim (h (hR (hl hi hij) hj))
    · simp [x,y,hi,hj]
    · simp [x,y,hi,hj]
    · simp [x,y,hi,hj]
  · simp [x,y,hr a,hr b]

theorem distinct_saturations_distinct (P E F : I → I → Prop) (hr : ∀ i, P i i)
    (ht : ∀ ⦃i j k⦄, P i j → P j k → P i k)
    (h : ∀ x y : I → Nat, EdgeOrder P x → EdgeOrder P y → (Compare E x y ↔ Compare F x y)) :
    ∀ a b, Close P E a b ↔ Close P F a b := by
  intro a b
  constructor
  · intro he
    classical
    apply Classical.byContradiction
    intro hF
    rcases missing_edge_separates P (Close P F) hr ht (close_left P F ht) (close_right P F ht) hF
      with ⟨x,y,hx,hy,hxy,hno⟩
    apply hno
    exact (compare_close P E hr hx hy).mp
      ((h x y hx hy).mpr ((compare_close P F hr hx hy).mpr hxy)) he
  · intro hf
    classical
    apply Classical.byContradiction
    intro hE
    rcases missing_edge_separates P (Close P E) hr ht (close_left P E ht) (close_right P E ht) hE
      with ⟨x,y,hx,hy,hxy,hno⟩
    apply hno
    exact (compare_close P F hr hx hy).mp
      ((h x y hx hy).mp ((compare_close P E hr hx hy).mpr hxy)) hf

abbrev FiveSharp (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨
  (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 2) ∨ (i = 0 ∧ j = 3)

theorem sharp_enough_four (x y z : Fin 4 → Nat) (hz : ∀ i, z i < 4)
    (hxy : Compare FiveSharp x y) (hyz : Compare FiveSharp y z) :
    Compare FiveSharp x z := by
  have h01xy : x 0 < y 1 := hxy (by decide : FiveSharp 0 1)
  have h11xy : x 1 < y 1 := hxy (by decide : FiveSharp 1 1)
  have h22xy : x 2 < y 2 := hxy (by decide : FiveSharp 2 2)
  have h11yz : y 1 < z 1 := hyz (by decide : FiveSharp 1 1)
  have h23yz : y 2 < z 3 := hyz (by decide : FiveSharp 2 3)
  have h22yz : y 2 < z 2 := hyz (by decide : FiveSharp 2 2)
  have h := hz 1
  intro i j hij
  unfold FiveSharp at hij
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem sharp_five_failure :
    ∃ x y z : Fin 4 → Nat, (∀ i, x i < 5 ∧ y i < 5 ∧ z i < 5) ∧
      Compare FiveSharp x y ∧ Compare FiveSharp y z ∧ ¬Compare FiveSharp x z := by
  refine ⟨fun i => if i=0 then 2 else 0,
          fun i => if i=1 ∨ i=3 then 3 else 1,
          fun i => if i=3 then 2 else 4, ?_, ?_, ?_, ?_⟩
  · decide
  · unfold Compare; decide
  · unfold Compare; decide
  · intro h
    have h0 := h (by decide : FiveSharp 0 3)
    simp at h0

#print axioms close_left
#print axioms close_right
#print axioms compare_close
#print axioms factors_trans
#print axioms five_level_witness
#print axioms test5_factors
#print axioms trans_iff_factors
#print axioms test5_equiv_all
#print axioms factors_no_self
#print axioms strict_order_iff
#print axioms missing_edge_separates
#print axioms distinct_saturations_distinct
#print axioms sharp_enough_four
#print axioms sharp_five_failure

theorem closed_close (P F : I → I → Prop) (hr : ∀ i, P i i)
    (hL : LeftClosed P F) (hR : RightClosed P F) (a b : I) :
    Close P F a b ↔ F a b := by
  constructor
  · rintro ⟨i,j,hai,hij,hjb⟩
    exact hR (hL hai hij) hjb
  · intro h
    exact ⟨a,b,hr a,h,hr b⟩

def CutRel {n : Nat} (f : Fin (n+1) → Fin (n+1)) (i j : Fin n) : Prop :=
  (f i.castSucc).val ≤ j.val

def SortedIndex {n : Nat} (i j : Fin n) : Prop := i.val ≤ j.val

theorem cut_is_closed {n : Nat} (f : Fin (n+1) → Fin (n+1))
    (hm : ∀ i j, i.val ≤ j.val → (f i).val ≤ (f j).val) :
    LeftClosed SortedIndex (CutRel f) ∧ RightClosed SortedIndex (CutRel f) := by
  constructor
  · intro i a j hia haj
    exact Nat.le_trans (hm i.castSucc a.castSucc hia) haj
  · intro i b j hib hbj
    exact Nat.le_trans hib hbj

theorem cut_factors_iff {n : Nat} (f : Fin (n+1) → Fin (n+1))
    (hf : f (Fin.last n) = Fin.last n)
    (hm : ∀ i j, i.val ≤ j.val → (f i).val ≤ (f j).val) :
    Factors (CutRel f) ↔ ∀ i : Fin (n+1), (f (f i)).val ≤ (f i).val := by
  constructor
  · intro h i
    by_cases hi : i.val < n
    · by_cases hfi : (f i).val < n
      · let j : Fin n := ⟨(f i).val,hfi⟩
        let a : Fin n := ⟨i.val,hi⟩
        have ha : a.castSucc = i := Fin.ext rfl
        have hj : j.castSucc = f i := Fin.ext rfl
        have hE : CutRel f a j := by
          unfold CutRel
          rw [ha]
          exact Nat.le_refl _
        rcases h hE with ⟨k,hak,hkj⟩
        have h1 : (f i).val ≤ k.castSucc.val := by
          change (f a.castSucc).val ≤ k.val at hak
          rw [ha] at hak
          exact hak
        have h2 : (f k.castSucc).val ≤ (f i).val := hkj
        exact Nat.le_trans (hm (f i) k.castSucc h1) h2
      · have he : f i = Fin.last n := Fin.ext (by change (f i).val = n; have := (f i).isLt; omega)
        rw [he,hf]
        exact Nat.le_refl _
    · have he : i = Fin.last n := Fin.ext (by change i.val = n; have := i.isLt; omega)
      rw [he,hf,hf]
      exact Nat.le_refl _
  · intro h i j hij
    unfold CutRel at hij
    have hfval : (f i.castSucc).val < n := Nat.lt_of_le_of_lt hij j.isLt
    let k : Fin n := ⟨(f i.castSucc).val,hfval⟩
    have hk : k.castSucc = f i.castSucc := Fin.ext rfl
    refine ⟨k,Nat.le_refl _,?_⟩
    unfold CutRel
    rw [hk]
    exact Nat.le_trans (h i.castSucc) hij

theorem cut_trans_iff {n : Nat} (f : Fin (n+1) → Fin (n+1))
    (hf : f (Fin.last n) = Fin.last n)
    (hm : ∀ i j, i.val ≤ j.val → (f i).val ≤ (f j).val) :
    AllTrans SortedIndex (CutRel f) ↔ ∀ i : Fin (n+1), (f (f i)).val ≤ (f i).val := by
  have hr : ∀ i : Fin n, SortedIndex i i := fun i => Nat.le_refl i.val
  have ht : ∀ ⦃i j k : Fin n⦄, SortedIndex i j → SortedIndex j k → SortedIndex i k :=
    fun _ _ _ => Nat.le_trans
  have hcls := cut_is_closed f hm
  rw [trans_iff_factors SortedIndex (CutRel f) hr ht, ← cut_factors_iff f hf hm]
  constructor
  · intro h i j hij
    have hi := (closed_close SortedIndex (CutRel f) hr hcls.1 hcls.2 i j).mpr hij
    rcases h hi with ⟨k,hik,hkj⟩
    exact ⟨k,(closed_close SortedIndex (CutRel f) hr hcls.1 hcls.2 i k).mp hik,
      (closed_close SortedIndex (CutRel f) hr hcls.1 hcls.2 k j).mp hkj⟩
  · intro h i j hij
    have hi := (closed_close SortedIndex (CutRel f) hr hcls.1 hcls.2 i j).mp hij
    rcases h hi with ⟨k,hik,hkj⟩
    exact ⟨k,(closed_close SortedIndex (CutRel f) hr hcls.1 hcls.2 i k).mpr hik,
      (closed_close SortedIndex (CutRel f) hr hcls.1 hcls.2 k j).mpr hkj⟩

#print axioms closed_close
#print axioms cut_is_closed
#print axioms cut_factors_iff
#print axioms cut_trans_iff

theorem nat_least {p : Nat → Prop} (h : ∃ m, p m) :
    ∃ m, p m ∧ ∀ n, p n → m ≤ n := by
  classical
  rcases h with ⟨m,hm⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlow : ∃ n, n < m ∧ p n
    · rcases hlow with ⟨n,hn,hpn⟩
      exact ih n hn hpn
    · refine ⟨m,hm,?_⟩
      intro n hn
      by_cases hnm : n < m
      · exact False.elim (hlow ⟨n,hnm,hn⟩)
      · omega

theorem sorted_suffix_representation {n : Nat} (F : Fin n → Fin n → Prop)
    (hL : LeftClosed SortedIndex F) (hR : RightClosed SortedIndex F) :
    ∃ f : Fin (n+1) → Fin (n+1), f (Fin.last n) = Fin.last n ∧
      (∀ i j, i.val ≤ j.val → (f i).val ≤ (f j).val) ∧
      ∀ i j, F i j ↔ CutRel f i j := by
  classical
  let row (i : Fin n) (v : Nat) := v = n ∨ ∃ j : Fin n, j.val = v ∧ F i j
  have least (i : Fin n) : ∃ m, row i m ∧ ∀ v, row i v → m ≤ v :=
    nat_least ⟨n,Or.inl rfl⟩
  let g (i : Fin n) : Nat := Classical.choose (least i)
  have gp (i : Fin n) : row i (g i) := (Classical.choose_spec (least i)).1
  have gle (i : Fin n) {v : Nat} (h : row i v) : g i ≤ v :=
    (Classical.choose_spec (least i)).2 v h
  have gn (i : Fin n) : g i ≤ n := gle i (Or.inl rfl)
  let f (i : Fin (n+1)) : Fin (n+1) :=
    if hi : i.val < n then ⟨g (i.castLT hi), Nat.lt_succ_of_le (gn (i.castLT hi))⟩
    else Fin.last n
  have fs (i : Fin n) : (f i.castSucc).val = g i := by
    simp [f,i.isLt]
  refine ⟨f,?_,?_,?_⟩
  · simp [f,Fin.last]
  · intro i j hij
    by_cases hj : j.val < n
    · have hi : i.val < n := Nat.lt_of_le_of_lt hij hj
      have ii : (i.castLT hi : Fin n).castSucc = i := Fin.ext rfl
      have jj : (j.castLT hj : Fin n).castSucc = j := Fin.ext rfl
      rw [← ii,← jj,fs,fs]
      rcases gp (j.castLT hj) with he | ⟨k,hk,hF⟩
      · rw [he]
        exact gn _
      · apply gle
        right
        have hIJ : SortedIndex (i.castLT hi : Fin n) (j.castLT hj : Fin n) := hij
        exact ⟨k,hk,hL hIJ hF⟩
    · have hfn : f j = Fin.last n := dif_neg hj
      rw [hfn]
      exact Nat.le_of_lt_succ (f i).isLt
  · intro i j
    unfold CutRel
    rw [fs]
    constructor
    · intro h
      exact gle i (Or.inr ⟨j,rfl,h⟩)
    · intro h
      rcases gp i with he | ⟨k,hk,hF⟩
      · have hj := j.isLt
        omega
      · have hkj : SortedIndex k j := by unfold SortedIndex; omega
        exact hR hF hkj

theorem cut_injective {n : Nat} (f g : Fin (n+1) → Fin (n+1))
    (hf : f (Fin.last n) = Fin.last n) (hg : g (Fin.last n) = Fin.last n)
    (h : ∀ i j, CutRel f i j ↔ CutRel g i j) : f = g := by
  funext i
  apply Fin.ext
  by_cases hi : i.val < n
  · let ii : Fin n := ⟨i.val,hi⟩
    have he : ii.castSucc = i := Fin.ext rfl
    have le1 : (f i).val ≤ (g i).val := by
      by_cases hg' : (g i).val < n
      · let j : Fin n := ⟨(g i).val,hg'⟩
        have hj : CutRel g ii j := by unfold CutRel; rw [he]; exact Nat.le_refl _
        have hk := (h ii j).mpr hj
        unfold CutRel at hk
        rwa [he] at hk
      · have := (f i).isLt; have := (g i).isLt; omega
    have le2 : (g i).val ≤ (f i).val := by
      by_cases hf' : (f i).val < n
      · let j : Fin n := ⟨(f i).val,hf'⟩
        have hj : CutRel f ii j := by unfold CutRel; rw [he]; exact Nat.le_refl _
        have hk := (h ii j).mp hj
        unfold CutRel at hk
        rwa [he] at hk
      · have := (f i).isLt; have := (g i).isLt; omega
    omega
  · have he : i = Fin.last n := Fin.ext (by change i.val = n; have := i.isLt; omega)
    rw [he,hf,hg]

theorem cut_image_test {n : Nat} (f : Fin (n+1) → Fin (n+1)) :
    (∀ i : Fin (n+1), (f (f i)).val ≤ (f i).val) ↔
    (∀ j, (∃ i, f i = j) → (f j).val ≤ j.val) := by
  constructor
  · rintro h j ⟨i,rfl⟩
    exact h i
  · intro h i
    exact h (f i) ⟨i,rfl⟩

#print axioms nat_least
#print axioms sorted_suffix_representation
#print axioms cut_injective
#print axioms cut_image_test

end CrossCoordinate
