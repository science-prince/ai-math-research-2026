import V851FastTapeArithmeticV2

namespace A023393LowTape
open V815A023393PriorOrders V815A023393PriorTrace V815A023393PriorGapCert

def plainEdge (W : Nat → Nat → ℤ) (C : ℤ) (p : List Nat) (i j : Nat) : ℤ :=
  if i=j then 0 else W (p.getD i 0) (p.getD j 0) - (if j < i then C else 0)

private theorem lift_getD (p : List Nat) (i x j : Nat) :
    (p.insertIdx i x).getD (liftInsert i j) 0 = p.getD j 0 := by
  by_cases H : j < i
  · simp only [liftInsert,if_pos H,List.getD_eq_getElem?_getD]
    rw [List.getElem?_insertIdx_of_lt H]
  · simp only [liftInsert,if_neg H,List.getD_eq_getElem?_getD]
    rw [List.getElem?_insertIdx_of_gt (show i < j+1 by omega)]; rfl

private theorem inserted_getD (p : List Nat) (i x : Nat) (h : i ≤ p.length) :
    (p.insertIdx i x).getD i 0=x := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_insertIdx_self,if_pos h,Option.getD_some]

private theorem lift_lt (k i j : Nat) : liftInsert k i < liftInsert k j ↔ i < j := by
  unfold liftInsert
  split <;> split <;> omega

private theorem lift_eq (k i j : Nat) : liftInsert k i = liftInsert k j ↔ i=j := by
  have h₁ := lift_lt k i j
  have h₂ := lift_lt k j i
  omega

private theorem lift_lower (k i : Nat) : liftInsert k i < k ↔ i < k := by
  unfold liftInsert
  split <;> omega

private theorem lift_upper (k i : Nat) : k < liftInsert k i ↔ k ≤ i := by
  unfold liftInsert
  split <;> omega

private theorem lift_ne (k i : Nat) : liftInsert k i ≠ k := by
  unfold liftInsert
  split <;> omega

private theorem lift_bound (p : List Nat) (k x i : Nat) (h : k ≤ p.length) (hi : i < p.length) :
    liftInsert k i < (p.insertIdx k x).length := by
  rw [List.length_insertIdx_of_le_length h]
  unfold liftInsert
  split <;> omega

private theorem direct_keep (W : Nat→Nat→ℤ) (C : ℤ) (p : List Nat) (k x i j : Nat)
    (h : k ≤ p.length) (hi : i < p.length) (hj : j < p.length) :
    directEdge W C (p.insertIdx k x) (p.insertIdx k x).length (liftInsert k i) (liftInsert k j)
    = plainEdge W C p i j := by
  simp only [directEdge,Nat.mod_eq_of_lt (lift_bound p k x i h hi),
     Nat.mod_eq_of_lt (lift_bound p k x j h hj),plainEdge,lift_getD,lift_eq,lift_lt]

private theorem direct_from (W : Nat→Nat→ℤ) (C : ℤ) (p : List Nat) (k x i : Nat)
    (h : k ≤ p.length) (hi : i < p.length) :
    directEdge W C (p.insertIdx k x) (p.insertIdx k x).length k (liftInsert k i)
    = W x (p.getD i 0) - (if i < k then C else 0) := by
  have hk : k < (p.insertIdx k x).length := by
    rw [List.length_insertIdx_of_le_length h]
    omega
  simp only [directEdge,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt (lift_bound p k x i h hi),
    if_neg (Ne.symm (lift_ne k i)),inserted_getD _ _ _ h,lift_getD,lift_lower]

private theorem direct_to (W : Nat→Nat→ℤ) (C : ℤ) (p : List Nat) (k x i : Nat)
    (h : k ≤ p.length) (hi : i < p.length) :
    directEdge W C (p.insertIdx k x) (p.insertIdx k x).length (liftInsert k i) k
    = W (p.getD i 0) x - (if k ≤ i then C else 0) := by
  have hk : k < (p.insertIdx k x).length := by
    rw [List.length_insertIdx_of_le_length h]
    omega
  simp only [directEdge,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt (lift_bound p k x i h hi),
    if_neg (lift_ne k i),inserted_getD _ _ _ h,lift_getD,lift_upper]

def tailEnd (a : Nat) : List Nat → Nat
  | [] => a
  | b::bs => tailEnd b bs

def tailSum (F : Nat→Nat→ℤ) (a : Nat) : List Nat → ℤ
  | [] => 0
  | b::bs => F a b+tailSum F b bs

private theorem tailEnd_lt {a n : Nat} {xs : List Nat} (ha : a < n)
    (H : ∀ x∈xs, x < n) : tailEnd a xs < n := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs IH =>
    exact IH (H x (List.mem_cons_self)) (fun y hy => H y (List.mem_cons_of_mem x hy))

private theorem loop_tail (F G : Nat→Nat→ℤ) (lift : Nat→Nat) (n k a : Nat) (q : List Nat)
    (B : ∀ i j, i < n → j < n → F (lift i) (lift j) = G i j)
    (ha : a < n) (H : ∀ x∈q, x < n) :
    sumLoop F k (lift a) (q.map lift) = tailSum G a q + F (lift (tailEnd a q)) k := by
  induction q generalizing a with
  | nil => simp [sumLoop,tailSum,tailEnd]
  | cons x xs IH =>
    have hx := H x List.mem_cons_self
    simp only [List.map_cons,sumLoop,tailEnd,tailSum]
    rw [B a x ha hx, IH x hx (fun y hy => H y (List.mem_cons_of_mem x hy))]
    ring

structure PreparedTail where
  first : Nat
  last : Nat
  cost : ℤ

/-- The repeated internal path and the two new unsigned weights are evaluated once. -/
def prepareTail (W : Nat→Nat→ℤ) (C : ℤ) (p : List Nat) (x : Nat) : List Nat → Option PreparedTail
  | [] => none
  | a::q =>
    if (a::q).all (fun i => decide (i < p.length)) then
      let z := tailEnd a q
      some ⟨a,z, W x (p.getD a 0) + tailSum (plainEdge W C p) a q + W (p.getD z 0) x⟩
    else none

def tailOK (C : ℤ) (k : Nat) (m : PreparedTail) : Bool :=
  decide (0 < m.cost - (if m.first < k then C else 0) - (if k ≤ m.last then C else 0))

theorem prepared_sound {W : Nat→Nat→ℤ} {C : ℤ} {a x i : Nat} {p q : List Nat}
    {m : PreparedTail} (hi : i ≤ p.length)
    (H : prepareTail W C (a::p) x q = some m) (K : tailOK C (i+1) m = true) :
    localCut W C a p x i q = true := by
  cases q with
  | nil => simp [prepareTail] at H
  | cons j js =>
    by_cases A : (j::js).all (fun i => decide (i < (a::p).length))=true
    · have bound (j' : Nat) (hj' : j' ∈ j::js) : j' < (a::p).length :=
        of_decide_eq_true (List.all_eq_true.mp A j' hj')
      have hj := bound j List.mem_cons_self
      have B (j' : Nat) (hj' : j'∈js) : j' < (a::p).length := bound j' (List.mem_cons_of_mem j hj')
      have ht := tailEnd_lt hj B
      have hI : i+1 ≤ (a::p).length := by simp [hi]
      have M : m = ⟨j,tailEnd j js, W x ((a::p).getD j 0) +
          tailSum (plainEdge W C (a::p)) j js + W ((a::p).getD (tailEnd j js) 0) x⟩ := by
        exact (Option.some.inj (by simpa only [prepareTail,A,if_true] using H)).symm
      have K' : 0 < W x ((a::p).getD j 0) + tailSum (plainEdge W C (a::p)) j js +
          W ((a::p).getD (tailEnd j js) 0) x -
          (if j < i+1 then C else 0) - (if i+1 ≤ tailEnd j js then C else 0) := by
        rw [M] at K
        exact of_decide_eq_true K
      rw [← directLocal_eq]
      unfold directLocal expandPath
      change directCut W C ((a::p).insertIdx (i+1) x)
        ((i+1)::((j::js).map (liftInsert (i+1)))) = true
      have hpos : 0 < ((a::p).insertIdx (i+1) x).length := by
        rw [List.length_insertIdx_of_le_length hI]
        omega
      simp only [directCut,hpos,decide_true,Bool.true_and,decide_eq_true_eq,List.map_cons,sumLoop]
      rw [direct_from W C (a::p) (i+1) x j hI hj,
        loop_tail _ _ _ _ _ _ _ (fun r s R S => direct_keep W C (a::p) (i+1) x r s hI R S) hj B,
        direct_to W C (a::p) (i+1) x (tailEnd j js) hI ht]
      linarith only [K']
    · simp only [prepareTail,if_neg A] at H
      cases H

end A023393LowTape
#print axioms A023393LowTape.prepared_sound

