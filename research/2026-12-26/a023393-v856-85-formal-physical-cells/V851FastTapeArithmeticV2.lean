import V845TapeSplitJoin

namespace A023393LowTape
open V815A023393PriorOrders V815A023393PriorTrace V815A023393PriorGapCert V815A023393PriorCycles

def directEdge (W : Nat → Nat → ℤ) (C : ℤ) (p : List Nat) (n i j : Nat) : ℤ :=
  let a := i % n
  let b := j % n
  if a = b then 0 else W (p.getD a 0) (p.getD b 0) - (if b < a then C else 0)

private theorem directEdge_eq (W : Nat → Nat → ℤ) (C : ℤ) (p : List Nat)
    (h : 0 < p.length) (i j : Nat) :
    directEdge W C p p.length i j =
      orderedW W C p ⟨i%p.length,Nat.mod_lt _ h⟩ ⟨j%p.length,Nat.mod_lt _ h⟩ := by
  have G (a : Nat) : p.getD (a%p.length) 0 = p.get ⟨a%p.length,Nat.mod_lt _ h⟩ :=
    (List.getElem_eq_getD (h:=Nat.mod_lt _ h) 0).symm
  simp only [directEdge,orderedW,G]

def sumLoop (F : Nat → Nat → ℤ) (a b : Nat) : List Nat → ℤ
  | [] => F b a
  | x::xs => F b x + sumLoop F a x xs

private theorem sumLoop_eq {α : Type} (W : α→α→ℤ) (F : Nat→Nat→ℤ) (f : Nat→α)
    (H : ∀ i j, F i j = W (f i) (f j)) (a b : Nat) (ks : List Nat) :
    sumLoop F a b ks = walkCost W (f b) (ks.map f ++ [f a]) := by
  induction ks generalizing b with
  | nil => simp [sumLoop,walkCost,H]
  | cons x xs ih => simp only [sumLoop,H,List.map_cons,List.cons_append,walkCost,← ih]

def directCut (W : Nat→Nat→ℤ) (C : ℤ) (p : List Nat) : List Nat → Bool
  | [] => false
  | a::ks => 0 < p.length && decide (0 < sumLoop (directEdge W C p p.length) a a ks)

theorem directCut_eq (W : Nat→Nat→ℤ) (C : ℤ) (p ks : List Nat) :
    directCut W C p ks = cutOK W C p ks := by
  cases ks with
  | nil => rfl
  | cons a cs =>
    by_cases h : 0<p.length
    · simp only [directCut,cutOK,h,dif_pos,decide_true,Bool.true_and]
      rw [sumLoop_eq (orderedW W C p) (directEdge W C p p.length)
        (fun i => (⟨i%p.length,Nat.mod_lt _ h⟩ : Fin p.length)) (directEdge_eq W C p h)]
    · simp [directCut,cutOK,h]

def directLocal (W : Nat→Nat→ℤ) (C : ℤ) (a : Nat) (p : List Nat)
    (x i : Nat) (path : List Nat) : Bool :=
  directCut W C (a::p.insertIdx i x) (expandPath (i+1) path)

theorem directLocal_eq (W : Nat→Nat→ℤ) (C : ℤ) (a : Nat) (p : List Nat)
    (x i : Nat) (path : List Nat) :
    directLocal W C a p x i path = localCut W C a p x i path := by
  exact directCut_eq _ _ _ _

theorem directPartOfCut {W : Nat→Nat→ℤ} {C : ℤ} {a : Nat} {p todo path : List Nat}
    (H : directCut W C (a::p) path=true) : Part W C a todo p := by
  rw [directCut_eq] at H
  exact part_of_cut H

end A023393LowTape
#print axioms A023393LowTape.directCut_eq
#print axioms A023393LowTape.directLocal_eq
#print axioms A023393LowTape.directPartOfCut

