import Std

set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Lucky94PhaseData

/-- Columns in order: the verified one-block copy map, then its squared powers. -/
def tables : Array (Array Nat) := #[ #[0,1,9,34,62,7,28,33,63,66,21,77,93,3,44,72,29,22,64,82,8,11,30,23,71,50,27,58,89,91,85,6,51,88,59,24,92,60,83,48,32,35,65,56,86,87,15,84,55,80,16,53,74,79,17,20,67,31,47,49,90,26,75,68,18,36,54,57,76,69,25,4,73,12,43,45,39,52,5,42,13,70,46,14,37,2,78,81,19,10,40,41,61,38],
 #[0,1,66,59,75,33,89,88,68,54,11,52,38,34,86,73,91,30,18,46,63,77,85,23,4,16,58,47,10,41,2,28,53,19,49,71,61,90,14,55,51,24,36,67,78,81,72,37,20,13,29,79,43,42,22,8,57,6,84,80,40,27,45,76,64,92,17,31,39,69,50,62,12,93,56,87,48,74,7,65,3,25,15,44,60,9,5,70,82,21,32,35,26,83],
 #[0,1,17,80,87,19,21,82,39,22,52,43,14,49,5,93,35,2,18,72,76,74,9,23,75,91,84,37,11,24,66,10,42,46,13,62,27,32,86,8,79,4,61,31,7,25,12,90,63,34,41,65,67,36,85,68,6,89,60,3,51,47,81,48,64,26,30,28,55,69,29,45,38,83,57,70,20,56,88,92,59,16,73,78,40,54,33,50,15,77,53,71,58,44],
 #[0,1,2,59,50,72,74,73,8,9,67,31,5,34,19,44,62,17,18,38,20,57,22,23,70,71,40,32,43,75,30,52,61,12,49,81,37,42,33,39,92,87,47,10,82,91,14,53,48,13,4,26,28,27,54,55,21,77,51,80,65,90,16,63,64,84,66,11,68,69,24,25,86,78,89,29,76,6,15,58,3,35,83,88,79,85,46,41,93,56,36,45,60,7],
 #[0,1,2,80,4,86,89,78,8,9,11,52,72,49,38,82,16,17,18,33,20,77,22,23,24,25,92,61,10,29,30,28,90,5,13,35,42,47,12,39,60,41,53,67,83,45,19,27,48,34,50,40,43,32,54,55,57,6,26,3,84,36,62,63,64,79,66,31,68,69,70,71,46,15,56,75,76,74,44,51,59,81,88,93,58,85,14,87,7,21,37,91,65,73],
 #[0,1,2,59,4,14,21,44,8,9,52,43,46,34,12,88,16,17,18,5,20,74,22,23,24,25,65,36,11,29,30,10,37,86,49,35,53,27,72,39,84,41,32,31,93,45,33,61,48,13,50,60,67,90,54,55,6,89,92,80,58,42,62,63,64,51,66,28,68,69,70,71,19,82,57,75,76,56,83,40,3,81,7,73,26,85,38,87,78,77,47,91,79,15],
 #[0,1,2,80,4,12,74,93,8,9,67,31,33,49,46,78,16,17,18,14,20,57,22,23,24,25,51,53,43,29,30,52,27,38,13,35,90,36,19,39,26,41,37,10,15,45,86,42,48,34,50,58,28,47,54,55,21,77,79,3,92,32,62,63,64,60,66,11,68,69,70,71,5,7,89,75,76,6,73,84,59,81,44,82,65,85,72,87,83,56,61,91,40,88],
 #[0,1,2,59,4,33,89,88,8,9,11,52,38,34,86,73,16,17,18,46,20,77,22,23,24,25,58,47,10,29,30,28,53,19,49,35,61,90,14,39,51,41,36,67,78,45,72,37,48,13,50,79,43,42,54,55,57,6,84,80,40,27,62,63,64,92,66,31,68,69,70,71,12,93,56,75,76,74,7,65,3,81,15,44,60,85,5,87,82,21,32,91,26,83],
 #[0,1,2,80,4,19,21,82,8,9,52,43,14,49,5,93,16,17,18,72,20,74,22,23,24,25,84,37,11,29,30,10,42,46,13,35,27,32,86,39,79,41,61,31,7,45,12,90,48,34,50,65,67,36,54,55,6,89,60,3,51,47,62,63,64,26,66,28,68,69,70,71,38,83,57,75,76,56,88,92,59,81,73,78,40,85,33,87,15,77,53,91,58,44],
 #[0,1,2,59,4,72,74,73,8,9,67,31,5,34,19,44,16,17,18,38,20,57,22,23,24,25,40,32,43,29,30,52,61,12,49,35,37,42,33,39,92,41,47,10,82,45,14,53,48,13,50,26,28,27,54,55,21,77,51,80,65,90,62,63,64,84,66,11,68,69,70,71,86,78,89,75,76,6,15,58,3,81,83,88,79,85,46,87,93,56,36,91,60,7]]
def btab : Array Bool := #[false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,false,false]

def powLookup (k : Nat) (i : Fin 94) : Fin 94 :=
  ⟨((tables[k]?.getD #[])[i.val]?.getD 0) % 94, Nat.mod_lt _ (by decide)⟩
def next := powLookup 0
def owner (i : Fin 94) : Bool := btab[i.val]?.getD false

def iter : Nat → Fin 94 → Fin 94
  | 0,i => i
  | n+1,i => iter n (next i)

theorem iter_add (m n : Nat) (i : Fin 94) :
    iter (m+n) i = iter m (iter n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.add_succ,iter]
    exact ih (next i)

theorem pow_checksum : ∀ (k : Fin 9) (i : Fin 94),
    powLookup (k.val + 1) i = powLookup k.val (powLookup k.val i) := by
  decide

theorem lookup_correct (k : Nat) (hk : k < 10) :
    ∀ i : Fin 94, powLookup k i = iter (2^k) i := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    have hk9 : k < 9 := by omega
    have hk10 : k < 10 := by omega
    have hstep := pow_checksum ⟨k,hk9⟩ i
    change powLookup (k+1) i = powLookup k (powLookup k i) at hstep
    rw [hstep, ih hk10, ih hk10, Nat.pow_succ, Nat.mul_two, iter_add]

def binary : List Nat → Fin 94 → Fin 94
  | [],i => i
  | k::ks,i => binary ks (powLookup k i)

def total : List Nat → Nat
  | [] => 0
  | k::ks => total ks + 2^k

theorem binary_correct (l : List Nat) (h : ∀ k ∈ l, k < 10) (i : Fin 94) :
    binary l i = iter (total l) i := by
  induction l generalizing i with
  | nil => rfl
  | cons k ks ih =>
    simp only [binary,total]
    rw [ih (fun j hj => h j (by simp [hj])),lookup_correct k (h k (by simp)),iter_add]

private theorem returns_small :
    ∀ i : Fin 94, owner (binary [9,8,7,6,5,4] i) = owner i := by
  decide

theorem returns : ∀ i : Fin 94, owner (iter 1008 i) = owner i := by
  intro i
  have h := returns_small i
  rw [binary_correct _ (by decide) i] at h
  exact h

private theorem smaller_checks :
    owner (binary [8,7,6,5,4,3] (4 : Fin 94)) ≠ owner (4 : Fin 94) ∧
    owner (binary [8,6,4] (14 : Fin 94)) ≠ owner (14 : Fin 94) ∧
    owner (binary [7,4] (10 : Fin 94)) ≠ owner (10 : Fin 94) := by
  decide

theorem no_prime_quotient_return :
    (∃ i : Fin 94, owner (iter 504 i) ≠ owner i) ∧
    (∃ i : Fin 94, owner (iter 336 i) ≠ owner i) ∧
    (∃ i : Fin 94, owner (iter 144 i) ≠ owner i) := by
  obtain ⟨h1,h2,h3⟩ := smaller_checks
  rw [binary_correct _ (by decide)] at h1 h2 h3
  exact ⟨⟨4,h1⟩,⟨14,h2⟩,⟨10,h3⟩⟩

#print axioms iter_add
#print axioms pow_checksum
#print axioms lookup_correct
#print axioms binary_correct
#print axioms returns_small
#print axioms returns
#print axioms smaller_checks
#print axioms no_prime_quotient_return

end Lucky94PhaseData
