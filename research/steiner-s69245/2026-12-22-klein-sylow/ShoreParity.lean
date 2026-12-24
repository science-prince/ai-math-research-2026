import Std

namespace Steiner45Shore

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

abbrev Triple := Nat × Nat × Nat

def move (a k : Nat) (rev : Bool) : Nat :=
  (a / 11) * 11 + ((if rev then 11 + k - a % 11 else k + a % 11) % 11)

def encode (t : Triple) : Nat := 2^t.1 + 2^t.2.1 + 2^t.2.2

def key (t : Triple) : Nat :=
  (List.range 11).foldl (fun best k =>
     min best (min (encode (move t.1 k false, move t.2.1 k false, move t.2.2 k false))
                   (encode (move t.1 k true, move t.2.1 k true, move t.2.2 k true)))) (encode t)

def isMid (a b c : Nat) : Bool := (a + b) % 11 == (2*c) % 11

def blocked (t : Triple) : Bool :=
  let a := t.1 % 11
  let b := t.2.1 % 11
  let c := t.2.2 % 11
  let sa := t.1 / 11
  let sb := t.2.1 / 11
  let sc := t.2.2 / 11
  if sa == sc then isMid a b c || isMid a c b || isMid b c a
  else if sa == sb then a == c || b == c || isMid a b c
  else a == b || a == c || isMid b c a

def parityRows : List Triple :=
  [(4, 5, 11), (3, 5, 11), (1, 9, 11), (2, 5, 11), (1, 8, 11), (1, 5, 11), (3, 7, 11), (1, 7, 11), (2, 8, 11), (2, 7, 11), (2, 11, 12), (3, 11, 13), (4, 11, 14), (6, 11, 16), (3, 11, 12), (4, 11, 13), (6, 11, 15), (4, 11, 12), (6, 11, 14), (6, 11, 13), (11, 12, 14), (11, 12, 15), (11, 12, 16), (11, 13, 16), (11, 13, 17)]

def parityKeys : List Nat := [2096, 2088, 2562, 2084, 2306, 2082, 2184, 2178, 2308, 2180, 6148, 10248, 18448, 67648, 6152, 10256, 34880, 6160, 18496, 10304, 22528, 38912, 71680, 75776, 141312]

theorem parity_rows_normal_and_residual :
    parityRows.map encode = parityKeys ∧
    parityRows.map key = parityKeys ∧
    parityRows.all (fun t => ! blocked t && t.1 < t.2.1 && t.2.1 < t.2.2 && t.2.2 < 22) = true ∧
    parityKeys.eraseDups.length = 25 := by decide

def faces (a b c d : Nat) : List Triple := [(a,b,c),(a,b,d),(a,c,d),(b,c,d)]

def quartetCheck (a b c d : Nat) : Bool :=
  let r := faces a b c d
  r.any blocked || (((r.map key).eraseDups.filter fun t => parityKeys.contains t).length % 2 == 0)

def testShard (a b : Nat) : Bool :=
  (List.range' (b+1) (21-b)).all fun c =>
    (List.range' (c+1) (21-c)).all fun d => quartetCheck a b c d

theorem normalized_0_1 : testShard 0 1 = true := by decide
theorem normalized_0_2 : testShard 0 2 = true := by decide
theorem normalized_0_3 : testShard 0 3 = true := by decide
theorem normalized_0_4 : testShard 0 4 = true := by decide
theorem normalized_0_5 : testShard 0 5 = true := by decide
theorem normalized_0_6 : testShard 0 6 = true := by decide
theorem normalized_0_7 : testShard 0 7 = true := by decide
theorem normalized_0_8 : testShard 0 8 = true := by decide
theorem normalized_0_9 : testShard 0 9 = true := by decide
theorem normalized_0_10 : testShard 0 10 = true := by decide
theorem normalized_0_11 : testShard 0 11 = true := by decide
theorem normalized_0_12 : testShard 0 12 = true := by decide
theorem normalized_0_13 : testShard 0 13 = true := by decide
theorem normalized_0_14 : testShard 0 14 = true := by decide
theorem normalized_0_15 : testShard 0 15 = true := by decide
theorem normalized_0_16 : testShard 0 16 = true := by decide
theorem normalized_0_17 : testShard 0 17 = true := by decide
theorem normalized_0_18 : testShard 0 18 = true := by decide
theorem normalized_0_19 : testShard 0 19 = true := by decide
theorem normalized_11_12 : testShard 11 12 = true := by decide
theorem normalized_11_13 : testShard 11 13 = true := by decide
theorem normalized_11_14 : testShard 11 14 = true := by decide
theorem normalized_11_15 : testShard 11 15 = true := by decide
theorem normalized_11_16 : testShard 11 16 = true := by decide
theorem normalized_11_17 : testShard 11 17 = true := by decide
theorem normalized_11_18 : testShard 11 18 = true := by decide
theorem normalized_11_19 : testShard 11 19 = true := by decide

theorem grouped_even_hits (groups : List (List Nat))
    (h : ∀ row ∈ groups, row.length % 2 = 0) : groups.flatten.length % 2 = 0 := by
  induction groups with
  | nil => rfl
  | cons row rest ih =>
      have hr : row.length % 2 = 0 := h row (by simp)
      have hrest := ih (fun row' hm => h row' (List.mem_cons_of_mem _ hm))
      rw [List.flatten_cons, List.length_append, Nat.add_mod, hr, hrest]

theorem impossible_shore_cover (groups : List (List Nat))
    (heven : ∀ row ∈ groups, row.length % 2 = 0)
    (hexact : groups.flatten.Perm parityKeys) : False := by
  have he := grouped_even_hits groups heven
  have hodd : parityKeys.length % 2 = 1 := by decide
  rw [hexact.length_eq, hodd] at he
  cases he

#print axioms Steiner45Shore.parity_rows_normal_and_residual
#print axioms Steiner45Shore.normalized_0_1
#print axioms Steiner45Shore.normalized_0_2
#print axioms Steiner45Shore.normalized_0_3
#print axioms Steiner45Shore.normalized_0_4
#print axioms Steiner45Shore.normalized_0_5
#print axioms Steiner45Shore.normalized_0_6
#print axioms Steiner45Shore.normalized_0_7
#print axioms Steiner45Shore.normalized_0_8
#print axioms Steiner45Shore.normalized_0_9
#print axioms Steiner45Shore.normalized_0_10
#print axioms Steiner45Shore.normalized_0_11
#print axioms Steiner45Shore.normalized_0_12
#print axioms Steiner45Shore.normalized_0_13
#print axioms Steiner45Shore.normalized_0_14
#print axioms Steiner45Shore.normalized_0_15
#print axioms Steiner45Shore.normalized_0_16
#print axioms Steiner45Shore.normalized_0_17
#print axioms Steiner45Shore.normalized_0_18
#print axioms Steiner45Shore.normalized_0_19
#print axioms Steiner45Shore.normalized_11_12
#print axioms Steiner45Shore.normalized_11_13
#print axioms Steiner45Shore.normalized_11_14
#print axioms Steiner45Shore.normalized_11_15
#print axioms Steiner45Shore.normalized_11_16
#print axioms Steiner45Shore.normalized_11_17
#print axioms Steiner45Shore.normalized_11_18
#print axioms Steiner45Shore.normalized_11_19
#print axioms Steiner45Shore.grouped_even_hits
#print axioms Steiner45Shore.impossible_shore_cover
end Steiner45Shore
