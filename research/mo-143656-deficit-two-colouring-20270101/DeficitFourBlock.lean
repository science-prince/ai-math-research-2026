import Init

/-! Literal finite certificate for one relaxed 16-row block. The companion
verifiers regenerate the rows independently from the three recorded switches.
A plan traverses all rows, selecting pairs with distinct columns and labels
and allowing exactly the indicated number of skipped rows. -/

namespace DeficitFourBlock

def triples : List (Nat × Nat × Nat) := [
  (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0),
  (1, 0, 0), (1, 1, 1), (1, 2, 2), (1, 13, 3),
  (2, 0, 0), (2, 1, 2), (2, 2, 6), (2, 3, 1),
  (3, 1, 3), (3, 2, 1), (3, 3, 2), (3, 3, 3),
  (4, 4, 5), (4, 4, 6), (4, 5, 4), (4, 6, 4),
  (5, 4, 4), (5, 5, 5), (5, 6, 6), (5, 7, 7),
  (6, 4, 4), (6, 6, 7), (6, 7, 5), (6, 11, 3),
  (7, 5, 7), (7, 6, 5), (7, 7, 6), (7, 7, 7),
  (8, 8, 9), (8, 8, 10), (8, 9, 8), (8, 10, 8),
  (9, 8, 8), (9, 9, 9), (9, 10, 10), (9, 11, 11),
  (10, 8, 8), (10, 9, 10), (10, 10, 11), (10, 11, 9),
  (11, 5, 11), (11, 9, 11), (11, 10, 9), (11, 11, 10),
  (12, 12, 13), (12, 12, 14), (12, 13, 12), (12, 14, 12),
  (13, 12, 12), (13, 13, 13), (13, 14, 14), (13, 15, 15),
  (14, 12, 12), (14, 13, 14), (14, 14, 15), (14, 15, 13),
  (15, 3, 15), (15, 14, 13), (15, 15, 14), (15, 15, 15)]

def relaxed (a b c : Nat) : Nat :=
  if (a,b,c) = (1,2,2) then 16 else if (a,b,c) = (9,9,9) then 17 else c

def rows : List (List (Nat × Nat)) :=
  (List.range 16).map fun i =>
    (triples.filter fun e => e.1 == i).map fun (a,b,c) => (b, relaxed a b c)

inductive Plan : List (List (Nat × Nat)) → List Nat → List Nat → Nat → Prop
  | done (u v : List Nat) : Plan [] u v 0
  | skip {r rs u v k} : Plan rs u v k → Plan (r :: rs) u v (k + 1)
  | pick {r rs u v k} {p : Nat × Nat} :
      p ∈ r → p.1 ∉ u → p.2 ∉ v → Plan rs (p.1 :: u) (p.2 :: v) k →
      Plan (r :: rs) u v k

def search : List (List (Nat × Nat)) → List Nat → List Nat → Nat → Bool
  | [], _, _, k => k == 0
  | r :: rs, u, v, k =>
    ((k != 0) && search rs u v (k - 1)) ||
      r.any (fun p => !u.contains p.1 && !v.contains p.2 &&
        search rs (p.1 :: u) (p.2 :: v) k)

theorem complete {rs : List (List (Nat × Nat))} {u v : List Nat} {k : Nat}
    (h : Plan rs u v k) : search rs u v k = true := by
  induction h with
  | done => rfl
  | skip h ih => simp [search, ih]
  | pick hp hu hv h ih =>
      simp only [search, Bool.or_eq_true, List.any_eq_true]
      right
      exact ⟨_, hp, by simp [hu, hv, ih]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem searchFifteen : search rows [] [] 1 = false := by decide +kernel

theorem noFifteen : ¬ Plan rows [] [] 1 := by
  intro h
  have hh := complete h
  rw [searchFifteen] at hh
  contradiction

end DeficitFourBlock

#print axioms DeficitFourBlock.complete
#print axioms DeficitFourBlock.searchFifteen
#print axioms DeficitFourBlock.noFifteen
