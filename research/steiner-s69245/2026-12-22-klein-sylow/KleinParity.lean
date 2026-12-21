import Std

namespace Steiner45Klein
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def flip (b : Bool) := !b

def alternating (a b c : Bool) : Bool := (a == c) && (a != b)

theorem flip_preserves_alternating (a b c : Bool) :
    alternating (flip a) (flip b) (flip c) = alternating a b c := by
  cases a <;> cases b <;> cases c <;> decide

structure Quartet where
  i : Fin 11
  j : Fin 11
  k : Fin 11
  l : Fin 11
  a : Bool
  b : Bool
  c : Bool
  d : Bool

abbrev TripleIndex := Fin 11 × Fin 11 × Fin 11

def hitKeys (q : Quartet) : List TripleIndex :=
  (if alternating q.a q.b q.c then [(q.i,q.j,q.k)] else []) ++
  (if alternating q.a q.b q.d then [(q.i,q.j,q.l)] else []) ++
  (if alternating q.a q.c q.d then [(q.i,q.k,q.l)] else []) ++
  (if alternating q.b q.c q.d then [(q.j,q.k,q.l)] else [])

theorem quartet_has_even_hit_count (q : Quartet) :
    (hitKeys q).length % 2 = 0 := by
  rcases q with ⟨i,j,k,l,a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [hitKeys, alternating]

theorem any_block_orbits_even (qs : List Quartet) :
    (qs.flatMap hitKeys).length % 2 = 0 := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
      rw [List.flatMap_cons, List.length_append, Nat.add_mod,
        quartet_has_even_hit_count, ih]

def strictTriples : List TripleIndex :=
  (List.finRange 11).flatMap fun i =>
    (List.finRange 11).flatMap fun j =>
      ((List.finRange 11).filter fun k => (i < j && j < k)).map fun k => (i,j,k)

theorem strictTriples_count : strictTriples.length = 165 := by decide
theorem no_exact_hit_cover (qs : List Quartet) (h : (qs.flatMap hitKeys).Perm strictTriples) :
    False := by
  have he := any_block_orbits_even qs
  rw [h.length_eq, strictTriples_count] at he
  omega

theorem klein_fixed_profile
    (r p q s n₁ n₂ n₃ free : Nat)
    (hp : p = 1 ∨ p = 3) (hq : q = 1 ∨ q = 3) (hs : s = 1 ∨ s = 3)
    (hr : r % 2 = 1)
    (h₁ : p = r + 2*n₁) (h₂ : q = r + 2*n₂) (h₃ : s = r + 2*n₃)
    (h45 : 45 = r + 2*(n₁+n₂+n₃) + 4*free)
    (hfree : ¬ (p = 1 ∧ q = 1 ∧ s = 1)) :
    r = 1 ∧ ((p=1 ∧ q=3 ∧ s=3) ∨ (p=3 ∧ q=1 ∧ s=3) ∨ (p=3 ∧ q=3 ∧ s=1)) := by
  omega

theorem e8_plane_count_impossible (n : Nat) (h : 3*n = 7) : False := by omega
theorem unique_involution_no_eight (f n : Nat) (hf : f=1 ∨ f=3) (h : 45=f+8*n) : False := by omega
theorem central_cross_no_eight (f m n : Nat) (hf : f ≤ 1) (hm : m ≤ 1)
    (h : 45 = f+2*m+8*n) : False := by omega

theorem dihedral_no_eight (n : Nat) (h : 45=1+4+4+8*n) : False := by omega

def glOrder (p a : Nat) : Nat :=
  ((List.range a).map fun i => p^a-p^i).foldl (· * ·) 1

theorem chief_gl_order_no_eleven :
    ([(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (5, 1)] :
      List (Nat × Nat)).all (fun v => glOrder v.1 v.2 % 11 != 0) = true := by decide

#print axioms Steiner45Klein.flip_preserves_alternating
#print axioms Steiner45Klein.quartet_has_even_hit_count
#print axioms Steiner45Klein.any_block_orbits_even
#print axioms Steiner45Klein.strictTriples_count
#print axioms Steiner45Klein.no_exact_hit_cover
#print axioms Steiner45Klein.klein_fixed_profile
#print axioms Steiner45Klein.e8_plane_count_impossible
#print axioms Steiner45Klein.unique_involution_no_eight
#print axioms Steiner45Klein.central_cross_no_eight
#print axioms Steiner45Klein.dihedral_no_eight
#print axioms Steiner45Klein.chief_gl_order_no_eleven

end Steiner45Klein
