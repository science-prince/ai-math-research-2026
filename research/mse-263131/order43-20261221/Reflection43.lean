import Std.Tactic

namespace Wider.Steiner43

set_option maxHeartbeats 3000000

abbrev Vertex := Fin 43
abbrev Block := Vertex → Bool

def r₀ (x : Vertex) : Vertex := ⟨(43 - x.val) % 43, Nat.mod_lt _ (by decide)⟩
def r₁ (x : Vertex) : Vertex := ⟨42 - x.val, by omega⟩

def weight (b : Block) (x : Vertex) : Nat := (b x).toNat

def low (j : Nat) : Vertex := ⟨(j+1) % 43, Nat.mod_lt _ (by decide)⟩
def high (j : Nat) : Vertex := ⟨(42-j) % 43, Nat.mod_lt _ (by decide)⟩

/-- For j from 0 to 20, the low/high values are the 21 disjoint reflected pairs. -/
def pairCount (b : Block) : Nat → Nat
  | 0 => 0
  | n + 1 => weight b (low n) + weight b (high n) + pairCount b n

def lowCount (b : Block) : Nat → Nat
  | 0 => 0
  | n + 1 => weight b (low n) + lowCount b n

def mass (b : Block) : Nat := weight b 0 + pairCount b 21

/-- Independent normalization: this cardinality counts each of the 43 vertices once. -/
theorem pairedVertices :
    (0 :: (List.range 21).flatMap fun j => [low j, high j]).Nodup ∧
      ∀ x : Vertex, x ∈ (0 :: (List.range 21).flatMap fun j => [low j, high j]) := by
  decide

theorem pairCount_eq_countP (b : Block) (n : Nat) :
    pairCount b n = ((List.range n).flatMap fun j => [low j, high j]).countP b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairCount, List.range_succ, List.flatMap_append, List.countP_append, ← ih]
    cases hl : b (low n) <;> cases hh : b (high n) <;> simp [weight, hl, hh] <;> omega

theorem mass_eq_countP (b : Block) :
    mass b = (0 :: (List.range 21).flatMap fun j => [low j, high j]).countP b := by
  rw [mass, pairCount_eq_countP]
  cases hh : b 0 <;> simp [weight, hh] <;> omega

def In (b : Block) (t : List Vertex) : Prop := ∀ x ∈ t, b x = true

def HasUniqueFourCover (F : Block → Prop) : Prop :=
  ∀ t : List Vertex, t.Nodup → t.length = 4 →
    ∃ b, F b ∧ In b t ∧ ∀ d, F d → In d t → d = b

theorem r0_low_eq_high (j : Nat) (hj : j < 21) : r₀ (low j) = high j := by
  apply Fin.ext
  change (43 - (j+1) % 43) % 43 = (42-j) % 43
  rw [Nat.mod_eq_of_lt (show j+1 < 43 by omega)]
  congr 1
  omega

theorem pairCount_twice (b : Block) (h : (fun x => b (r₀ x)) = b)
    (n : Nat) (hn : n ≤ 21) : pairCount b n = 2 * lowCount b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpoint : b (high n) = b (low n) := by
      rw [← r0_low_eq_high n (by omega)]
      exact congrFun h (low n)
    have hweight : weight b (high n) = weight b (low n) := congrArg Bool.toNat hpoint
    rw [pairCount, lowCount, ih (by omega), hweight]
    omega

/-- An odd seven-point block fixed by central reflection contains its center. -/
theorem hasCenter (b : Block) (hm : mass b = 7)
    (h : (fun x => b (r₀ x)) = b) : b 0 = true := by
  rw [mass, pairCount_twice b h 21 (by decide)] at hm
  cases h0 : b 0 with
  | true => rfl
  | false =>
    have hw0 : weight b 0 = 0 := by simp [weight, h0]
    rw [hw0] at hm
    omega

theorem pairCount_le_add (b : Block) (n extra : Nat) :
    pairCount b n ≤ pairCount b (n + extra) := by
  induction extra with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, pairCount]
    omega

theorem eightTooMany (b : Block) (hm : mass b = 7)
    (h0 : b (0 : Vertex) = true)
    (h1 : b (1 : Vertex) = true)
    (h2 : b (2 : Vertex) = true)
    (h3 : b (3 : Vertex) = true)
    (h4 : b (4 : Vertex) = true)
    (h5 : b (5 : Vertex) = true)
    (h6 : b (6 : Vertex) = true)
    (h7 : b (7 : Vertex) = true) : False := by
  have hw0 : weight b (0 : Vertex) = 1 := by simp [weight, h0]
  have hw1 : weight b (1 : Vertex) = 1 := by simp [weight, h1]
  have hw2 : weight b (2 : Vertex) = 1 := by simp [weight, h2]
  have hw3 : weight b (3 : Vertex) = 1 := by simp [weight, h3]
  have hw4 : weight b (4 : Vertex) = 1 := by simp [weight, h4]
  have hw5 : weight b (5 : Vertex) = 1 := by simp [weight, h5]
  have hw6 : weight b (6 : Vertex) = 1 := by simp [weight, h6]
  have hw7 : weight b (7 : Vertex) = 1 := by simp [weight, h7]
  have hLower : 7 ≤ pairCount b 7 := by
    change 7 ≤ ((weight b (7 : Vertex) + weight b (36 : Vertex)) + ((weight b (6 : Vertex) + weight b (37 : Vertex)) + ((weight b (5 : Vertex) + weight b (38 : Vertex)) + ((weight b (4 : Vertex) + weight b (39 : Vertex)) + ((weight b (3 : Vertex) + weight b (40 : Vertex)) + ((weight b (2 : Vertex) + weight b (41 : Vertex)) + ((weight b (1 : Vertex) + weight b (42 : Vertex)) + 0)))))))
    rw [hw1, hw2, hw3, hw4, hw5, hw6, hw7]
    omega
  have hLe : pairCount b 7 ≤ pairCount b 21 := pairCount_le_add b 7 14
  rw [mass, hw0] at hm
  omega

/-- This rules out the simultaneous two reflections, not the cyclic case. -/
theorem no_two_reflections
    (F : Block → Prop) (hcover : HasUniqueFourCover F)
    (hmass : ∀ b, F b → mass b = 7)
    (hr0 : ∀ b, F b → F (fun x => b (r₀ x)))
    (hr1 : ∀ b, F b → F (fun x => b (r₁ x))) : False := by
  obtain ⟨b, hbF, hbIn, hbUnique⟩ := hcover [41,42,1,2] (by decide) (by decide)
  have h41 : b 41 = true := hbIn 41 (by decide)
  have h42 : b 42 = true := hbIn 42 (by decide)
  have h1 : b 1 = true := hbIn 1 (by decide)
  have h2 : b 2 = true := hbIn 2 (by decide)
  have hr0In : In (fun x => b (r₀ x)) [41,42,1,2] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h2
    · exact h1
    · exact h42
    · exact h41
  have hR0 := hbUnique _ (hr0 b hbF) hr0In
  have h0 := hasCenter b (hmass b hbF) hR0
  obtain ⟨c, _, _, hcUnique⟩ := hcover [41,42,0,1] (by decide) (by decide)
  have hbIn' : In b [41,42,0,1] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h41
    · exact h42
    · exact h0
    · exact h1
  have hr1In : In (fun x => b (r₁ x)) [41,42,0,1] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact h0
    · exact h42
    · exact h41
  have hR1 : (fun x => b (r₁ x)) = b :=
    (hcUnique _ (hr1 b hbF) hr1In).trans (hcUnique _ hbF hbIn').symm
  have hstep (x : Vertex) : b (r₀ (r₁ x)) = b x :=
    (congrFun hR0 (r₁ x)).trans (congrFun hR1 x)
  have h3 : b (3 : Vertex) = true := (hstep (2 : Vertex)).trans h2
  have h4 : b (4 : Vertex) = true := (hstep (3 : Vertex)).trans h3
  have h5 : b (5 : Vertex) = true := (hstep (4 : Vertex)).trans h4
  have h6 : b (6 : Vertex) = true := (hstep (5 : Vertex)).trans h5
  have h7 : b (7 : Vertex) = true := (hstep (6 : Vertex)).trans h6
  exact eightTooMany b (hmass b hbF) h0 h1 h2 h3 h4 h5 h6 h7

/-- Fixed points of an order-seven automorphism cannot number at least six:
the combinatorial divisibility hypotheses force this finite numerical contradiction. -/
theorem order7_no_large_fixed_count :
    ∀ f : Fin 45, f.val % 7 = 3 → 9 ≤ f.val → (f.val - 5) % 4 = 0 →
      ((f.val - 4) * (f.val - 5) / 2) % 10 = 0 → False := by
  decide

/-- Candidate normalizer multipliers m in Sylow-11 do not work in either case. -/
theorem sylow11_impossible :
    ∀ m : Fin 13, (m.val ∣ 4 → (172 / m.val) % 11 ≠ 1) ∧
      (m.val ∣ 12 → (516 / m.val) % 11 ≠ 1) := by
  decide

#print axioms mass_eq_countP
#print axioms no_two_reflections
#print axioms order7_no_large_fixed_count
#print axioms sylow11_impossible

end Wider.Steiner43
