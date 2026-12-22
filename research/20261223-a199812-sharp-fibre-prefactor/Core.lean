import Init

namespace OrdinalFibrePrefactor

def split (low : α → Bool) : List α → List α × List (α × List α)
  | [] => ([], [])
  | a :: as =>
    let (p, t) := split low as
    if low a then (a :: p, t) else ([], (a, p) :: t)

def blocks : List (α × List α) → List α
  | [] => []
  | (a, p) :: t => a :: (p ++ blocks t)

def legal (low : α → Bool) (p : List α) (t : List (α × List α)) : Prop :=
  (∀ a ∈ p, low a = true) ∧
  (∀ u ∈ t, low u.1 = false ∧ ∀ a ∈ u.2, low a = true)

theorem split_decode (low : α → Bool) (w : List α) :
    (split low w).1 ++ blocks (split low w).2 = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases h : split low w with
    | mk p t =>
      have ht : p ++ blocks t = w := by simpa [h] using ih
      cases e : low a <;> simp [split, h, e, blocks, ht]

theorem split_legal (low : α → Bool) (w : List α) :
    legal low (split low w).1 (split low w).2 := by
  induction w with
  | nil => simp [split, legal]
  | cons a w ih =>
    cases h : split low w with
    | mk p t =>
      have ht : legal low p t := by simpa [h] using ih
      cases e : low a
      · simp [split, h, e, legal] at ht ⊢
        exact ⟨ht.1, ht.2⟩
      · simp [split, h, e, legal] at ht ⊢
        exact ⟨ht.1, ht.2⟩

theorem split_add_prefix (low : α → Bool) (p w : List α)
    (hl : ∀ a ∈ p, low a = true) :
    split low (p ++ w) = (p ++ (split low w).1, (split low w).2) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha : low a = true := hl a (by simp)
    have hp : ∀ b ∈ p, low b = true := fun b hb => hl b (by simp [hb])
    simp [split, ha, ih hp]

theorem decode_split (low : α → Bool) (p : List α) (t : List (α × List α))
    (hl : legal low p t) : split low (p ++ blocks t) = (p,t) := by
  induction t generalizing p with
  | nil =>
      rw [split_add_prefix low p (blocks []) hl.1]
      simp [blocks, split]
  | cons u t ih =>
    rcases u with ⟨a,q⟩
    have ha := hl.2 (a,q) (by simp)
    have ht : legal low q t := ⟨ha.2, fun u hu => hl.2 u (by simp [hu])⟩
    rw [split_add_prefix low p (blocks ((a,q)::t)) hl.1]
    have hc : split low (blocks ((a,q)::t)) = ([],(a,q)::t) := by
      change split low (a :: (q ++ blocks t)) = ([],(a,q)::t)
      have hf : low a = false := ha.1
      simp [split, hf, ih q ht]
    simp [hc]

def wt (len : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => len a + wt len as

theorem wt_append (len : α → Nat) (p q : List α) :
    wt len (p ++ q) = wt len p + wt len q := by
  induction p with
  | nil => simp [wt]
  | cons a p ih => simp [wt, ih, Nat.add_assoc]

def blockwt (len : α → Nat) : List (α × List α) → Nat
  | [] => 0
  | (a,p)::t => len a + wt len p + blockwt len t

theorem wt_blocks (len : α → Nat) (t : List (α × List α)) :
    wt len (blocks t) = blockwt len t := by
  induction t with
  | nil => rfl
  | cons u t ih =>
    rcases u with ⟨a,p⟩
    simp [wt, blocks, blockwt, wt_append, ih, Nat.add_assoc]

theorem split_preserves_weight (low : α → Bool) (len : α → Nat) (w : List α) :
    wt len (split low w).1 + blockwt len (split low w).2 = wt len w := by
  rw [← wt_blocks, ← wt_append, split_decode]

def conv (a : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | b :: _, 0 => b * a 0
  | b :: bs, n+1 => b * a (n+1) + conv a bs n

theorem conv_const_envelope (a : Nat → Nat) (b : List Nat) (n M : Nat)
    (ha : ∀ i ≤ n, a i ≤ M) :
    conv a b n ≤ M * b.sum := by
  induction b generalizing n with
  | nil => simp [conv]
  | cons c b ih =>
    cases n with
    | zero =>
      have hh := Nat.mul_le_mul_left c (ha 0 (by omega))
      simp only [conv, List.sum_cons, Nat.mul_add, Nat.mul_comm M c]
      omega
    | succ n =>
      have hh := Nat.mul_le_mul_left c (ha (n+1) (by omega))
      have ht := ih n (fun i hi => ha i (by omega))
      simp only [conv, List.sum_cons, Nat.mul_add, Nat.mul_comm M c]
      omega

theorem conv_tail_now (a : Nat → Nat) (b : List Nat) (n : Nat) :
    conv a (0 :: b) (n+1) = conv a b n := by simp [conv]

def Q (z : Int) : Nat → Int
  | 0 => 1
  | 1 => 1
  | n+2 => Q z (n+1) - z * Q z n

def P (z a : Int) : Nat → Int
  | 0 => 1
  | 1 => 1-a
  | n+2 => P z a (n+1) - z * P z a n

theorem seeded_pair (z a : Int) (n : Nat) :
    (P z (a) (n+1) = Q z (n+1) - a*Q z n) ∧
    (P z (a) (n+2) = Q z (n+2) - a*Q z (n+1)) := by
  induction n with
  | zero => simp [P,Q]; omega
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    calc
      P z a (n+3) = P z a (n+2) - z*P z a (n+1) := rfl
      _ = (Q z (n+2) - a*Q z (n+1)) -
          z*(Q z (n+1) - a*Q z n) := by rw [ih.1, ih.2]
      _ = Q z (n+2) - z*Q z (n+1) -
          a*(Q z (n+1) - z*Q z n) := by
          simp only [Int.mul_sub, ← Int.mul_assoc]
          rw [Int.mul_comm z a]
          omega
      _ = Q z (n+3) - a*Q z (n+2) := rfl

theorem seeded_continuant (z a : Int) (n : Nat) :
    P z a (n+1) = Q z (n+1) - a * Q z n :=
  (seeded_pair z a n).1

theorem q_critical_integer (n : Nat) :
    (2:Int)^(n+1)*(n+2) - (2:Int)^n*(n+3) =
      (2:Int)^n*(n+1) := by
  rw [Int.pow_succ]
  simp only [Int.mul_assoc]
  rw [← Int.mul_sub]
  congr 1
  omega

theorem germ_positive_deficit (a b d : Int)
    (hlo : (d-1)*b ≤ 2*d*a) (hhi : 2*(d+1)*a < d*b) :
    0 < d*b - 2*(d+1)*a ∧
      d*b - 2*(d+1)*a ≤ b-2*a ∧ 0 < b-2*a := by
  rw [Int.sub_mul] at hlo
  have he : 2*(d+1)*a = 2*d*a + 2*a := by simp [Int.mul_add, Int.add_mul]
  omega

theorem germ_boundary_width (k : Nat) :
    let a := (4:Int)^k - 1
    let b := 3*(4:Int)^k
    2*b - 6*a = 6 ∧ b - 2*a = (4:Int)^k+2 := by
  dsimp
  omega

#print axioms split_decode
#print axioms split_legal
#print axioms split_add_prefix
#print axioms decode_split
#print axioms wt_append
#print axioms wt_blocks
#print axioms split_preserves_weight
#print axioms conv_const_envelope
#print axioms conv_tail_now
#print axioms seeded_pair
#print axioms seeded_continuant
#print axioms q_critical_integer
#print axioms germ_positive_deficit
#print axioms germ_boundary_width

end OrdinalFibrePrefactor
