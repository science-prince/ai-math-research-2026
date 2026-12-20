import Std

namespace TwinBlowDown

def prod (a b c u v w t : Rat) : Rat := (a+u*t)*(b+v*t)*(c+w*t)

theorem pairChord (a b c l x r : Rat) (hl : l ≤ x) (hr : x ≤ r) (hc : 0 ≤ c) :
    (r-x)*prod a b c 1 (-1) 0 l + (x-l)*prod a b c 1 (-1) 0 r ≤
      (r-l)*prod a b c 1 (-1) 0 x := by
  have hp : 0 ≤ (r-l)*(x-l)*(r-x)*c :=
    Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (show 0 ≤ r-l by grind) (show 0 ≤ x-l by grind))
      (show 0 ≤ r-x by grind)) hc
  have h :
      (r-l)*prod a b c 1 (-1) 0 x -
        ((r-x)*prod a b c 1 (-1) 0 l + (x-l)*prod a b c 1 (-1) 0 r)
         = (r-l)*(x-l)*(r-x)*c := by unfold prod; grind
  grind

theorem constantChord (a b c l x r : Rat) :
    (r-x)*prod a b c 0 0 0 l + (x-l)*prod a b c 0 0 0 r =
      (r-l)*prod a b c 0 0 0 x := by unfold prod; grind

inductive S where | minus | zero | plus deriving DecidableEq

def val : S → Rat
  | .minus => -1
  | .zero => 0
  | .plus => 1

theorem threeSlopeChord (a b c l x r : Rat) (u v w : S)
    (hs : val u + val v + val w = 0) (hl : l ≤ x) (hr : x ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (r-x)*prod a b c (val u) (val v) (val w) l +
      (x-l)*prod a b c (val u) (val v) (val w) r ≤
      (r-l)*prod a b c (val u) (val v) (val w) x := by
  cases u <;> cases v <;> cases w <;> simp [val] at hs ⊢
  all_goals
    first
    | grind
    | have h := pairChord a b c l x r hl hr hc; unfold prod at h ⊢; grind
    | have h := pairChord a c b l x r hl hr hb; unfold prod at h ⊢; grind
    | have h := pairChord b a c l x r hl hr hc; unfold prod at h ⊢; grind
    | have h := pairChord b c a l x r hl hr ha; unfold prod at h ⊢; grind
    | have h := pairChord c a b l x r hl hr hb; unfold prod at h ⊢; grind
    | have h := pairChord c b a l x r hl hr ha; unfold prod at h ⊢; grind

theorem chooseEndpoint (l r A B C : Rat) (hl : l < 0) (hr : 0 < r)
    (h : r*A + (-l)*B ≤ (r-l)*C) : A ≤ C ∨ B ≤ C := by
  by_cases hA0 : A ≤ C
  · exact Or.inl hA0
  by_cases hB0 : B ≤ C
  · exact Or.inr hB0
  have hA : 0 < r*(A-C) :=
    Rat.mul_pos hr (show 0 < A-C by grind)
  have hB : 0 < (-l)*(B-C) :=
    Rat.mul_pos (show 0 < -l by grind) (show 0 < B-C by grind)
  grind

theorem boundScale (q N : Nat) (h : 128 ≤ N) : 2*(2*q)^6 ≤ q^6*N := by
  have p := Nat.mul_le_mul_left (q^6) h
  have e : q^6*128 = 2*(2*q)^6 := by grind
  exact e ▸ p

theorem strictScale (q N : Nat) (h : 192 ≤ N) : 3*(2*q)^6 ≤ q^6*N := by
  have p := Nat.mul_le_mul_left (q^6) h
  have e : q^6*192 = 3*(2*q)^6 := by grind
  exact e ▸ p

-- Explicit assignments on the four internal vertices of the remaining path:
-- the bits start at false and switch once to true before the already-fixed final endpoint.
def pathWords : List (List Bool) :=
  (List.range 5).map (fun j => (List.range 4).map (fun k => decide (j ≤ k)))

theorem pathWordCount : pathWords.Nodup ∧ pathWords.length = 5 := by decide

theorem baseDeletedEdgeGap : 128 + pathWords.length * 2^4 = 208 := by decide

def leftColors : List Nat := [0,0,1,0,2,0,1,1,1,2,2,2]
def rightColors : List Nat := [2,2,1,0,0,1,2,2,0,0,1,1]

def row (cs : List Nat) (i : Nat) : List Nat :=
  (List.range 12).filter (fun j => cs[j]?.getD 3 == i)

def tupleList (cs : List Nat) : List (List Nat) :=
  (row cs 0).flatMap (fun a =>
    (row cs 1).flatMap (fun b => (row cs 2).map (fun c => [a,b,c])))

def compatible (left right : List Nat) : Bool :=
  left.all (fun i => right.all (fun j => i != j && (i+1)%12 != j))

def witnessCount : Nat :=
  ((tupleList leftColors).flatMap (fun x =>
    (tupleList rightColors).filter (compatible x))).length

set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000 in
theorem c24Witness : witnessCount = 454 := by decide

#print axioms threeSlopeChord
#print axioms chooseEndpoint
#print axioms boundScale
#print axioms strictScale
#print axioms pathWordCount
#print axioms baseDeletedEdgeGap
#print axioms c24Witness
end TwinBlowDown
