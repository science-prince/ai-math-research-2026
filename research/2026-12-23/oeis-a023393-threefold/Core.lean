
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace A023393Threefold

def scale : Nat := 100000
def budget : Nat := 209440

/-- Integer cross-multiplication of C_6(t/100000) >= (u²+v²-4q²)/(2uv).
Zero is always a valid lower bound for a nonnegative angle. -/
def angleOK (q u v t : Nat) : Bool :=
  t == 0 || (decide (t ≤ budget + 1) &&
    let s2 := scale * scale
    let z := t * t
    let w := 720 * s2^3
    decide
      (2*u*v*(w+30*s2*z^2)+(4*q*q)*w
        ≥ (u*u+v*v)*w+2*u*v*(360*s2^2*z+z^3)))

def bisect (q u v : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | f+1, l, h =>
    if h ≤ l+1 then l else
      let m := (l+h)/2
      if angleOK q u v m then bisect q u v f m h else bisect q u v f l m

theorem bisect_ok (q u v f l h : Nat)
    (hl : angleOK q u v l = true) : angleOK q u v (bisect q u v f l h) = true := by
  induction f generalizing l h with
  | zero => exact hl
  | succ f ih =>
    simp only [bisect]
    split
    · exact hl
    · split
      · next hm => exact ih _ _ (by simpa using hm)
      · exact ih _ _ hl

def angle (q u v : Nat) : Nat :=
  if u + 2*q ≤ v then 0 else bisect q u v 18 0 (budget+2)

theorem angle_ok (q u v : Nat) : angleOK q u v (angle q u v) = true := by
  unfold angle
  split
  · rfl
  · exact bisect_ok _ _ _ _ _ _ rfl

theorem angle_cap (q u v : Nat) : angle q u v ≤ budget+1 := by
  have h := angle_ok q u v
  unfold angleOK at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact h.1

def hiCut (h : Nat → Nat) (i m : Nat) (j : Nat) : Nat :=
  if j ≤ i then min (h j) m else h j

def loCut (l : Nat → Nat) (i m : Nat) (j : Nat) : Nat :=
  if i ≤ j then max (l j) m else l j

def Sorted (n : Nat) (x : Nat → Nat) : Prop :=
  ∀ i j : Nat, i ≤ j → j < n → x i ≤ x j

def InBox (n : Nat) (l h x : Nat → Nat) : Prop :=
  ∀ i : Nat, i < n → l i ≤ x i ∧ x i < h i

theorem hiCut_sorted (n : Nat) (h : Nat → Nat) (i m : Nat)
    (hs : Sorted n h) : Sorted n (hiCut h i m) := by
  intro a b hab hb
  have hl := hs a b hab hb
  unfold hiCut
  split <;> split <;> omega

theorem in_lo_half (n : Nat) (l h x : Nat → Nat) (i m : Nat)
    (sx : Sorted n x) (hx : InBox n l h x) (hi : i < n) (hm : x i < m) :
    InBox n l (hiCut h i m) x := by
  intro a ha
  have ha' := hx a ha
  unfold hiCut
  split
  · next hle =>
    have hh := sx a i hle hi
    omega
  · exact ha'

theorem in_hi_half (n : Nat) (l h x : Nat → Nat) (i m : Nat)
    (sx : Sorted n x) (hx : InBox n l h x) (hm : m ≤ x i) :
    InBox n (loCut l i m) h x := by
  intro a ha
  have ha' := hx a ha
  unfold loCut
  split
  · next hle =>
    have hh := sx i a hle ha
    omega
  · exact ha'

def weight (q : Nat) (l h : Nat → Nat) (i j : Nat) : Nat :=
  if i = j then angle q (h i) (h i) else
    let a := min i j
    let b := max i j
    min (angle q (l a) (h b)) (angle q (h a) (h b))

def score (q : Nat) (l h : Nat → Nat) (a len : Nat) : Nat :=
  (List.range len).foldl (fun s k => s + weight q l h (a+k) (a+len-1-k)) 0

/-- Necessary quotient angle budgets, applied to every cell box that contains
the profile. The derivation using plane geometry is in the accompanying proof. -/
def AngleBudget (n q : Nat) (x : Nat → Nat) : Prop :=
  ∀ (l h : Nat → Nat), InBox n l h x → Sorted n h →
    ∀ a len : Nat, 2 ≤ len → a+len ≤ n → score q l h a len ≤ budget

inductive Tree where
  | empty (i : Nat)
  | angle (a len : Nat)
  | split (i m : Nat) (left right : Tree)

def valid (n q : Nat) (l h : Nat → Nat) : Tree → Bool
  | .empty i => decide (i < n) && decide (h i ≤ l i)
  | .angle a len => decide (2 ≤ len) && decide (a+len ≤ n) &&
      decide (budget < score q l h a len)
  | .split i m left right => decide (i < n) &&
      valid n q l (hiCut h i m) left && valid n q (loCut l i m) h right

theorem valid_sound (n q : Nat) (x : Nat → Nat)
    (sx : Sorted n x) (bx : AngleBudget n q x)
    (t : Tree) (l h : Nat → Nat) (hx : InBox n l h x) (sh : Sorted n h)
    (hvalid : valid n q l h t = true) : False := by
  induction t generalizing l h with
  | empty i =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have hi := hx i hvalid.1
    omega
  | angle a len =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have ht := bx l h hx sh a len hvalid.1.1 hvalid.1.2
    omega
  | split i m left right il ir =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    by_cases hm : x i < m
    · exact il l (hiCut h i m) (in_lo_half n l h x i m sx hx hvalid.1.1 hm)
          (hiCut_sorted n h i m sh) hvalid.1.2
    · exact ir (loCut l i m) h (in_hi_half n l h x i m sx hx (by omega))
          sh hvalid.2

def minNoCenter (i : Nat) : Nat := if i = 0 then 23 else 40

abbrev Point := Int × Int

/-- The coordinates are in the basis (1,0),(0,sqrt 3), and doubled. -/
def orbit (x y : Int) : List Point :=
  [(2*x,2*y),(-x-3*y,x-y),(-x+3*y,-x-y)]

def rotNumerator (p : Point) : Point := (-p.1 - 3*p.2, p.1 - p.2)
def twice (p : Point) : Point := (2*p.1,2*p.2)

theorem orbit_rotate0 (x y : Int) :
    rotNumerator (2*x,2*y) = twice (-x-3*y,x-y) := by
  apply Prod.ext <;> simp only [rotNumerator, twice] <;> omega

theorem orbit_rotate1 (x y : Int) :
    rotNumerator (-x-3*y,x-y) = twice (-x+3*y,-x-y) := by
  apply Prod.ext <;> simp only [rotNumerator, twice] <;> omega

theorem orbit_rotate2 (x y : Int) :
    rotNumerator (-x+3*y,-x-y) = twice (2*x,2*y) := by
  apply Prod.ext <;> simp only [rotNumerator, twice] <;> omega

def qNorm (p : Point) : Int := p.1^2+3*p.2^2
def qDist (p q : Point) : Int := qNorm (p.1-q.1,p.2-q.2)

def goodList (rmax dmin : Int) : List Point → Bool
  | [] => true
  | p::ps => decide (qNorm p ≤ rmax) &&
      ps.all (fun q => decide (dmin ≤ qDist p q)) && goodList rmax dmin ps

theorem count_add_center (n : Nat) : (3*n+1)%3 = 1 := by omega
theorem count_no_center (n : Nat) : (3*n)%3 = 0 := by omega

theorem one_inner_corner (q : Nat) (x y : Int)
    (hx : 23*(q:Int) ≤ 20*x ∧ x < 2*(q:Int))
    (hy : 23*(q:Int) ≤ 20*y ∧ y < 2*(q:Int)) :
    0 ≤ x ∧ 0 ≤ y := by omega

#print axioms bisect_ok
#print axioms angle_ok
#print axioms angle_cap
#print axioms hiCut_sorted
#print axioms in_lo_half
#print axioms in_hi_half
#print axioms valid_sound
#print axioms orbit_rotate0
#print axioms orbit_rotate1
#print axioms orbit_rotate2
#print axioms count_add_center
#print axioms count_no_center


set_option maxRecDepth 100000
set_option maxHeartbeats 0

def centeredCertificate : Tree :=
  (.split 0 101 (.split 1 101 (.split 2 41 (.angle 0 3) (.split 0 100 (.split 1 100 (.split 2 42 (.angle 0 3) (.split 0 99 (.split 1 99 (.split 2 43 (.angle 0 3) (.split 0 98 (.split 1 98 (.split 2 44 (.angle 0 3) (.split 0 97 (.split 1 97 (.split 2 45 (.angle 0 3) (.split 0 96 (.split 1 96 (.split 2 46 (.angle 0 3) (.split 0 95 (.split 1 95 (.split 2 47 (.angle 0 3) (.split 0 94 (.split 1 94 (.split 2 48 (.angle 0 3) (.split 0 93 (.split 1 93 (.split 2 49 (.angle 0 3) (.split 0 92 (.split 1 92 (.split 2 50 (.angle 0 3) (.split 0 91 (.split 1 91 (.split 2 51 (.angle 0 3) (.split 0 90 (.split 1 90 (.split 2 52 (.angle 0 3) (.split 0 89 (.split 1 89 (.split 2 53 (.angle 0 3) (.split 0 88 (.split 1 88 (.split 2 54 (.angle 0 3) (.split 0 87 (.split 1 87 (.split 2 55 (.angle 0 3) (.split 0 86 (.split 1 86 (.split 2 56 (.angle 0 3) (.split 0 85 (.split 1 85 (.split 2 57 (.angle 0 3) (.split 0 84 (.split 1 84 (.split 2 58 (.angle 0 3) (.split 0 83 (.split 1 83 (.split 2 101 (.split 3 59 (.angle 0 4) (.split 0 82 (.split 1 82 (.split 2 100 (.split 3 60 (.angle 0 4) (.split 0 81 (.split 1 81 (.split 2 99 (.split 3 61 (.angle 0 4) (.split 0 80 (.split 1 80 (.split 2 98 (.split 3 62 (.angle 0 4) (.split 0 79 (.split 1 79 (.split 2 97 (.split 3 63 (.angle 0 4) (.split 0 78 (.split 1 78 (.split 2 96 (.split 3 64 (.angle 0 4) (.split 0 77 (.split 1 77 (.split 2 95 (.split 3 65 (.angle 0 4) (.split 0 76 (.split 1 76 (.split 2 94 (.split 3 66 (.angle 0 4) (.split 0 75 (.split 1 75 (.split 2 93 (.split 3 67 (.angle 0 4) (.split 0 74 (.split 1 74 (.split 2 92 (.split 3 68 (.angle 0 4) (.split 0 73 (.split 1 73 (.split 2 91 (.split 3 69 (.angle 0 4) (.split 0 72 (.split 1 72 (.split 2 90 (.split 3 101 (.split 4 70 (.angle 0 6) (.split 0 71 (.split 1 71 (.split 2 89 (.split 3 100 (.split 4 71 (.angle 0 6) (.split 0 70 (.split 1 70 (.split 2 88 (.split 3 99 (.split 4 72 (.angle 0 5) (.split 0 69 (.split 1 69 (.split 2 87 (.split 3 98 (.split 4 73 (.angle 0 5) (.split 0 68 (.split 1 68 (.split 2 86 (.split 3 97 (.split 4 74 (.angle 0 5) (.split 0 67 (.split 1 67 (.split 2 85 (.split 3 96 (.split 4 101 (.split 5 75 (.angle 0 8) (.split 0 66 (.split 2 84 (.split 3 95 (.split 4 100 (.split 5 76 (.angle 0 8) (.split 2 83 (.split 3 94 (.split 4 99 (.split 5 77 (.angle 0 8) (.split 2 82 (.split 3 93 (.split 4 98 (.split 6 78 (.angle 0 9) (.split 2 81 (.split 3 92 (.split 4 97 (.split 6 79 (.angle 0 9) (.split 2 80 (.split 3 91 (.split 4 96 (.split 6 80 (.angle 0 9) (.split 2 79 (.split 3 90 (.split 4 95 (.split 6 81 (.angle 0 9) (.split 2 78 (.split 3 89 (.split 4 94 (.split 6 82 (.angle 0 9) (.split 2 77 (.split 3 88 (.split 0 65 (.split 4 93 (.split 0 64 (.split 6 83 (.angle 0 9) (.split 2 76 (.split 3 87 (.split 0 63 (.split 4 92 (.split 6 84 (.angle 0 9) (.split 2 75 (.split 0 62 (.split 3 86 (.split 4 91 (.split 0 61 (.split 6 85 (.angle 0 9) (.split 2 74 (.split 3 85 (.split 0 60 (.split 4 90 (.split 0 59 (.split 6 86 (.angle 0 9) (.split 2 73 (.split 3 84 (.split 0 58 (.split 4 89 (.split 6 87 (.angle 0 9) (.split 2 72 (.split 0 57 (.split 3 83 (.split 4 88 (.split 0 56 (.split 6 88 (.angle 0 9) (.split 2 59 (.angle 0 3) (.split 3 82 (.split 0 55 (.split 4 87 (.split 6 89 (.angle 3 6) (.split 2 71 (.split 0 54 (.split 3 81 (.split 4 86 (.split 0 53 (.split 6 90 (.angle 3 6) (.split 2 60 (.angle 0 3) (.split 3 80 (.split 0 52 (.split 4 85 (.split 7 91 (.angle 1 8) (.split 2 70 (.split 3 79 (.split 0 51 (.split 7 92 (.angle 1 8) (.split 2 69 (.split 3 78 (.split 0 50 (.split 7 93 (.angle 1 8) (.split 2 68 (.split 1 41 (.angle 0 3) (.split 1 42 (.angle 0 3) (.split 5 78 (.angle 0 7) (.split 4 75 (.angle 0 5) (.split 6 91 (.angle 3 6) (.split 6 92 (.angle 3 6) (.split 0 49 (.split 3 70 (.angle 0 4) (.split 1 66 (.split 4 84 (.split 6 93 (.angle 3 6) (.split 4 83 (.split 6 94 (.angle 3 6) (.split 2 67 (.split 1 43 (.angle 0 3) (.split 5 79 (.angle 0 7) (.split 1 44 (.angle 0 3) (.split 5 80 (.angle 0 7) (.split 3 71 (.angle 0 4) (.split 4 82 (.split 0 48 (.split 6 95 (.angle 3 6) (.split 2 66 (.split 1 45 (.angle 0 3) (.split 1 46 (.angle 0 3) (.split 5 81 (.angle 0 7) (.split 3 72 (.angle 0 4) (.split 4 76 (.angle 0 5) (.split 5 101 (.split 5 100 (.split 1 65 (.split 5 99 (.split 5 98 (.split 5 97 (.split 5 96 (.split 1 64 (.split 5 95 (.split 1 63 (.split 5 94 (.split 1 62 (.split 5 93 (.split 1 61 (.split 5 92 (.split 1 60 (.split 1 59 (.split 5 91 (.split 1 58 (.split 5 90 (.split 1 57 (.split 5 89 (.split 1 56 (.split 0 47 (.split 5 88 (.split 1 55 (.split 5 87 (.split 1 54 (.split 1 53 (.split 6 96 (.angle 3 6) (.split 2 61 (.angle 0 3) (.split 3 73 (.angle 0 4) (.split 4 81 (.split 5 86 (.split 1 52 (.split 1 51 (.split 6 97 (.angle 3 6) (.split 2 62 (.angle 0 3) (.split 3 77 (.split 0 46 (.split 0 45 (.split 4 80 (.split 5 82 (.angle 0 7) (.angle 3 6)) (.angle 3 6)) (.angle 0 4)) (.angle 0 5)) (.angle 3 6)))) (.angle 0 7)) (.angle 0 7)) (.angle 3 6)) (.angle 3 6))))) (.angle 0 7)) (.angle 0 7)) (.angle 3 6)) (.angle 0 7)) (.angle 3 6)) (.angle 0 4)) (.angle 0 7)) (.angle 3 6)) (.angle 0 7)) (.angle 3 6)) (.angle 0 7)) (.angle 3 6)) (.angle 0 7)) (.angle 0 7)) (.angle 3 6)) (.angle 0 7)) (.angle 3 6)) (.angle 0 7)) (.angle 3 6)) (.angle 0 7)) (.angle 3 6)) (.angle 0 7)) (.angle 3 6)) (.angle 3 6)) (.angle 3 6)) (.angle 3 6)) (.angle 1 8)) (.angle 3 6)) (.angle 3 6))))))) (.angle 2 7))) (.angle 0 5)) (.angle 3 6))))))) (.angle 2 7))) (.angle 3 6))) (.angle 3 6)) (.angle 1 8))) (.angle 0 4)))))))) (.angle 2 7))) (.angle 0 5)) (.angle 3 6)) (.angle 2 7))) (.angle 0 5)) (.angle 3 6)) (.angle 2 7))) (.angle 3 6)) (.angle 0 5)) (.angle 3 6)))) (.angle 0 5)) (.angle 3 6)) (.angle 3 6)) (.angle 0 5)) (.angle 2 7))) (.angle 3 6)) (.angle 0 5)) (.angle 3 6)))) (.angle 0 5)) (.angle 3 6)) (.angle 3 6)) (.angle 0 5)) (.angle 2 7))) (.angle 3 6)) (.angle 0 5)) (.angle 3 6)) (.angle 2 7))) (.angle 0 5)) (.angle 3 6)) (.angle 0 5)) (.angle 3 6)) (.angle 2 7))) (.angle 0 5)) (.angle 3 6)) (.angle 3 6)) (.angle 0 5)) (.angle 2 7))) (.angle 3 6)) (.angle 0 5)) (.angle 3 6)) (.angle 2 7))) (.angle 0 5)) (.angle 3 6)) (.angle 0 5)) (.angle 3 6)) (.angle 1 8))) (.angle 3 6)) (.angle 3 6)) (.angle 1 8))) (.angle 3 6)) (.angle 3 6)) (.angle 1 8))) (.angle 3 6)) (.angle 3 6)) (.angle 1 8))) (.angle 3 6)) (.angle 3 6)) (.angle 1 8))) (.angle 3 6)) (.angle 3 6)) (.angle 1 8))) (.angle 3 6)) (.angle 3 6)) (.angle 1 8))) (.angle 3 6)) (.angle 3 6)) (.angle 1 8)) (.angle 0 9))) (.angle 3 6)) (.angle 3 6)) (.angle 1 8)) (.angle 1 8)) (.angle 0 9))) (.angle 3 6)) (.angle 1 8)) (.angle 1 8)) (.angle 0 9))) (.angle 3 6)) (.angle 1 8)) (.angle 1 8)) (.angle 0 9))) (.angle 3 6)) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 3 6)) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 3 6)) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 1 8)) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))) (.angle 0 9)) (.angle 0 9))

def noncenterCertificate : Tree :=
  (.split 0 103 (.split 0 102 (.split 0 101 (.split 0 100 (.split 0 99 (.split 0 98 (.split 0 97 (.split 0 96 (.split 0 95 (.split 0 94 (.split 0 93 (.split 0 92 (.split 0 91 (.split 0 90 (.split 0 89 (.split 0 88 (.split 0 87 (.split 0 86 (.split 1 103 (.split 2 41 (.angle 0 3) (.split 0 85 (.split 1 102 (.split 2 42 (.angle 0 3) (.split 0 84 (.split 1 101 (.split 2 43 (.angle 0 3) (.split 0 83 (.split 1 100 (.split 2 44 (.angle 0 3) (.split 0 82 (.split 1 99 (.split 2 45 (.angle 0 3) (.split 0 81 (.split 1 98 (.split 2 46 (.angle 0 3) (.split 0 80 (.split 1 97 (.split 2 47 (.angle 0 3) (.split 0 79 (.split 1 96 (.split 2 48 (.angle 0 3) (.split 0 78 (.split 1 95 (.split 2 49 (.angle 0 3) (.split 0 77 (.split 1 94 (.split 2 50 (.angle 0 3) (.split 0 76 (.split 1 93 (.split 2 51 (.angle 0 3) (.split 0 75 (.split 1 92 (.split 2 52 (.angle 0 3) (.split 0 74 (.split 1 91 (.split 2 53 (.angle 0 3) (.split 0 73 (.split 1 90 (.split 2 54 (.angle 0 3) (.split 0 72 (.split 1 89 (.split 2 55 (.angle 0 3) (.split 0 71 (.split 1 88 (.split 2 103 (.split 3 56 (.angle 0 5) (.split 0 70 (.split 1 87 (.split 2 102 (.split 3 57 (.angle 0 5) (.split 0 69 (.split 1 86 (.split 2 101 (.split 3 58 (.angle 0 5) (.split 1 85 (.split 2 100 (.split 3 59 (.angle 0 4) (.split 1 84 (.split 2 99 (.split 3 60 (.angle 0 4) (.split 1 83 (.split 2 98 (.split 3 103 (.split 4 61 (.angle 0 6) (.split 1 82 (.split 2 97 (.split 3 102 (.split 4 62 (.angle 0 6) (.split 1 81 (.split 2 96 (.split 3 101 (.split 4 63 (.angle 0 6) (.split 1 80 (.split 2 95 (.split 3 100 (.split 4 64 (.angle 0 6) (.split 1 79 (.split 2 94 (.split 3 99 (.split 4 65 (.angle 0 6) (.split 1 78 (.split 2 93 (.split 3 98 (.split 4 66 (.angle 0 6) (.split 1 77 (.split 2 92 (.split 3 97 (.split 4 67 (.angle 0 6) (.split 1 76 (.split 2 91 (.split 3 96 (.split 4 68 (.angle 0 6) (.split 1 75 (.split 2 90 (.split 3 95 (.split 4 69 (.angle 0 6) (.split 0 68 (.split 1 74 (.split 2 89 (.split 3 94 (.split 4 70 (.angle 0 6) (.split 1 73 (.split 2 88 (.split 3 93 (.split 4 71 (.angle 0 6) (.split 1 72 (.split 2 87 (.split 3 92 (.split 4 103 (.split 5 72 (.angle 0 8) (.split 1 71 (.split 2 86 (.split 3 91 (.split 4 102 (.split 5 73 (.angle 0 8) (.split 1 70 (.split 2 85 (.split 3 90 (.split 4 101 (.split 5 74 (.angle 0 8) (.split 1 69 (.split 2 84 (.split 3 89 (.split 4 100 (.split 5 75 (.angle 0 8) (.split 1 68 (.split 2 83 (.split 3 88 (.split 4 99 (.split 5 76 (.angle 0 8) (.split 2 82 (.split 3 87 (.split 4 98 (.split 5 77 (.angle 0 7) (.split 2 81 (.split 3 86 (.split 4 97 (.split 6 78 (.angle 0 9) (.split 2 80 (.split 0 67 (.split 3 85 (.split 4 96 (.split 0 66 (.split 6 79 (.angle 0 9) (.split 2 79 (.split 0 65 (.split 3 84 (.split 4 95 (.split 0 64 (.split 6 80 (.angle 0 9) (.split 2 78 (.split 3 83 (.split 0 63 (.split 4 94 (.split 0 62 (.split 6 81 (.angle 0 9) (.split 2 77 (.split 3 82 (.split 0 61 (.split 4 93 (.split 0 60 (.split 6 82 (.angle 0 9) (.split 2 76 (.split 3 81 (.split 4 92 (.split 0 59 (.split 6 83 (.angle 0 9) (.split 2 75 (.split 3 80 (.split 0 58 (.split 4 91 (.split 0 57 (.split 6 84 (.angle 0 9) (.split 2 74 (.split 3 79 (.split 0 56 (.split 0 55 (.split 4 90 (.split 6 85 (.angle 0 9) (.split 2 73 (.split 0 54 (.split 3 78 (.split 0 53 (.split 4 89 (.split 7 86 (.angle 0 10) (.split 2 72 (.split 0 52 (.split 3 77 (.split 0 51 (.split 4 88 (.split 7 87 (.angle 0 10) (.split 2 71 (.split 0 50 (.split 3 76 (.split 0 49 (.split 4 87 (.split 7 88 (.angle 0 10) (.split 2 70 (.split 0 48 (.split 3 75 (.split 0 47 (.split 4 86 (.split 7 89 (.angle 0 10) (.split 2 69 (.split 0 46 (.split 3 74 (.split 0 45 (.split 4 85 (.split 7 90 (.angle 0 10) (.split 3 73 (.split 0 44 (.split 4 84 (.split 1 67 (.split 1 66 (.split 1 65 (.split 8 91 (.angle 1 9) (.split 3 72 (.split 1 64 (.split 0 43 (.split 4 83 (.split 1 63 (.split 1 62 (.split 1 61 (.split 8 92 (.angle 1 9) (.split 3 71 (.split 0 42 (.split 4 82 (.split 1 60 (.split 1 59 (.split 8 93 (.angle 1 9) (.split 4 81 (.split 1 58 (.split 1 57 (.split 8 94 (.angle 2 8) (.split 4 80 (.split 6 86 (.angle 0 9) (.split 1 56 (.split 1 55 (.split 8 95 (.angle 2 8) (.split 4 79 (.split 1 54 (.split 1 53 (.split 8 96 (.angle 4 6) (.split 4 78 (.split 0 41 (.split 1 52 (.split 1 51 (.split 8 97 (.angle 4 6) (.split 8 98 (.angle 4 6) (.split 8 99 (.angle 4 6) (.split 9 100 (.angle 4 6) (.split 9 101 (.angle 4 6) (.split 5 90 (.split 0 32 (.split 1 41 (.angle 0 2) (.split 5 78 (.angle 0 7) (.split 1 42 (.angle 0 2) (.split 5 79 (.angle 0 7) (.split 7 91 (.angle 4 6) (.split 7 92 (.angle 4 6) (.split 3 70 (.split 1 43 (.angle 0 2) (.split 5 80 (.angle 0 7) (.split 7 93 (.angle 4 6) (.split 1 44 (.angle 0 2) (.split 5 81 (.angle 0 7) (.split 7 94 (.angle 4 6) (.split 4 72 (.angle 0 6) (.split 2 68 (.split 3 69 (.split 7 95 (.angle 4 6) (.split 5 89 (.split 7 96 (.angle 4 6) (.split 5 88 (.split 7 97 (.angle 4 6) (.split 1 50 (.split 2 56 (.angle 0 3) (.split 7 98 (.angle 4 6) (.split 4 73 (.angle 0 6) (.split 3 68 (.split 5 87 (.split 5 86 (.split 6 87 (.angle 0 9) (.split 7 99 (.angle 4 6) (.split 4 74 (.angle 0 6) (.split 6 103 (.split 6 102 (.split 6 101 (.split 6 100 (.split 6 99 (.split 2 67 (.split 6 98 (.split 6 97 (.split 6 96 (.split 2 66 (.split 6 95 (.split 2 65 (.split 3 67 (.split 6 94 (.split 2 64 (.split 0 31 (.split 6 93 (.split 2 63 (.split 1 45 (.angle 0 2) (.split 3 61 (.angle 0 6) (.split 6 92 (.split 2 62 (.split 1 49 (.split 5 82 (.angle 0 7) (.angle 4 6)) (.angle 0 7)) (.angle 0 9)) (.angle 4 6)))) (.angle 0 9)) (.angle 4 6)) (.angle 0 4)) (.angle 0 9)) (.angle 4 6)) (.angle 3 7)) (.angle 0 9)) (.angle 4 6)) (.angle 0 9)) (.angle 4 6)) (.angle 4 6)) (.angle 4 6)) (.angle 2 8)) (.angle 4 6)) (.angle 4 6)) (.angle 4 6)) (.angle 4 6)) (.angle 4 6))))) (.angle 4 6)) (.angle 4 6)) (.angle 3 7))))) (.angle 0 6))) (.angle 4 6))) (.angle 4 6))) (.angle 3 7)) (.angle 2 8))))))))) (.angle 3 7)))))))) (.split 2 56 (.angle 0 3) (.split 7 91 (.angle 0 10) (.split 2 57 (.angle 0 3) (.split 6 87 (.angle 0 9) (.split 2 58 (.angle 0 3) (.split 5 78 (.angle 0 8) (.split 7 92 (.angle 0 10) (.split 2 59 (.angle 0 3) (.split 3 61 (.angle 0 4) (.split 6 88 (.angle 0 9) (.split 7 93 (.angle 0 10) (.split 2 60 (.angle 0 3) (.split 5 79 (.angle 0 8) (.split 3 62 (.angle 0 4) (.split 3 63 (.angle 0 4) (.split 6 89 (.angle 0 9) (.split 7 94 (.angle 0 10) (.split 3 64 (.angle 0 4) (.split 3 65 (.angle 0 4) (.split 4 77 (.split 1 50 (.split 1 49 (.split 0 40 (.split 2 61 (.angle 0 3) (.split 6 90 (.angle 0 9) (.split 5 80 (.angle 0 8) (.split 7 95 (.angle 0 10) (.split 3 66 (.angle 0 4) (.split 4 76 (.split 1 48 (.split 0 39 (.split 3 70 (.split 1 47 (.split 4 75 (.split 5 81 (.angle 0 8) (.split 7 96 (.angle 3 7) (.split 0 38 (.split 1 41 (.angle 0 2) (.split 0 37 (.split 1 42 (.angle 0 2) (.split 1 46 (.split 2 62 (.angle 0 3) (.split 6 91 (.angle 0 9) (.split 8 100 (.angle 3 7) (.split 4 72 (.angle 0 6) (.split 5 89 (.split 6 92 (.angle 0 9) (.split 5 88 (.split 7 97 (.angle 3 7) (.split 2 68 (.split 5 87 (.split 6 93 (.angle 0 9) (.split 7 98 (.angle 4 6) (.split 3 69 (.split 5 82 (.angle 0 8) (.split 7 99 (.angle 4 6) (.split 1 45 (.split 8 101 (.angle 3 7) (.split 4 73 (.angle 0 6) (.split 6 94 (.angle 4 6) (.split 6 95 (.angle 4 6) (.split 6 96 (.angle 4 6) (.split 6 97 (.angle 4 6) (.split 6 98 (.angle 4 6) (.split 6 99 (.angle 4 6) (.split 5 86 (.split 6 100 (.angle 4 6) (.split 5 85 (.split 7 101 (.angle 4 6) (.split 3 68 (.split 2 63 (.angle 0 4) (.split 0 36 (.split 1 43 (.angle 0 2) (.split 0 35 (.split 5 84 (.split 7 102 (.angle 4 6) (.split 4 74 (.angle 0 6) (.angle 4 6))) (.angle 4 6)) (.angle 0 4))) (.angle 0 4))) (.angle 3 7))) (.angle 4 6))) (.angle 4 6)))))))))) (.angle 0 6)))) (.angle 3 7)))) (.angle 4 6)) (.angle 2 8))) (.angle 4 6))) (.angle 4 6)))))) (.angle 0 6))) (.angle 0 5))) (.angle 0 5)))) (.angle 4 6)) (.angle 0 6)) (.angle 3 7)) (.angle 0 5)) (.angle 0 6)) (.angle 4 6))))))) (.angle 0 5)) (.angle 0 6)) (.angle 0 6)) (.angle 4 6)))))))))))))))))))))) (.split 2 68 (.split 7 91 (.angle 4 6) (.split 7 92 (.angle 4 6) (.split 7 93 (.angle 4 6) (.split 3 70 (.split 0 40 (.split 1 50 (.split 2 56 (.angle 0 3) (.split 7 94 (.angle 4 6) (.split 3 69 (.split 0 39 (.split 0 38 (.split 1 41 (.angle 0 2) (.split 7 95 (.angle 4 6) (.split 3 68 (.split 0 37 (.split 0 36 (.split 1 42 (.angle 0 2) (.split 7 96 (.angle 4 6) (.split 1 43 (.angle 0 2) (.split 0 35 (.split 7 97 (.angle 4 6) (.split 4 72 (.angle 0 6) (.angle 4 6))) (.angle 0 4))))) (.angle 0 4)) (.angle 0 4)) (.angle 3 7)))) (.angle 0 4)) (.angle 0 4)) (.angle 3 7)))) (.angle 0 6)) (.angle 0 4)) (.angle 3 7))))) (.angle 2 8)))))))) (.angle 0 6)) (.angle 0 6)) (.angle 0 5)) (.angle 4 6))) (.angle 0 6)) (.angle 0 6)) (.angle 4 6))) (.angle 0 6)) (.angle 0 6))) (.angle 4 6))) (.angle 0 6)) (.angle 0 6)) (.angle 4 6))) (.angle 0 6)) (.angle 0 6)) (.angle 4 6)) (.angle 0 4)) (.angle 3 7))) (.angle 0 6)) (.angle 0 6)) (.angle 0 6)) (.angle 4 6)) (.angle 0 4)) (.angle 0 6)) (.angle 3 7))) (.angle 0 6)) (.angle 0 6)) (.angle 0 6)) (.angle 4 6)) (.angle 0 4)) (.angle 3 7))) (.angle 4 6)) (.angle 0 4)) (.angle 3 7)) (.angle 0 4)) (.angle 2 8))) (.angle 4 6)) (.angle 0 4)) (.angle 3 7)) (.angle 0 4)) (.angle 2 8))) (.angle 4 6)) (.angle 0 4)) (.angle 3 7)) (.angle 0 4)) (.angle 2 8))) (.angle 4 6)) (.angle 0 4)) (.angle 3 7)) (.angle 0 4)) (.angle 2 8))) (.angle 4 6)) (.angle 0 4)) (.angle 3 7)) (.angle 0 4)) (.angle 1 9))) (.angle 4 6)) (.angle 0 4)) (.angle 0 4)) (.angle 3 7)) (.angle 1 9))) (.angle 0 5)) (.angle 4 6)) (.angle 0 5)) (.angle 2 8)) (.angle 1 9))) (.angle 0 5)) (.angle 4 6)) (.angle 2 8)) (.angle 1 9))) (.angle 0 5)) (.angle 4 6)) (.angle 0 5)) (.angle 2 8)) (.angle 1 9))) (.angle 0 5)) (.angle 4 6)) (.angle 0 5)) (.angle 2 8)) (.angle 1 9))) (.angle 0 5)) (.angle 4 6)) (.angle 2 8)) (.angle 0 5)) (.angle 1 9))) (.angle 0 5)) (.angle 4 6)) (.angle 2 8)) (.angle 0 5)) (.angle 0 10))) (.angle 4 6)) (.angle 2 8)) (.angle 0 10))) (.angle 4 6)) (.angle 2 8)) (.angle 0 10))) (.angle 4 6)) (.angle 2 8)) (.angle 0 10)) (.angle 1 9))) (.angle 4 6)) (.angle 2 8)) (.angle 0 10)) (.angle 1 9))) (.angle 4 6)) (.angle 2 8)) (.angle 0 10)) (.angle 1 9))) (.angle 4 6)) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 4 6)) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 2 8)) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10))) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10)) (.angle 0 10))

theorem centeredValidated : valid 9 20 (fun _ => 40) (fun _ => 102) centeredCertificate = true := by
  decide +kernel

theorem noncenterValidated : valid 10 20 minNoCenter (fun _ => 104) noncenterCertificate = true := by
  decide +kernel

theorem centeredProfileImpossible (x : Nat → Nat) (sx : Sorted 9 x)
    (hx : InBox 9 (fun _ => 40) (fun _ => 102) x) (bx : AngleBudget 9 20 x) : False :=
  valid_sound 9 20 x sx bx centeredCertificate _ _ hx (by intro i j hij hj; exact Nat.le_refl _) centeredValidated

theorem noncenterProfileImpossible (x : Nat → Nat) (sx : Sorted 10 x)
    (hx : InBox 10 minNoCenter (fun _ => 104) x) (bx : AngleBudget 10 20 x) : False :=
  valid_sound 10 20 x sx bx noncenterCertificate _ _ hx (by intro i j hij hj; exact Nat.le_refl _) noncenterValidated

def rep27 : List Point := [(2934045,0),(4651308,905491),(2230463,1081445),(3638979,1901950),(2021987,2582375),(613470,1761871),(-23884,666824),(-136432,2832890),(-2083240,2566094)]
def rep25 : List Point := [(4884466,0),(4469252,1137804),(2564999,759202),(3294202,2082165),(1077974,1543411),(1559092,2672529),(-441086,2808526),(-922203,1679408)]

def witness27 : List Point := rep27.flatMap (fun p => orbit p.1 p.2)
def witness25 : List Point := (0,0)::rep25.flatMap (fun p => orbit p.1 p.2)

theorem witness27_size : witness27.length = 27 := by decide
theorem witness25_size : witness25.length = 25 := by decide

theorem witness27_checks : goodList 96377653400176 16014389979196 witness27 = true := by decide +kernel
theorem witness25_checks : goodList 95432046949696 16224774333424 witness25 = true := by decide +kernel

theorem strict27_margin : (96377653400176 : Int) < 9820000^2 ∧ (4000000^2 : Int) < 16014389979196 := by decide
theorem strict25_margin : (95432046949696 : Int) < 9820000^2 ∧ (4000000^2 : Int) < 16224774333424 := by decide

#print axioms centeredValidated
#print axioms noncenterValidated
#print axioms centeredProfileImpossible
#print axioms noncenterProfileImpossible
#print axioms witness27_size
#print axioms witness25_size
#print axioms witness27_checks
#print axioms witness25_checks
#print axioms strict27_margin
#print axioms strict25_margin

end A023393Threefold
