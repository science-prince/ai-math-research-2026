import Init
/-!
Integer core of a polar packing obstruction. The independent continuum-to-grid
and actual tree search are outside this file. Index order is encoded by wrap.
-/
namespace Polar
abbrev Mat (I : Type) := I → I → Int
variable {I : Type}

structure Ring (I : Type) where
  full : Int
  marks : Int
  step : Int
  stepPos : 0 < step
  reach : I → Int
  wraps : I → I → Bool
  opp : ∀ i j, i ≠ j → wraps i j = ! wraps j i

def over (R : Ring I) (t : Int) (i j : I) := if R.wraps i j then t else 0
def leg (R : Ring I) (t : Int) (y : I → Int) (i j : I) :=
  y j - y i + over R t i j

theorem complement (R : Ring I) (t : Int) (y : I → Int) {i j : I} (hne : i ≠ j) :
    leg R t y i j + leg R t y j i = t := by
  unfold leg over
  rw [R.opp i j hne]
  cases R.wraps j i <;> simp <;> omega

/-- A concrete placement certificate for the markers strictly in the order gap.
Positions may tie when allowed; the indexing fixes how ties are handled. -/
structure Fits (len count a b d : Int) where
  n : Nat
  countEq : count = (n : Int) + 1
  pos : Nat → Int
  enter : a ≤ pos 0
  leave : pos n + b ≤ len
  step : ∀ k, k < n → pos k + d ≤ pos (k+1)

theorem span {len count a b d : Int} (f : Fits len count a b d) :
    a + b + (count - 1) * d ≤ len := by
  have g (k : Nat) (h : k ≤ f.n) : a + (k : Int) * d ≤ f.pos k := by
    induction k with
    | zero => simpa using f.enter
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := f.step k (by omega)
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have h := g f.n (by omega)
  have ht : count - 1 = (f.n : Int) := by have := f.countEq; omega
  rw [ht]
  have := f.leave
  omega

structure Witness (R : Ring I) where
  x : I → Int
  y : I → Int
  angleBox : ∀ i j, leg R R.full x i j ≤ R.full
  countBox : ∀ i j, 0 ≤ leg R R.marks y i j ∧ leg R R.marks y i j ≤ R.marks
  ordered : ∀ i j, i ≠ j → 0 < leg R R.marks y i j →
    Fits (leg R R.full x i j) (leg R R.marks y i j) (R.reach i) (R.reach j) R.step

/-- Matrix entries bound *signed* coordinate differences from below. -/
structure Bounds (I : Type) where
  angle : Mat I
  count : Mat I

def Sound {R : Ring I} (w : Witness R) (a : Bounds I) :=
  (∀ i j, a.angle i j ≤ w.x j - w.x i) ∧
  (∀ i j, a.count i j ≤ w.y j - w.y i)

def countFrom (R : Ring I) (a : Bounds I) (i j : I) : Int :=
  let top := R.full - (a.angle i j + over R R.full i j)
  let f := R.reach i + R.reach j
  R.marks - max 0 ((top - f + R.step) / R.step) - over R R.marks i j

def angleFrom (R : Ring I) (a : Bounds I) (i j : I) : Int :=
  let p := a.count i j + over R R.marks i j
  R.reach i + R.reach j + (p - 1) * R.step - over R R.full i j

variable {R : Ring I} {w : Witness R} {a : Bounds I}

theorem countSound (h : Sound w a) {i j : I} (hne : i ≠ j) :
    countFrom R a i j ≤ w.y j - w.y i := by
  let top := R.full - (a.angle i j + over R R.full i j)
  let t := top - (R.reach i + R.reach j) + R.step
  have hi : leg R R.full w.x j i ≤ top := by
    have u := complement R R.full w.x hne
    have v := h.1 i j
    unfold top
    unfold leg at *
    omega
  have hn : leg R R.marks w.y j i ≤ max 0 (t / R.step) := by
    by_cases z : 0 < leg R R.marks w.y j i
    · have zne : j ≠ i := fun e => hne e.symm
      have e := span (w.ordered j i zne z)
      rw [Int.sub_mul, Int.one_mul] at e
      have h' : leg R R.marks w.y j i ≤ t / R.step := by
        apply (Int.le_ediv_iff_mul_le R.stepPos).2
        unfold t
        omega
      omega
    · omega
  have u := complement R R.marks w.y hne
  change R.marks - max 0 (t / R.step) - over R R.marks i j ≤ _
  unfold leg at hn u
  omega

theorem angleSound (h : Sound w a) {i j : I} (hne : i ≠ j)
    (hp : 0 < a.count i j + over R R.marks i j) :
    angleFrom R a i j ≤ w.x j - w.x i := by
  have hq : a.count i j + over R R.marks i j ≤ leg R R.marks w.y i j := by
    have := h.2 i j
    unfold leg
    omega
  have s := span (w.ordered i j hne (by omega))
  have v := Int.mul_le_mul_of_nonneg_right (Int.sub_le_sub_right hq 1) (Int.le_of_lt R.stepPos)
  unfold angleFrom
  dsimp only
  unfold leg at *
  omega

/-- Single steps permit in-place matrix updates, in any traversal order. -/
inductive Step (I : Type) where
  | angleVia (i k j : I)
  | countVia (i k j : I)
  | forceCount (i j : I)
  | forceAngle (i j : I)

variable [DecidableEq I]

def raiseAt (v : Mat I) (i j : I) (c : Int) : Mat I :=
  fun p q => if p = i ∧ q = j then max (v p q) c else v p q

theorem raiseSound {v : Mat I} {i j : I} {c : Int} {z : I → Int}
    (hv : ∀ p q, v p q ≤ z q - z p) (hc : c ≤ z j - z i) :
    ∀ p q, raiseAt v i j c p q ≤ z q - z p := by
  intro p q
  unfold raiseAt
  split
  · next e => obtain ⟨rfl,rfl⟩ := e; exact Int.max_le.mpr ⟨hv _ _,hc⟩
  · exact hv p q

def update (R : Ring I) (v : Bounds I) (op : Step I) : Bounds I :=
  match op with
  | .angleVia i k j => {v with angle := raiseAt v.angle i j (v.angle i k + v.angle k j)}
  | .countVia i k j => {v with count := raiseAt v.count i j (v.count i k + v.count k j)}
  | .forceCount i j =>
      if i ≠ j then {v with count := raiseAt v.count i j (countFrom R v i j)} else v
  | .forceAngle i j =>
      if i ≠ j ∧ 0 < v.count i j + over R R.marks i j then
        {v with angle := raiseAt v.angle i j (angleFrom R v i j)}
      else v

theorem updateSound (op : Step I) (h : Sound w a) : Sound w (update R a op) := by
  cases op with
  | angleVia i k j =>
    exact ⟨raiseSound h.1 (by have := h.1 i k; have := h.1 k j; omega),h.2⟩
  | countVia i k j =>
    exact ⟨h.1,raiseSound h.2 (by have := h.2 i k; have := h.2 k j; omega)⟩
  | forceCount i j =>
    simp only [update]
    split
    · next z => exact ⟨h.1,raiseSound h.2 (countSound h z)⟩
    · exact h
  | forceAngle i j =>
    simp only [update]
    split
    · next z => exact ⟨raiseSound h.1 (angleSound h z.1 z.2),h.2⟩
    · exact h

theorem scanSound (ops : List (Step I)) (h : Sound w a) :
    Sound w (ops.foldl (update R) a) := by
  induction ops generalizing a with
  | nil => exact h
  | cons t ts ih => exact ih (updateSound t h)

def Reject (R : Ring I) (v : Bounds I) :=
  ∃ i j, 0 < v.angle i j + v.angle j i ∨ 0 < v.count i j + v.count j i ∨
         R.full < v.angle i j + over R R.full i j ∨ R.marks < v.count i j + over R R.marks i j

theorem rejection {p : Ring I} (a : Bounds I) (ops : List (Step I))
    (fail : Reject p (ops.foldl (update p) a)) : ¬ ∃ y : Witness p, Sound y a := by
  rintro ⟨y,h⟩
  have good := scanSound ops h
  obtain ⟨i,j,hbad⟩ := fail
  have f := good.1 i j
  have g := good.1 j i
  have u := good.2 i j
  have v := good.2 j i
  have gA := y.angleBox i j
  have gB := (y.countBox i j).2
  unfold leg at gA gB
  omega
#print axioms rejection
end Polar
