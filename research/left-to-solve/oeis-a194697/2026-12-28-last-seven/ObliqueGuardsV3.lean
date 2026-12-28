
import Lean
set_option maxHeartbeats 1900000

namespace NarrowObliqueGuard
abbrev P := Int × Int

def ht (p : P) : Int := p.1 + p.2

def room (h : Int) (p : P) : Prop :=
  h < ht p ∧ 2*p.2-p.1 < 2*h ∧ 2*p.1-p.2 < 2*h

def left (h : Int) (p : P) : Prop :=
  p.2 = h+(p.1+1)/2

def right (h : Int) (p : P) : Prop :=
  p.1 = h+(p.2+1)/2

def diagMove (p q : P) : Prop :=
  (q.1 = p.1+1 ∨ q.1=p.1-1) ∧ (q.2=p.2+1 ∨ q.2=p.2-1)

def axisMove (p q : P) : Prop :=
  ((q.1=p.1+1 ∨ q.1=p.1-1) ∧ q.2=p.2) ∨
  (q.1=p.1 ∧ (q.2=p.2+1 ∨ q.2=p.2-1))

def crossA (p q : P) : P := (q.1,p.2)
def crossB (p q : P) : P := (p.1,q.2)

theorem room_pos (h : Int) {p : P} (R : room h p) : 0 < p.1 ∧ 0 < p.2 := by
  unfold room ht at R; omega

theorem crossed_outside (h : Int) {p q : P} (R : room h p) (D : diagMove p q)
    (a : ¬room h (crossA p q)) (b : ¬room h (crossB p q)) (off : p.1 ≠ p.2) :
    (ht (crossA p q)=h ∧ ht (crossB p q)=h) ∨
    (left h (crossA p q) ∧ left h (crossB p q)) ∨
    (right h (crossA p q) ∧ right h (crossB p q)) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [room,ht,crossA,crossB,left,right,diagMove] at *
  rcases D with ⟨j|j,k|k⟩ <;> subst u <;> subst v <;> omega

theorem room_exit_roof (h : Int) {p q : P} (R : room h p)
    (D : diagMove p q ∨ axisMove p q) (Q : ¬room h q) :
    (0≤q.1 ∧ 0≤q.2 ∧ (ht q=h ∨ ht q=h-1)) ∨ left h q ∨ right h q ∨
    (diagMove p q ∧
      ((left h (crossA p q) ∧ left h (crossB p q)) ∨
        (right h (crossA p q) ∧ right h (crossB p q)))) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [room,ht,crossA,crossB,left,right,diagMove,axisMove] at *
  rcases D with D|D
  · rcases D with ⟨j|j,k|k⟩ <;> subst u <;> subst v <;> omega
  · rcases D with ⟨j|j,k⟩|⟨j,k|k⟩ <;> subst u <;> subst v <;> omega

theorem old_left_cross_age {h n : Int} {p q : P}
    (R : room h p) (D : diagMove p q) (K : n < 2*h)
    (reach : p.1 ≤ n ∨ p.2 ≤ n)
    (a : left h (crossA p q)) (b : left h (crossB p q)) :
    0≤(crossA p q).1 ∧ (crossA p q).1 ≤ n ∧
    0≤(crossB p q).1 ∧ (crossB p q).1 ≤ n := by
  have guardY : p.2 ≤ n → p.2 < 2*h := fun e => Int.lt_of_le_of_lt e K
  rcases reach with reach | reach
  all_goals
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    simp only [room,ht,crossA,crossB,left,diagMove] at *
    rcases D with ⟨j|j,k|k⟩ <;> subst u <;> subst v <;> omega

/-- The same age check after reflection. -/
theorem old_right_cross_age {h n : Int} {p q : P}
    (R : room h p) (D : diagMove p q) (K : n < 2*h)
    (reach : p.1 ≤ n ∨ p.2 ≤ n)
    (a : right h (crossA p q)) (b : right h (crossB p q)) :
    0≤(crossA p q).2 ∧ (crossA p q).2 ≤ n ∧
    0≤(crossB p q).2 ∧ (crossB p q).2 ≤ n := by
  have guardX : p.1 ≤ n → p.1 < 2*h := fun e => Int.lt_of_le_of_lt e K
  rcases reach with reach | reach
  all_goals
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    simp only [room,ht,crossA,crossB,right,diagMove] at *
    rcases D with ⟨j|j,k|k⟩ <;> subst u <;> subst v <;> omega

theorem reached_left_roof_age {h n : Int} {q : P} (L : left h q)
    (n0 : n≤2*h) (reach : q.1≤n ∨ q.2≤n) : q.1≤n := by
  simp only [left] at L
  omega

theorem reached_right_roof_age {h n : Int} {q : P} (L : right h q)
    (n0 : n≤2*h) (reach : q.1≤n ∨ q.2≤n) : q.2≤n := by
  simp only [right] at L
  omega

theorem jet_guard {h m : Int} (M : 1≤m) (B : m<h) :
    let p : P := (2*m,h+m)
    let q : P := (2*m+1,h+m-1)
    room h (crossA p q) ∧ room h (crossB p q) ∧ (room h q ∨ right h q) := by
  simp only [room,ht,crossA,crossB,right]
  omega

theorem jet_guard_swap {h m : Int} (M : 1≤m) (B : m<h) :
    let p : P := (h+m,2*m)
    let q : P := (h+m-1,2*m+1)
    room h (crossA p q) ∧ room h (crossB p q) ∧ (room h q ∨ left h q) := by
  simp only [room,ht,crossA,crossB,left]
  omega

#print axioms room_pos
#print axioms crossed_outside
#print axioms room_exit_roof
#print axioms old_left_cross_age
#print axioms old_right_cross_age
#print axioms reached_left_roof_age
#print axioms reached_right_roof_age
#print axioms jet_guard
#print axioms jet_guard_swap

end NarrowObliqueGuard
