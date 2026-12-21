import Lean

namespace E1020

/-- Descending product. No division or floating point occurs in certificates. -/
def falling (y : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => falling y i * (y - i)

def slope (s : Nat) : Nat := 1443 + (1559 + s) / s

def anchor (s l : Nat) : Nat := slope s * s * l / 1000 - 1

def cap (p s : Nat) : Nat := (2 * s + 1) * p + s

def finiteCheck (s l u : Nat) : Prop :=
  u * (s + 1) * falling (anchor s l) s ≤ cap u s * falling (anchor s l - l) s

def infiniteCheck (s l : Nat) : Prop :=
  (s + 1) * falling (anchor s l) s ≤ (2 * s + 1) * falling (anchor s l - l) s

/-- Covers all ranks from the index onwards. The final interval has no right endpoint. -/
inductive Chain (s : Nat) : Nat → Prop
  | last (l : Nat) (hdom : l + s ≤ anchor s l) (hcheck : infiniteCheck s l) : Chain s l
  | more (l u : Nat) (hlu : l ≤ u) (hdom : l + s ≤ anchor s l)
      (hcheck : finiteCheck s l u) (tail : Chain s (u+1)) : Chain s l

theorem falling_pos (y s : Nat) (hys : s ≤ y) : 0 < falling y s := by
  induction s with
  | zero => simp [falling]
  | succ s ih =>
    exact Nat.mul_pos (ih (by omega)) (by omega)

theorem factor_cross {y z p l j : Nat}
    (hy : p+j ≤ y) (hz : l+j ≤ z) (h : p*(z-j) ≤ l*(y-j)) :
    (y-j)*(z-l-j) ≤ (z-j)*(y-p-j) := by
  have A : y-j = (y-p-j)+p := by omega
  have B : z-j = (z-l-j)+l := by omega
  rw [A, B, Nat.add_mul, Nat.add_mul]
  have h1 : p*(z-l-j) ≤ l*(y-p-j) := by
    rw [A, B, Nat.mul_add, Nat.mul_add, Nat.mul_comm p l] at h
    omega
  rw [Nat.mul_comm (y-p-j) (z-l-j)]
  exact Nat.add_le_add_left h1 _

theorem falling_cross (y z p l s : Nat)
    (h : ∀ j, j < s → (y-j)*(z-l-j) ≤ (z-j)*(y-p-j)) :
    falling y s * falling (z-l) s ≤ falling z s * falling (y-p) s := by
  induction s with
  | zero => simp [falling]
  | succ s ih =>
    have h0 := ih (fun j hj => h j (by omega))
    have hs := h s (by omega)
    simp only [falling]
    calc
      (falling y s * (y-s)) * (falling (z-l) s * (z-l-s)) =
          (falling y s * falling (z-l) s) * ((y-s)*(z-l-s)) := by ac_rfl
      _ ≤ (falling z s * falling (y-p) s) * ((z-s)*(y-p-s)) := Nat.mul_le_mul h0 hs
      _ = (falling z s * (z-s)) * (falling (y-p) s * (y-p-s)) := by ac_rfl

theorem anchor_cross {s l p y : Nat}
    (hdom : l+s ≤ anchor s l) (hp : l ≤ p) (hy : p+s ≤ y)
    (hscale : slope s * s * p ≤ 1000 * (y+1)) :
    falling y s * falling (anchor s l-l) s ≤
      falling (anchor s l) s * falling (y-p) s := by
  apply falling_cross
  intro j hj
  apply factor_cross (by omega) (by omega)
  let z := anchor s l
  change p * (z-j) ≤ l * (y-j)
  have hzpos : 0 < (slope s * s * l) / 1000 := by
    have hspos : 0 < s := by omega
    unfold anchor at hdom
    omega
  have hzf : z+1 = (slope s * s * l) / 1000 := by unfold z anchor; omega
  have hzle : 1000 * (z+1) ≤ slope s * s * l := by
    rw [hzf, Nat.mul_comm 1000]
    exact Nat.div_mul_le_self _ _
  have hscale' : 1000*(p*(z+1)) ≤ 1000*(l*(y+1)) := calc
    1000*(p*(z+1)) = p*(1000*(z+1)) := by ac_rfl
    _ ≤ p*(slope s*s*l) := Nat.mul_le_mul_left p hzle
    _ = l*(slope s*s*p) := by ac_rfl
    _ ≤ l*(1000*(y+1)) := Nat.mul_le_mul_left l hscale
    _ = 1000*(l*(y+1)) := by ac_rfl
  have hmain := Nat.le_of_mul_le_mul_left hscale' (by decide)
  have hza : z+1 = (z-j)+(j+1) := by omega
  have hya : y+1 = (y-j)+(j+1) := by omega
  have hparts : p*(z-j)+p*(j+1) ≤ l*(y-j)+l*(j+1) := calc
    p*(z-j)+p*(j+1) = p*((z-j)+(j+1)) := (Nat.mul_add _ _ _).symm
    _ = p*(z+1) := congrArg (p*·) hza.symm
    _ ≤ l*(y+1) := hmain
    _ = l*((y-j)+(j+1)) := congrArg (l*·) hya
    _ = l*(y-j)+l*(j+1) := Nat.mul_add _ _ _
  have hc : l*(j+1) ≤ p*(j+1) := Nat.mul_le_mul_right (j+1) hp
  omega

theorem weighted_transfer {s p y z l : Nat}
    (hdom : l+s ≤ z)
    (hcross : falling y s * falling (z-l) s ≤ falling z s * falling (y-p) s)
    (hcap : p*(s+1)*falling z s ≤ cap p s * falling (z-l) s) :
    p*(s+1)*falling y s ≤ cap p s * falling (y-p) s := by
  apply Nat.le_of_mul_le_mul_right _ (falling_pos (z-l) s (by omega))
  calc
    (p*(s+1)*falling y s) * falling (z-l) s =
        p*(s+1)*(falling y s * falling (z-l) s) := by ac_rfl
    _ ≤ p*(s+1)*(falling z s * falling (y-p) s) := Nat.mul_le_mul_left _ hcross
    _ = (p*(s+1)*falling z s) * falling (y-p) s := by ac_rfl
    _ ≤ (cap p s * falling (z-l) s) * falling (y-p) s := Nat.mul_le_mul_right _ hcap
    _ = (cap p s * falling (y-p) s) * falling (z-l) s := by ac_rfl

theorem finite_down {s l u p : Nat} (hp : p ≤ u) (hu : 0 < u)
    (h : finiteCheck s l u) :
    p*(s+1)*falling (anchor s l) s ≤ cap p s * falling (anchor s l-l) s := by
  have hrat : p*cap u s ≤ u*cap p s := by
    simp only [cap, Nat.mul_add]
    rw [show p*((2*s+1)*u) = u*((2*s+1)*p) by ac_rfl]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right s hp) _
  apply Nat.le_of_mul_le_mul_left _ hu
  calc
    u*(p*(s+1)*falling (anchor s l) s) =
        p*(u*(s+1)*falling (anchor s l) s) := by ac_rfl
    _ ≤ p*(cap u s * falling (anchor s l-l) s) := Nat.mul_le_mul_left p h
    _ = (p*cap u s) * falling (anchor s l-l) s := by ac_rfl
    _ ≤ (u*cap p s) * falling (anchor s l-l) s := Nat.mul_le_mul_right _ hrat
    _ = u*(cap p s * falling (anchor s l-l) s) := by ac_rfl

theorem infinite_down {s l p : Nat} (h : infiniteCheck s l) :
    p*(s+1)*falling (anchor s l) s ≤ cap p s * falling (anchor s l-l) s := calc
  p*(s+1)*falling (anchor s l) s = p*((s+1)*falling (anchor s l) s) := by ac_rfl
  _ ≤ p*((2*s+1)*falling (anchor s l-l) s) := Nat.mul_le_mul_left p h
  _ = ((2*s+1)*p)*falling (anchor s l-l) s := by ac_rfl
  _ ≤ cap p s * falling (anchor s l-l) s := Nat.mul_le_mul_right _ (by unfold cap; omega)

theorem Chain.ratio {s l p y : Nat} (checks : Chain s l) (hLP : l ≤ p)
    (hp : 2 ≤ p) (hy : p+s ≤ y)
    (hscale : slope s * s * p ≤ 1000 * (y+1)) :
    p*(s+1)*falling y s ≤ cap p s * falling (y-p) s := by
  induction checks with
  | last l hdom hcheck =>
    exact weighted_transfer hdom (anchor_cross hdom hLP hy hscale) (infinite_down hcheck)
  | more l u hlu hdom hcheck _ ih =>
    by_cases hPU : p ≤ u
    · exact weighted_transfer hdom (anchor_cross hdom hLP hy hscale)
        (finite_down hPU (by omega) hcheck)
    · exact ih (by omega)

#print axioms Chain.ratio

end E1020
