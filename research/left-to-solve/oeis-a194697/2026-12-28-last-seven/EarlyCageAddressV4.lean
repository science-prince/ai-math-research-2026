import Std

namespace Wider70EarlyCages

abbrev P := Int × Int

def roomInside (w : Nat) (a : P) : Prop :=
  0<a.2 ∧ a.2<2*(w:Int) ∧ 1-a.2%2<a.1 ∧ a.1≤2*a.2 ∧ a.1≤2*(2*(w:Int)-a.2)

def r (w i j : Nat) : Nat := 2*w*i+2*w*j+w

def chart (H w i j : Nat) (a : P) : P :=
  (2*(r w i j : Int)+a.1,(H:Int)+1+(2*w*i:Nat)-(2*w*j:Nat)-(w:Int)+a.2)

theorem close_address_is_on_axis {H w i j : Nat} {a : P}
    (close : H≤2*w*i+2*w*j+4*w) (interior : roomInside w a)
    (upper : (chart H w i j a).1 < (chart H w i j a).2) : j=0 := by
  by_cases zero : j=0
  · exact zero
  · have ge : 2*w≤2*w*j := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*w) (by omega : 1≤j)
    unfold roomInside at interior
    unfold chart r at upper
    have closeI := Int.ofNat_le.mpr close
    have geI := Int.ofNat_le.mpr ge
    simp only [Int.natCast_add,Int.natCast_mul] at upper closeI geI
    omega

theorem age_before_end_or_last_two {w i j q : Nat} (small : 2≤w)
    (fit : i+j+1≤q) :
    let H:=2*w*q
    let t:=2*H-7-2*r w i j
    6*w-4≤t ∨ H=r w i j+w ∨ H=r w i j+3*w := by
  dsimp only [r]
  by_cases f : q=i+j+1
  · exact .inr (.inl (by rw [f];simp only [Nat.mul_add,Nat.mul_one];omega))
  · by_cases s : q=i+j+2
    · exact .inr (.inr (by rw [s];simp only [Nat.mul_add];omega))
    · have due := Nat.mul_le_mul_left (2*w) (show i+j+3≤q by omega)
      simp only [Nat.mul_add] at due
      exact .inl (by omega)

theorem early_divisibility_survivor {w i j q : Nat} {a : P}
    (small : 2≤w) (fit : i+j+1≤q) (interior : roomInside w a)
    (upper : (chart (2*w*q) w i j a).1 < (chart (2*w*q) w i j a).2) :
    let H := 2*w*q
    let t := 2*H-7-2*r w i j
    6*w-4≤t ∨ (j=0 ∧ (H=r w i j+w ∨ H=r w i j+3*w)) := by
  obtain done|close := age_before_end_or_last_two small fit
  · exact .inl done
  · have loc : 2*w*q≤2*w*i+2*w*j+4*w := by
      unfold r at close
      rcases close with a|b <;> omega
    exact .inr ⟨close_address_is_on_axis loc interior upper,close⟩

def mirrorCap (H w i j : Nat) : Int := (H:Int)+1-(2*w*i:Nat)-3*(2*w*j:Nat)-w

theorem active_tip_passes_mirror_iff {H w i j : Nat} {a : P} :
    (chart H w i j a).1<(chart H w i j a).2 ↔ a.1+2*(w:Int)-a.2 < mirrorCap H w i j := by
  unfold chart mirrorCap r
  simp only [Int.natCast_add,Int.natCast_mul]
  omega

theorem full_cap_inactive_for_interior {w : Nat} {a : P} (inside : roomInside w a) :
    a.1+2*(w:Int)-a.2 < 3*(w:Int)+1 := by
  unfold roomInside at inside
  omega

theorem last_two_rightmost_caps {H w i : Nat} :
    (H=r w i 0+w → mirrorCap H w i 0=(w:Int)+1) ∧
    (H=r w i 0+3*w → mirrorCap H w i 0=3*(w:Int)+1) := by
  constructor <;> intro E
  · have f : H=2*w*i+2*w := by unfold r at E;omega
    unfold mirrorCap
    rw [f,Nat.mul_zero]
    simp only [Int.natCast_add,Int.natCast_mul]
    omega
  · have f : H=2*w*i+4*w := by unfold r at E;omega
    unfold mirrorCap
    rw [f,Nat.mul_zero]
    simp only [Int.natCast_add,Int.natCast_mul]
    omega

#print axioms active_tip_passes_mirror_iff
#print axioms full_cap_inactive_for_interior
#print axioms last_two_rightmost_caps
#print axioms close_address_is_on_axis
#print axioms age_before_end_or_last_two
#print axioms early_divisibility_survivor

private theorem grid_product (w i j c : Nat) :
    (2*w)*(i+3*j+c)=2*w*i+3*(2*w*j)+2*w*c := by
  rw [Nat.mul_add,Nat.mul_add]
  have E : 2*w*(3*j)=3*(2*w*j) := by ac_rfl
  rw [E]

theorem canonical_early_pocket_cases {w i j q : Nat} (small : 2≤w) :
    let H:=2*w*q
    let t:=2*H-7-2*r w i j
    let b:=mirrorCap H w i j
    b≤4 ∨ (3*(w:Int)+1≤b ∧ 2*w≤t) ∨
      (b=(w:Int)+1 ∧ (max (w+1) (2*w-4)≤t ∨ (j=0 ∧ H=r w i j+w ∧ t=2*w-7))) := by
  dsimp only
  by_cases high : i+3*j+2≤q
  · right;left
    have h := Nat.mul_le_mul_left (2*w) high
    rw [grid_product] at h
    have b := Int.ofNat_le.mpr h
    unfold mirrorCap r
    simp only [Int.natCast_add,Int.natCast_mul] at b ⊢
    exact ⟨by omega,by omega⟩
  · by_cases low : q≤i+3*j
    · left
      have h := Nat.mul_le_mul_left (2*w) low
      have E : (2*w)*(i+3*j)=2*w*i+3*(2*w*j) := by
        simpa only [Nat.add_zero,Nat.mul_zero] using grid_product w i j 0
      rw [E] at h
      have b := Int.ofNat_le.mpr h
      unfold mirrorCap
      simp only [Int.natCast_add,Int.natCast_mul] at b ⊢
      omega
    · right;right
      have Q : q=i+3*j+1 := by omega
      have h : 2*w*q=2*w*i+3*(2*w*j)+2*w := by
        rw [Q,grid_product,Nat.mul_one]
      constructor
      · unfold mirrorCap
        rw [h]
        simp only [Int.natCast_add,Int.natCast_mul]
        omega
      · by_cases J : j=0
        · right
          unfold r
          refine ⟨J,?_,?_⟩ <;> simp only [J,Nat.mul_zero] at h ⊢ <;> omega
        · left
          have V : 2*w≤2*w*j := by
            simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*w) (by omega : 1≤j)
          unfold r
          exact Nat.max_le.mpr ⟨by omega,by omega⟩

#print axioms canonical_early_pocket_cases
end Wider70EarlyCages
