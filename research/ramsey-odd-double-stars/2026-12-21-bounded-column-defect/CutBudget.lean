import Std
set_option autoImplicit false
namespace WiderBoundedColumnCut

theorem oneEndBudget {p s b leaves bridges banned quota other : Nat}
    (hs : s = quota+other) (hl : leaves≤quota)
    (hb : bridges+1≤2*b) (hd : banned+2*b≤p+other+1) :
    leaves+bridges+banned≤p+s := by omega

theorem twoEndBudget {p s b leaves bridges banned : Nat}
    (hl : leaves≤s) (hb : bridges+2≤2*b) (hd : banned+2*b≤p+2) :
    leaves+bridges+banned≤p+s := by omega

theorem saturatedSlack {p s b banned : Nat}
    (hs : 2*b≤s+1) (hb : banned+1≤p) :
    2*b+banned≤p+s := by omega

theorem saturatedBoundary {p s b banned : Nat}
    (hs : s+2=2*b) (hb : banned+1≤p) (fail : p+s<2*b+banned) :
    banned+1=p := by omega

theorem monotoneBadRatio {a t u : Nat} (ht : u≤t) :
    t*(u-a)≤u*(t-a) := by
  have h₁ : t*(u-a) = t*u-t*a := Nat.mul_sub_left_distrib t u a
  have h₂ : u*(t-a) = u*t-u*a := Nat.mul_sub_left_distrib u t a
  have h₃ : u*a≤t*a := Nat.mul_le_mul_right a ht
  rw [h₁,h₂,Nat.mul_comm t u]
  omega

theorem offBoundaryRatio {b t : Nat} (hb : 1≤b) (ht : 2*b≤t) :
    b*t≤(b*b)*(t-2*b+2) := by
  let d:=t-2*b
  have h₁ : t=2*b+d := by dsimp [d]; omega
  have h₂ : b≤b*b := by simpa using Nat.mul_le_mul_left b hb
  have h₃ : b*d≤(b*b)*d := Nat.mul_le_mul_right d h₂
  have h₄ : b*(2*b)=b*b*2 := by
    rw [Nat.mul_comm 2 b, ← Nat.mul_assoc]
  change b*t≤(b*b)*(d+2)
  rw [h₁, Nat.mul_add, Nat.mul_add, h₄]
  omega

theorem broadRange {b p : Nat} (hb : 3≤b) (hp : 2*(b*b)+2≤p) :
    7*b≤p+2 := by
  by_cases h : b=3
  · subst b; omega
  · have h₁ : 4≤b := by omega
    have h₂ := Nat.mul_le_mul_right b h₁
    omega

theorem twoLowIncidence {b p q : Nat} (hp : 7*b≤p+2) (hq : q≤5*p)
    (hn : 1≤p) :
    b*q < p*(p-2*b+3) := by
  have h : 5*b < p-2*b+3 := by omega
  calc
    b*q ≤ b*(5*p) := Nat.mul_le_mul_left b hq
    _ = p*(5*b) := by
      rw [←Nat.mul_assoc, Nat.mul_comm b 5, Nat.mul_comm (5*b) p]
    _ < p*(p-2*b+3) := Nat.mul_lt_mul_of_pos_left h (by omega)

theorem denseClosureBudget {p c de df : Nat} (hp : 2*c+2≤p)
    (hd : p≤de+c) (hf : p≤df+c) : p+2≤de+df := by omega

theorem twinOccupancy {b : Nat} (hb : 1≤b) :
    b*(2*b-1)+b=2*(b*b) := by
  have h : b*(2*b-1)+b = b*(2*b) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel (by
      have h₀ : 1≤2*b := by omega
      simpa using Nat.mul_le_mul_left b h₀)
  rw [h,Nat.mul_comm b (2*b),Nat.mul_assoc]

theorem forcedComponentAlternation {C : Nat→Bool} {length : Nat}
    (h₀ : C 0=false) (hx : ∀ i, i<length → C (i+1)= !(C i)) :
    ∀ i, i≤length → C i=decide (i%2=1) := by
  intro i
  induction i with
  | zero => intro _; simpa using h₀
  | succ i ih =>
    intro hi
    rw [hx i (by omega), ih (by omega)]
    by_cases h : i%2=1
    · have hn : (i+1)%2≠1 := by omega
      simp [h,hn]
    · have he : (i+1)%2=1 := by omega
      simp [h,he]

theorem forcedEvenComponent {C : Nat→Bool} {length : Nat}
    (h₀ : C 0=false) (he : C length=false)
    (hx : ∀ i, i<length → C (i+1)= !(C i)) :
    length%2=0 := by
  have h := forcedComponentAlternation h₀ hx length (by omega)
  rw [he] at h
  by_cases hm : length%2=0
  · exact hm
  · have hh : length%2=1 := by omega
    simp [hh] at h

#print axioms oneEndBudget
#print axioms twoEndBudget
#print axioms saturatedSlack
#print axioms saturatedBoundary
#print axioms monotoneBadRatio
#print axioms offBoundaryRatio
#print axioms broadRange
#print axioms twoLowIncidence
#print axioms denseClosureBudget
#print axioms twinOccupancy
#print axioms forcedComponentAlternation
#print axioms forcedEvenComponent
end WiderBoundedColumnCut
