import Std

namespace WiderSharpGlue

theorem equalToUnequal (p e d : Nat) (hp : 2 ≤ p) (hd : 2 ≤ d)
    (hde : d ≤ e) (he : e ≤ 4*p+1) :
    e-d ≤ 4*(p-1)+3 := by omega

theorem unequalToEqual (p e d : Nat) (hd : 2 ≤ d)
    (hde : d ≤ e) (he : e ≤ 4*p+3) :
    e-d ≤ 4*p+1 := by omega

theorem baseStar (e d : Nat) (hd : 2 ≤ d) (hde : d ≤ e) (he : e ≤ 5) :
    e-d ≤ 3 ∧ min d (e-d) ≤ 2 := by omega

theorem oneSidedTwo (p z e : Nat) (he : e ≤ 4*p+3)
    (ht : 2*(p+z) ≤ e) : z ≤ p+1 := by omega

theorem oneSidedLarge (p z w total e : Nat)
    (hp : 1 ≤ p) (hz : 1 ≤ z) (hw : 3 ≤ w)
    (hprice : p*w+z+total ≤ e) (he : e ≤ 4*p+3)
    (hcap : total ≤ z*(w-1)) : total ≤ p+1 := by
  by_cases hn : total ≤ p+1
  · exact hn
  · have hm : p*3 ≤ p*w := Nat.mul_le_mul_left p hw
    have hz1 : z = 1 := by omega
    have hw3 : w = 3 := by
      by_cases h3 : w = 3
      · exact h3
      · have h4 : 4 ≤ w := by omega
        have hm4 : p*4 ≤ p*w := Nat.mul_le_mul_left p h4
        omega
    subst z
    subst w
    simp at hcap
    omega

theorem sharpPairCapacity (p left right : Nat)
    (hl : left ≤ p) (hr : right ≤ p) :
    left+right < 2*p+1 := by omega

theorem exactH2Palette (a b k r : Nat)
    (ha : 3 ≤ a) (hk : a+b = k+1) (hr : r+1=b) :
    r+(a-1)=k-1 ∧ 4*(a-1)+1=4*a-3 := by omega

theorem quotientDefect (a b k t c : Nat)
    (ha : 3 ≤ a) (hk : a+b = k+1) (ht : t=b+1) (hc : c=a-2) :
    t+c=k ∧ t+(c-1)=k-1 := by omega

theorem twoShortShores (q u v x y : Nat)
    (huv : u+v=q-1) (hq : 1 ≤ q) (hxy : x+y=q) :
    x≤u ∨ y≤v := by omega

theorem rainbowLiftPalette (k t c d used : Nat)
    (hc : t+c=k) (hused : used ≤ d) (ht : used ≤ t)
    (hmiss : d-used<c) : d+(t-used)≤k-1 := by omega

theorem separatorCutBudget (a b : Nat)
    (ha : 3 ≤ a) (hb : b≤4*a-4) :
    b+1≤4*(a-1)+1 := by omega

#print axioms equalToUnequal
#print axioms unequalToEqual
#print axioms baseStar
#print axioms oneSidedTwo
#print axioms oneSidedLarge
#print axioms sharpPairCapacity
#print axioms exactH2Palette
#print axioms quotientDefect
#print axioms twoShortShores
#print axioms rainbowLiftPalette
#print axioms separatorCutBudget

end WiderSharpGlue
