import Lean

namespace SymmetricBridgeArithmetic

def vNum (l v : Nat) : Nat := (v-l)*(v+2)
def vDen (l v : Nat) : Nat := v+2-l
def sNum (r s : Nat) : Nat := s*(r+s+2)
def sDen (s : Nat) : Nat := s+2

def Transfer (l r s v : Nat) : Prop :=
  vNum l v * sNum r s ≤ (l+1)*(r+1)*sDen s*vDen l v

instance (l r s v : Nat) : Decidable (Transfer l r s v) := inferInstanceAs (Decidable (_ ≤ _))

theorem v_cross_mono {l v0 v : Nat} (hl : l≤v0) (hv : v0≤v) :
    vNum l v0 * vDen l v ≤ vNum l v * vDen l v0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hv
  unfold vNum vDen
  have h1 : l+a-l=a := by omega
  have h2 : l+a+b-l=a+b := by omega
  have h3 : l+a+2-l=a+2 := by omega
  have h4 : l+a+b+2-l=a+b+2 := by omega
  rw [h1,h2,h3,h4]
  have he : a*(l+a+2)*(a+b+2)+b*((a+2)*(a+b+2)+2*l) =
      (a+b)*(l+a+b+2)*(a+2) := by grind
  omega

theorem s_cross_mono (r : Nat) {s0 s : Nat} (hs : s0≤s) :
    sNum r s0 * sDen s ≤ sNum r s * sDen s0 := by
  unfold sNum sDen
  have h1 : s0*(s+2) ≤ s*(s0+2) := by
    have e1 : s0*(s+2)=s0*s+2*s0 := by grind
    have e2 : s*(s0+2)=s0*s+2*s := by grind
    rw [e1,e2]
    omega
  have h2 : r+s0+2 ≤ r+s+2 := by omega
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul h1 h2

theorem shrink_v {l r s v0 v : Nat} (hl : l≤v0) (hv : v0≤v)
    (h : Transfer l r s v) : Transfer l r s v0 := by
  unfold Transfer at h ⊢
  have hp : 0 < vDen l v := by unfold vDen; omega
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    (vNum l v0*sNum r s)*vDen l v = (vNum l v0*vDen l v)*sNum r s := by ac_rfl
    _ ≤ (vNum l v*vDen l v0)*sNum r s := Nat.mul_le_mul_right _ (v_cross_mono hl hv)
    _ = (vNum l v*sNum r s)*vDen l v0 := by ac_rfl
    _ ≤ ((l+1)*(r+1)*sDen s*vDen l v)*vDen l v0 := Nat.mul_le_mul_right _ h
    _ = ((l+1)*(r+1)*sDen s*vDen l v0)*vDen l v := by ac_rfl

theorem shrink_s {l r s0 s v : Nat} (hs : s0≤s) (h : Transfer l r s v) :
    Transfer l r s0 v := by
  unfold Transfer at h ⊢
  have hp : 0 < sDen s := by unfold sDen; omega
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    (vNum l v*sNum r s0)*sDen s = (sNum r s0*sDen s)*vNum l v := by ac_rfl
    _ ≤ (sNum r s*sDen s0)*vNum l v := Nat.mul_le_mul_right _ (s_cross_mono r hs)
    _ = (vNum l v*sNum r s)*sDen s0 := by ac_rfl
    _ ≤ ((l+1)*(r+1)*sDen s*vDen l v)*sDen s0 := Nat.mul_le_mul_right _ h
    _ = ((l+1)*(r+1)*sDen s0*vDen l v)*sDen s := by ac_rfl

theorem shrink_both {l r s0 s v0 v : Nat} (hl : l≤v0) (hs : s0≤s) (hv : v0≤v)
    (h : Transfer l r s v) : Transfer l r s0 v0 :=
  shrink_v hl hv (shrink_s hs h)

theorem transfer_gap_regime_a (l r : Nat) (hl : l≤r) (hr : 0<r) (hc : 2*l≤r+1)
    (h : Transfer l r 1 (2*r)) :
    (l=1 ∧ (r=1 ∨ r=2)) ∨ (l=2 ∧ r=3) := by
  by_cases lh : 3≤l
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lh
    have hr0 : 2*a+5≤r := by omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hr0
    unfold Transfer vNum sNum sDen vDen at h
    have e1 : 2*(2*a+5+b)-(3+a)=3*a+7+2*b := by omega
    have e2 : 2*(2*a+5+b)+2-(3+a)=3*a+9+2*b := by omega
    rw [e1,e2] at h
    have e :
        (3+a+1)*(2*a+5+b+1)*(1+2)*(3*a+9+2*b)
          +(2*a+5+b+1)*(4+13*a+3*a*a+(22+8*a)*b+4*b*b) =
        (3*a+7+2*b)*(2*(2*a+5+b)+2)*(1*(2*a+5+b+1+2)) := by grind
    have ep : 0<(2*a+5+b+1)*(4+13*a+3*a*a+(22+8*a)*b+4*b*b) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  · have ll : l=0 ∨ l=1 ∨ l=2 := by omega
    rcases ll with rfl | rfl | rfl
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hr
      unfold Transfer vNum sNum sDen vDen at h
      simp only [Nat.sub_zero] at h
      change (2*(1+b))*(2*(1+b)+2)*(1*(1+b+1+2)) ≤
        (0+1)*(1+b+1)*(1+2)*(2*(1+b)+2) at h
      have e :
          (0+1)*(1+b+1)*(1+2)*(2*(1+b)+2)
            +(b+2)*(4*b*b+14*b+4) =
          (2*(1+b))*(2*(1+b)+2)*(1*(1+b+1+2)) := by grind
      have ep : 0<(b+2)*(4*b*b+14*b+4) := Nat.mul_pos (by omega) (by omega)
      omega
    · by_cases lr : 3≤r
      · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lr
        unfold Transfer vNum sNum sDen vDen at h
        have e1 : 2*(3+b)-1=2*b+5 := by omega
        have e2 : 2*(3+b)+2-1=2*b+7 := by omega
        rw [e1,e2] at h
        have e :
            (1+1)*(3+b+1)*(1+2)*(2*b+7)+(b+4)*(4*b*b+22*b+18) =
            (2*b+5)*(2*(3+b)+2)*(1*(3+b+1+2)) := by grind
        have ep : 0<(b+4)*(4*b*b+22*b+18) := Nat.mul_pos (by omega) (by omega)
        omega
      · omega
    · by_cases lr : 4≤r
      · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lr
        unfold Transfer vNum sNum sDen vDen at h
        have e1 : 2*(4+b)-2=2*b+6 := by omega
        have e2 : 2*(4+b)+2-2=2*b+8 := by omega
        rw [e1,e2] at h
        have e :
            (2+1)*(4+b+1)*(1+2)*(2*b+8)+(b+5)*(4*b*b+22*b+12) =
            (2*b+6)*(2*(4+b)+2)*(1*(4+b+1+2)) := by grind
        have ep : 0<(b+5)*(4*b*b+22*b+12) := Nat.mul_pos (by omega) (by omega)
        omega
      · omega

theorem transfer_gap_regime_b (l r : Nat) (hl : l≤r) (hb : r+1<2*l)
    (h : Transfer l r (2*l-r) (2*r)) : l=2 ∧ r=2 := by
  let x := r-l
  let y := 2*l-r-2
  have e1 : l=x+y+2 := by dsimp [x,y]; omega
  have e2 : r=2*x+y+2 := by dsimp [x,y]; omega
  have e3 : 2*l-r=y+2 := by dsimp [x,y]; omega
  unfold Transfer vNum sNum sDen vDen at h
  rw [e3,e1,e2] at h
  have ha : 2*(2*x+y+2)-(x+y+2)=3*x+y+2 := by omega
  have hb0 : 2*(2*x+y+2)+2-(x+y+2)=3*x+y+4 := by omega
  rw [ha,hb0] at h
  have e :
      (x+y+2+1)*(2*x+y+2+1)*(y+2+2)*(3*x+y+4)
        +(2*x+y+2+1)*(x+y+2+1)*(12*x+9*x*y+8*y+3*y*y) =
      (3*x+y+2)*(2*(2*x+y+2)+2)*((y+2)*(2*x+y+2+(y+2)+2)) := by grind
  by_cases hx : x=0
  · by_cases hy : y=0
    · omega
    · have ep : 0<(2*x+y+2+1)*(x+y+2+1)*(12*x+9*x*y+8*y+3*y*y) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
  · have ep : 0<(2*x+y+2+1)*(x+y+2+1)*(12*x+9*x*y+8*y+3*y*y) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega

theorem four_transfer_pairs (l r s v : Nat) (hl : l≤r) (hr : 0<r) (hs : 0<s)
    (hu : 2*l≤r+s) (hv : 2*r≤v) (h : Transfer l r s v) :
    (l=1 ∧ (r=1 ∨ r=2)) ∨ (l=2 ∧ (r=2 ∨ r=3)) := by
  by_cases hc : 2*l≤r+1
  · have H := transfer_gap_regime_a l r hl hr hc (shrink_both (by omega) (by omega) hv h)
    rcases H with H | ⟨H1,H2⟩
    · exact Or.inl H
    · exact Or.inr ⟨H1,Or.inr H2⟩
  · have H := transfer_gap_regime_b l r hl (by omega) (shrink_both (by omega) (by omega) hv h)
    exact Or.inr ⟨H.1,Or.inl H.2⟩

theorem exact_transfer_candidates (l r s v : Nat) (hl : l≤r) (hr : 0<r) (hs : 0<s)
    (hu : 2*l≤r+s) (hv : 2*r≤v) (h : Transfer l r s v) :
    (l=1 ∧ r=1 ∧ s=1 ∧ v=2) ∨ (l=1 ∧ r=1 ∧ s=1 ∧ v=3) ∨
    (l=1 ∧ r=1 ∧ s=2 ∧ v=2) ∨ (l=1 ∧ r=2 ∧ s=1 ∧ v=4) ∨
    (l=2 ∧ r=2 ∧ s=2 ∧ v=4) ∨ (l=2 ∧ r=3 ∧ s=1 ∧ v=6) := by
  rcases four_transfer_pairs l r s v hl hr hs hu hv h with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
  · have a : ¬3≤s := fun hh => (by decide : ¬Transfer 1 1 3 2)
        (shrink_both (by decide) hh hv h)
    have b : ¬4≤v := fun hh => (by decide : ¬Transfer 1 1 1 4)
        (shrink_both (by decide) (by omega) hh h)
    have c : ¬(2≤s ∧ 3≤v) := fun hh => (by decide : ¬Transfer 1 1 2 3)
        (shrink_both (by decide) hh.1 hh.2 h)
    omega
  · have a : ¬2≤s := fun hh => (by decide : ¬Transfer 1 2 2 4)
        (shrink_both (by decide) hh hv h)
    have b : ¬5≤v := fun hh => (by decide : ¬Transfer 1 2 1 5)
        (shrink_both (by decide) (by omega) hh h)
    omega
  · have a : ¬3≤s := fun hh => (by decide : ¬Transfer 2 2 3 4)
        (shrink_both (by decide) hh hv h)
    have b : ¬5≤v := fun hh => (by decide : ¬Transfer 2 2 2 5)
        (shrink_both (by decide) (by omega) hh h)
    omega
  · have a : ¬2≤s := fun hh => (by decide : ¬Transfer 2 3 2 6)
        (shrink_both (by decide) hh hv h)
    have b : ¬7≤v := fun hh => (by decide : ¬Transfer 2 3 1 7)
        (shrink_both (by decide) (by omega) hh h)
    omega

#print axioms v_cross_mono
#print axioms s_cross_mono
#print axioms shrink_v
#print axioms shrink_s
#print axioms transfer_gap_regime_a
#print axioms transfer_gap_regime_b
#print axioms four_transfer_pairs
#print axioms exact_transfer_candidates

end SymmetricBridgeArithmetic

namespace SymmetricBridgeArithmetic

theorem transfer_from_switch_scores {l r u v L R : Nat}
    (hru : r<u) (_hlv : l≤v) (Lp : 0<L) (Rp : 0<R)
    (hA : R*(u-r)*(v+2) ≤ L*(v+2-l)*(r+1))
    (hB : L*(v-l)*(u+2) ≤ R*(u+2-r)*(l+1)) :
    Transfer l r (u-r) v := by
  have a1 : r+(u-r)+2=u+2 := by omega
  have a2 : u-r+2=u+2-r := by omega
  unfold Transfer vNum vDen sNum sDen
  rw [a1,a2]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos Lp Rp)
  have h := Nat.mul_le_mul hA hB
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

def chooseCore : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => chooseCore n k + chooseCore n (k+1)

def BandScore (n a b : Nat) : Nat := chooseCore n b * chooseCore b a

def SwitchExceptionUpper (l r u v : Nat) : Nat :=
  BandScore (u+v) (u-1-l) (u-1) + BandScore (u+v) (u+1) (u+1+r)
    + (if u+v=10 then 1 else 0)

def CompetitorScore (n : Nat) : Nat :=
  match n with
  | 4 => BandScore 4 1 3
  | 5 => BandScore 5 0 0 + BandScore 5 2 3 + BandScore 5 5 5
  | 7 => BandScore 7 0 1 + BandScore 7 3 5 + BandScore 7 7 7
  | 8 => BandScore 8 0 1 + BandScore 8 3 5 + BandScore 8 7 8
  | 10 => BandScore 10 0 1 + BandScore 10 3 6 + BandScore 10 8 9
  | _ => 0

theorem six_small_competitors {l r s v : Nat} (hl : l≤r) (hr : 0<r) (hs : 0<s)
    (hc : 2*l≤r+s) (hv : 2*r≤v) (h : Transfer l r s v) :
    SwitchExceptionUpper l r (r+s) v < CompetitorScore (r+s+v) := by
  rcases exact_transfer_candidates l r s v hl hr hs hc hv h with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> decide

theorem right_width_at_least_margin {l r u v L R : Nat}
    (hl : l≤r) (hr : 0<r) (hc : 2*l≤u) (hv : 2*r≤v)
    (Lp : 0<L) (Rp : 0<R)
    (hA : R*(u-r)*(v+2) ≤ L*(v+2-l)*(r+1))
    (hB : L*(v-l)*(u+2) ≤ R*(u+2-r)*(l+1))
    (hsmall : CompetitorScore (u+v) ≤ SwitchExceptionUpper l r u v) : u≤r := by
  by_cases h : u≤r
  · exact h
  · have hru : r<u := by omega
    have ht := transfer_from_switch_scores hru (by omega) Lp Rp hA hB
    have hh := six_small_competitors hl hr (show 0<u-r by omega) (show 2*l≤r+(u-r) by omega) hv ht
    have e : r+(u-r)=u := by omega
    rw [e] at hh
    omega

theorem two_rank_gap_contradiction {l r u v : Nat}
    (hleftCap : 2*l≤u) (hrightCap : 2*r+1≤v)
    (hleftExpand : v≤l) (hrightExpand : u+1≤r) : False := by omega

theorem equal_positive_wide_contradiction {w u v : Nat} (h : 0<w)
    (hleftCap : 2*w≤u) (_hrightCap : 2*w≤v)
    (_hleftDominates : v≤w) (hrightDominates : u≤w) : False := by omega

theorem local_valley_contradiction {n a b leftWidth rightWidth : Nat} (hab : a≤b)
    (ha : a≤n)
    (hLeft : n-a+1≤leftWidth) (hRight : b+1≤rightWidth)
    (hDisjoint : leftWidth+rightWidth≤n) : False := by omega

theorem tail_start_balanced {a k : Nat} (hak : a≤k)
    (hcap : k-a≤a+1) (htransfer : a≤k-a+1) :
    a=k/2 ∨ a=(k+1)/2 := by omega

theorem cap_bounds_peak_shape {a w c : Nat}
    (h1 : w≤a+1) (h2 : a≤w+1) (h3 : w≤c+1) (h4 : c≤w+1) :
    (a≤c+1 ∧ c≤a+1) ∨ (a+1=w ∧ c=w+1) ∨ (c+1=w ∧ a=w+1) := by omega

#print axioms transfer_from_switch_scores
#print axioms six_small_competitors
#print axioms right_width_at_least_margin
#print axioms two_rank_gap_contradiction
#print axioms equal_positive_wide_contradiction
#print axioms local_valley_contradiction
#print axioms tail_start_balanced
#print axioms cap_bounds_peak_shape

end SymmetricBridgeArithmetic
