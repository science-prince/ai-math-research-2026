import RatioAll
import Binomial

namespace E1020

/-- The new linear star threshold, in variables n, r, s (forbidden matching size s+1). -/
def threshold (n r s : Nat) : Prop :=
  1000*s + slope s*s*(r-1) ≤ 1000*n

theorem slope_lower (s : Nat) : 1443 ≤ slope s := by
  unfold slope
  exact Nat.le_add_right _ _

theorem star_induction (s : Nat) (hs : 40 ≤ s) (hs' : s ≤ 299)
    (Good : Nat → Nat → Prop)
    (base : ∀ y, 5*s+3 ≤ 2*y → Good y 2)
    (step : ∀ y l, 2 ≤ l → l*(s+1) ≤ y →
      Good y l → l*(s+1)*binom y l ≤ cap l s*binom (y-s) l →
      Good (y+s+1) (l+1)) :
    ∀ d n, threshold n (d+3) s → Good n (d+3) := by
  let a := slope s*s
  have ha : 1443*s ≤ a := Nat.mul_le_mul_right s (slope_lower s)
  have haGap : 1000*(s+1)+1000 ≤ a := by omega
  have hn_analysis (n l : Nat) (hl : 2 ≤ l) (hn : 1000*s+a*l ≤ 1000*n) :
      let y := n-(s+1)
      y+s+1 = n ∧ a*l ≤ 1000*(y+1) ∧ l*(s+1) ≤ y ∧ l+s ≤ y := by
    dsimp
    let y := n-(s+1)
    have h1 : a ≤ a*l := by
      simpa using Nat.mul_le_mul_left a (show 1 ≤ l by omega)
    have hn0 : s+1 ≤ n := by omega
    have he : y+s+1 = n := by omega
    have hscale : a*l ≤ 1000*(y+1) := by omega
    have hmul := Nat.mul_le_mul_right l haGap
    have hl1000 : 1000 ≤ 1000*l := by
      simpa using Nat.mul_le_mul_left 1000 (show 1 ≤ l by omega)
    have hrw : (1000*(s+1)+1000)*l = 1000*(l*(s+1)) + 1000*l := by
      rw [Nat.add_mul]
      ac_rfl
    rw [hrw] at hmul
    have hres : l*(s+1) ≤ y := by omega
    have hls : s ≤ l*s := by
      simpa using Nat.mul_le_mul_right s (show 1 ≤ l by omega)
    have hlast : l+s ≤ y := by
      rw [Nat.mul_add, Nat.mul_one] at hres
      omega
    exact ⟨he,hscale,hres,hlast⟩
  intro d
  induction d with
  | zero =>
    intro n hn
    have hn' : 1000*s+a*2 ≤ 1000*n := hn
    let y := n-(s+1)
    obtain ⟨he,hscale,hres,hy⟩ := hn_analysis n 2 (by decide) hn'
    change y+s+1 = n at he
    change a*2 ≤ 1000*(y+1) at hscale
    have hbase : 5*s+3 ≤ 2*y := by omega
    have hratio := ratio_all hs hs' (show 2 ≤ 2 by decide) hy hscale
    exact he ▸ step y 2 (by decide) hres (base y hbase) (transpose_ratio hy hratio)
  | succ d ih =>
    intro n hn
    let l := d+3
    have hnr : (d+1+3)-1 = l := by unfold l; omega
    have hn' : 1000*s+a*l ≤ 1000*n := by
      unfold threshold at hn
      rw [hnr] at hn
      exact hn
    let y := n-(s+1)
    obtain ⟨he,hscale,hres,hy⟩ := hn_analysis n l (by unfold l; omega) hn'
    change y+s+1 = n at he
    change a*l ≤ 1000*(y+1) at hscale
    have hrw : a*l = a*(l-1) + a := calc
      a*l = a*((l-1)+1) := congrArg (a*·) (show l = (l-1)+1 by unfold l; omega)
      _ = a*(l-1)+a := by rw [Nat.mul_add, Nat.mul_one]
    have hprev : threshold y (d+3) s := by
      change 1000*s+a*(l-1) ≤ 1000*y
      rw [hrw] at hscale
      omega
    have hratio := ratio_all hs hs' (show 2 ≤ l by unfold l; omega) hy hscale
    have hresult := step y l (by unfold l; omega) hres (ih y hprev) (transpose_ratio hy hratio)
    have he' : l+1 = d+1+3 := by unfold l; omega
    rwa [he,he'] at hresult

#print axioms star_induction

end E1020
