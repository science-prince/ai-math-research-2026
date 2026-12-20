/-
Paper-complete scope bridge, intended for the stock environment.
Not run against the stock OMA module tree in this checkpoint.
This is a slice only. It does not provide theorem OMA.solution.
-/
import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Scope

namespace E1020

open Finset
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.BucketChebyshev
  (erdos_gallai_star bucket_chebyshev_step)
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting
  (f_le_forall)
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support
  (part2)

theorem binom_eq_choose (y l : Nat) : binom y l = y.choose l := by
  induction y generalizing l with
  | zero =>
    cases l <;> rfl
  | succ y ih =>
    cases l with
    | zero => rfl
    | succ l =>
      change binom y l + binom y (l+1) = y.choose l + y.choose (l+1)
      rw [ih l, ih (l+1)]

theorem cap_eq (l s : Nat) : cap l s = (2*l+1)*s+l := by
  unfold cap
  ring

def StarCard (s n r : Nat) : Prop :=
  ∀ F : Finset (Finset (Fin n)), F ⊆ (univ : Finset (Fin n)).powersetCard r →
  ¬ F.HasHypergraphMatching (s+1) → F.card ≤ n.choose r - (n-s).choose r

theorem card_le_star_refined (s n r : Nat) (hr : 3 ≤ r)
    (hs : 40 ≤ s) (hs' : s ≤ 299) (hn : threshold n r s) :
    StarCard s n r := by
  let d := r-3
  have hdr : d+3=r := by unfold d; omega
  have hdn : threshold n (d+3) s := by simpa only [hdr] using hn
  have hbase : ∀ y, 5*s+3 ≤ 2*y → StarCard s y 2 := fun _ hy => erdos_gallai_star hy
  have hstep (y l : Nat) (hl : 2 ≤ l) (hy : l*(s+1) ≤ y) (hg : StarCard s y l)
      (hrat : l*(s+1)*binom y l ≤ cap l s*binom (y-s) l) : StarCard s (y+s+1) (l+1) := by
    intro F hF hM
    have he : (y+s+1)-(s+1)=y := by omega
    refine bucket_chebyshev_step (n := y+s+1) (ℓ := l) (s := s)
      (by omega) (by omega) (by omega) ?_ ?_ ?_ F hF hM
    · simpa only [he] using hy
    · simpa only [he, StarCard] using hg
    · simpa only [he, binom_eq_choose, cap_eq] using hrat
  have h := star_induction s hs hs' (StarCard s) hbase hstep d n hdn
  simpa only [hdr] using h

theorem f_eq_star_refined (s n r : Nat) (hr : 3 ≤ r)
    (hs : 40 ≤ s) (hs' : s ≤ 299) (hn : threshold n r s) :
    Erdos1020.f n r (s+1) = n.choose r - (n-s).choose r := by
  apply le_antisymm
  · exact f_le_forall n r (s+1) _ (card_le_star_refined s n r hr hs hs' hn)
  · have hs1 : s+1 ≤ n := by
      unfold threshold at hn
      have h0 : 0 < slope s * s * (r-1) :=
        Nat.mul_pos (Nat.mul_pos (by have := slope_lower s; omega) (by omega)) (by omega)
      omega
    have h := part2 n r (s+1) (by omega) hs1
    have he : n-(s+1)+1=n-s := by omega
    rwa [he] at h

/-- Same H2 as the published reduction, restricted to parameters still below the new threshold. -/
def H2Remaining : Prop :=
  ∀ r : Nat, 5 ≤ r → ∀ n k : Nat, 41 ≤ k → k ≤ 300 → r*k < n →
  2*n < 2*(k-1)+3*(r-1)*(k-1) → ¬ threshold n r (k-1) →
  Erdos1020.f n r k ≤ max ((r*k-1).choose r) (n.choose r-(n-k+1).choose r)

theorem exact_H2_of_remaining (hrem : H2Remaining) :
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro r hr n k hk hk' hnk h5B
  by_cases hnew : threshold n r (k-1)
  · have h := f_eq_star_refined (k-1) n r (by omega) (by omega) (by omega) hnew
    have hkn : k ≤ n := Nat.le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left k (by omega)) hnk)
    have h1 : (k-1)+1=k := by omega
    have h2 : n-(k-1)=n-k+1 := by omega
    rw [h1,h2] at h
    rw [h]
    exact Nat.le_max_right _ _
  · exact hrem r hr n k hk hk' hnk h5B hnew

end E1020
