import Mathlib.Tactic.Ring
import Mathlib.Tactic.ClearExcept
import DyadicWord

/-!
A conditional kernel proof of the dyadic left-front induction step.
The official right bounds and the old exact left witnesses are premises.
-/
namespace A335898DyadicFront

open A335898DyadicTags

set_option maxHeartbeats 1600000 in
theorem left_step
    (a : Nat → Nat)
    (arc : ∀ i, a (i+2) = a ((i+1)/a (i+1)) + a (i/a i))
    (apos : ∀ i, 0 < i → 0 < a i)
    (v D R : Nat) (hv : 2 ≤ v) (hd : 4*v+1 ≤ D) (hr : 2*D+3 ≤ R)
    (oldLo : ∀ n, D < n → v ≤ a n)
    (oldHi : ∀ n, n ≤ R → a n ≤ v)
    (f0 : a (D-2) = v) (f1 : a (D-1) = v-1) (f2 : a D = v-1)
    (newHi : ∀ n, n ≤ (2*v)*(R+1) → a n ≤ 2*v)
    (newTail : ∀ n, (2*v)*(R+1) < n → 2*v ≤ a n)
    (rem : (4*v)%3 = 1 ∨ (4*v)%3 = 2) :
    let U := (2*v)*(D+1) + (if (4*v)%3 = 1 then 1 else 0)
    (∀ n, U < n → 2*v ≤ a n) ∧
    a (U-2) = 2*v ∧ a (U-1) = 2*v-1 ∧ a U = 2*v-1 ∧
    a (U+1) = 2*v ∧ (4*(2*v)+1 ≤ U) ∧
    (2*U+3 ≤ (2*v)*(R+1)) := by
  let m := 2*v
  let B := m*(D-1)
  let L := 2*m
  let E := m*(D+1)
  let S := B-2
  let Rp := m*(R+1)
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hm0 : 0 < m := by omega
  have hL : 8 ≤ L := by dsimp [L]; omega
  have hLv : L = 4*v := by dsimp [L,m]; omega
  have hD : L+1 ≤ D := by clear * - hd hLv; omega
  have hD12 : D-2+1 = D-1 := by clear * - hd hv; omega
  have hD2 : D-1+2 = D+1 := by clear * - hd; omega
  have hR : D+2 ≤ R+1 := by clear * - hr; omega
  have bGe : m ≤ B := by
    dsimp [B]
    simpa using Nat.mul_le_mul_left m (show 1 ≤ D-1 by omega)
  have eBL : E = B+L := by
    dsimp [E,B,L]
    rw [← hD2, Nat.mul_add]
    ring
  have sB : S+2 = B := by dsimp [S]; clear * - bGe hm; omega
  have sE : S+L+2 = E := by clear * - sB eBL; omega
  have bm : (D-2)*m + m = B := by
    dsimp [B]
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hD12, Nat.mul_comm]
  have em : E+m = (D+2)*m := by
    dsimp [E]
    rw [Nat.mul_comm m (D+1), ← Nat.succ_mul]
  have RpGe : E+m ≤ Rp := by
    rw [em]
    dsimp [Rp]
    rw [Nat.mul_comm m (R+1)]
    exact Nat.mul_le_mul_right m hR
  have lowIdx : (D+1)*(m-1) ≤ S := by
    have eq : (D+1)*(m-1)+(D+1) = E := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show m-1+1=m by omega]
      dsimp [E]; rw [Nat.mul_comm]
    clear * - hD sE eq
    omega
  have nearAbove : D < S := by
    have q := Nat.mul_le_mul_left (D+1) (show 1 ≤ m-1 by omega)
    simp only [Nat.mul_one] at q
    clear * - q lowIdx
    omega
  have Bm : B=(D-1)*m := by dsimp [B]; rw [Nat.mul_comm]
  have Em : E=(D+1)*m := by dsimp [E]; rw [Nat.mul_comm]
  have eqV : (2*D+3)*v = E+v := by
    dsimp [E,m]
    ring
  let z (j : Nat) : Nat := if 2 ≤ j ∧ j < L+2 ∧ a (S+j)=m then 1 else 0
  have bits (j : Nat) : z j ≤ 1 := by unfold z; split <;> omega
  have z0 : z 0=0 := by simp [z]
  have z1 : z 1=0 := by simp [z]
  have zEnd0 : z (L+2)=0 := by simp [z]
  have zEnd1 : z (L+3)=0 := by
    have h : ¬L+3 < L+2 := by omega
    simp [z,h]
  have rightFlat : a (D+1)=v :=
    le_antisymm (oldHi _ (by omega)) (oldLo _ (by omega))
  have child (j : Nat) (hj : j ≤ L+3) : a ((S+j)/a (S+j)) = v-z j := by
    clear rem
    have sPos : 0 < S+j := by clear * - nearAbove; omega
    have up : a (S+j) ≤ m := newHi _ (by change S+j ≤ Rp; clear * - hj sE RpGe hm; omega)
    have lo : v ≤ a (S+j) := oldLo _ (by clear * - nearAbove; omega)
    by_cases eq : a (S+j)=m
    · rw [eq]
      by_cases jl : j<2
      · have qp : (S+j)/m=D-2 := by
          apply Nat.div_eq_of_lt_le
          · clear * - bm sB hm; omega
          · rw [hD12]; clear * - Bm sB jl; omega
        have nz : ¬2 ≤ j := by omega
        simp [qp,f0,z,nz]
      · by_cases ju : j<L+2
        · have qlo : D-1 ≤ (S+j)/m := (Nat.le_div_iff_mul_le hm0).2 (by omega)
          have qhi : (S+j)/m < D+1 := (Nat.div_lt_iff_lt_mul hm0).2 (by omega)
          have splitQ : (S+j)/m=D-1 ∨ (S+j)/m=D := by omega
          have jll : 2 ≤ j := by omega
          rcases splitQ with e | e <;> simp [e,f1,f2,z,eq,jll,ju]
        · have qp : (S+j)/m=D+1 := by
            apply Nat.div_eq_of_lt_le
            · omega
            · change S+j < (D+2)*m
              omega
          simp [qp,rightFlat,z,ju]
    · have le1 : a (S+j) ≤ m-1 := by clear * - eq up; omega
      have qlo : D+1 ≤ (S+j)/a (S+j) :=
        (Nat.le_div_iff_mul_le (apos _ sPos)).2
          ((Nat.mul_le_mul_left (D+1) le1).trans (by clear * - lowIdx; omega))
      have scale := Nat.mul_le_mul_left (2*D+3) lo
      have qhi : (S+j)/a (S+j) < 2*D+3 :=
        (Nat.div_lt_iff_lt_mul (apos _ sPos)).2 (by clear * - eqV scale hj sE hv; omega)
      have qeq : a ((S+j)/a (S+j)) = v :=
        le_antisymm (oldHi _ (by clear * - hr qhi; omega)) (oldLo _ (by clear * - qlo; omega))
      simp [qeq,z,eq]
  have evolve (j : Nat) (hj : j ≤ L+2) :
      a (S+(j+2)) = m-(z j+z (j+1)) := by
    have he := arc (S+j)
    rw [show S+j+2=S+(j+2) by omega,
      show S+j+1=S+(j+1) by omega, child (j+1) (by omega), child j (by omega)] at he
    have zb := bits j
    have zc := bits (j+1)
    have mm : m=2*v := rfl
    clear * - he zb zc hv mm
    omega
  let eps : Nat := if (4*v)%3=1 then 1 else 0
  have ep1 : eps≤1 := by unfold eps; split <;> omega
  have epL : eps=(if L%3=1 then 1 else 0) := by unfold eps; rw [hLv]
  have rL : L%3=1 ∨ L%3=2 := by simpa [hLv] using rem
  have tag_eq (j : Nat) (hj : j<L) :
      z (j+2) = (if a (S+(j+2))=m then 1 else 0) := by
    have h0 : 2≤j+2 := by omega
    have h1 : j+2<L+2 := by clear * - hj; omega
    simp [z,h0,h1]
  have shp : A335898DyadicWord.Shape (fun j => a (S+j)) m (L+2+eps) := by
    rw [epL]
    exact A335898DyadicWord.word_shape _ z m L hm0 hL rL
      z0 z1 zEnd0 zEnd1 tag_eq evolve
  unfold A335898DyadicWord.Shape at shp
  obtain ⟨aa,ab,ac,ad⟩ := shp
  change a (S+(L+2+eps-2))=m at aa
  change a (S+(L+2+eps-1))=m-1 at ab
  change a (S+(L+2+eps))=m-1 at ac
  change a (S+(L+2+eps+1))=m at ad
  have af0 : a (E+eps-2)=m := by
    have e : S+(L+2+eps-2)=E+eps-2 := by clear * - sE; omega
    rwa [e] at aa
  have af1 : a (E+eps-1)=m-1 := by
    have e : S+(L+2+eps-1)=E+eps-1 := by clear * - sE; omega
    rwa [e] at ab
  have af2 : a (E+eps)=m-1 := by
    have e : S+(L+2+eps)=E+eps := by clear * - sE; omega
    rwa [e] at ac
  have af3 : a (E+eps+1)=m := by
    have e : S+(L+2+eps+1)=E+eps+1 := by clear * - sE; omega
    rwa [e] at ad
  have tailEq (n : Nat) (hlo : E+2≤n) (hup : n≤Rp) :
      m ≤ a n := by
    obtain ⟨i, hi⟩ : ∃ i : Nat, n=i+2 := ⟨n-2,by omega⟩
    have c (x : Nat) (hx : E≤x) (hrp : x≤Rp) : D+1≤x/a x := by
      have hax : a x≤m := newHi _ hrp
      apply (Nat.le_div_iff_mul_le (apos _ (by omega))).2
      have hs := Nat.mul_le_mul_left (D+1) hax
      omega
    have a1 := oldLo _ (show D < (i+1)/a (i+1) from
      Nat.lt_of_succ_le (c (i+1) (by omega) (by omega)))
    have a2 := oldLo _ (show D < i/a i from
      Nat.lt_of_succ_le (c i (by omega) (by omega)))
    rw [hi,arc]
    dsimp [m]; omega
  have allTail (n : Nat) (hn : E+2≤n) : m≤a n := by
    by_cases hN : n≤Rp
    · exact tailEq n hn hN
    · exact newTail n (by change Rp<n; clear * - hN; omega)
  have bound (d : Nat) (h0:E≤d) (h1:d≤E+1) :
      4*m+1 ≤ d ∧ 2*d+3≤Rp := by
    have eLower : m*5 ≤ E := by
      dsimp [E]; exact Nat.mul_le_mul_left m (by omega)
    have rpLower : m*(2*(D+1)+2)≤Rp := by
      dsimp [Rp]; exact Nat.mul_le_mul_left m (by omega)
    have hq : m*(2*(D+1)+2)=2*E+2*m := by dsimp [E]; ring
    rw [hq] at rpLower
    clear * - h0 h1 eLower rpLower hm
    omega
  have bd := bound (E+eps) (by omega) (by clear * - ep1; omega)
  have afTail (n : Nat) (hn : E+eps<n) : m≤a n := by
    by_cases h : E+2≤n
    · exact allTail n h
    · have en : n=E+1 := by clear * - hn h; omega
      have ep0 : eps=0 := by clear * - hn en; omega
      rw [en]
      simpa [ep0] using Nat.le_of_eq af3.symm
  exact ⟨afTail,af0,af1,af2,af3,bd.1,bd.2⟩

#print axioms left_step

end A335898DyadicFront
