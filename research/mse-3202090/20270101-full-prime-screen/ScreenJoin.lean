import SavedPrimeScreen

namespace CubicScreenJoin
open CubicSavedPrimeScreen CubicInitPhaseBlock

structure Part (J B : Nat) where
  slot : Nat
  localScreen : Screen (J+B*slot) B

def union (J B : Nat) (parts : List (Part J B)) : Nat :=
  parts.foldr (fun s a=>(s.localScreen.bits <<< (B*s.slot)) ||| a) 0

theorem atPart (J B j : Nat) (parts : List (Part J B))
    (p : Part J B) (h : p∈parts) (bit : (p.localScreen.bits <<< (B*p.slot)).testBit j=true) :
    (union J B parts).testBit j=true := by
  induction parts with
  | nil => simp at h
  | cons a ps ih =>
    change ((a.localScreen.bits <<< (B*a.slot)) ||| union J B ps).testBit j=true
    rw [Nat.testBit_or,Bool.or_eq_true_iff]
    rcases List.mem_cons.mp h with z|z
    · exact Or.inl (z ▸ bit)
    · exact Or.inr (ih z)

def screenedUnion (J w B n : Nat) (parts : List (Part J B)) (hB : 0<B) (cover : w≤B*n)
    (positions : parts.map Part.slot=List.range n) : Screen J w := by
  refine ⟨union J B parts,?_⟩
  intro j hj hp
  let i := j/B
  have hi : i<n := (Nat.div_lt_iff_lt_mul hB).mpr (Nat.lt_of_lt_of_le hj (by simpa only [Nat.mul_comm B n] using cover))
  have hr : j%B<B := Nat.mod_lt _ hB
  have im : i∈parts.map Part.slot := by rw [positions]; exact List.mem_range.mpr hi
  obtain ⟨p,hp0,hp1⟩ := List.mem_map.mp im
  have shiftEq : j%B + B*p.slot = j := by rw [hp1]; exact Nat.mod_add_div _ _
  have qo : qAt (J+B*p.slot) (j%B)=qAt J j := by unfold qAt; omega
  have hit := p.localScreen.keeps (j%B) hr (qo.symm ▸ hp)
  have hh : (p.localScreen.bits <<< (B*p.slot)).testBit j=true := by
    rw [Nat.testBit_shiftLeft,decide_eq_true (show B*p.slot≤j by omega),
      show j-B*p.slot=j%B by omega,hit]
    rfl
  exact atPart J B j parts p hp0 hh

#print axioms atPart
#print axioms screenedUnion
end CubicScreenJoin
