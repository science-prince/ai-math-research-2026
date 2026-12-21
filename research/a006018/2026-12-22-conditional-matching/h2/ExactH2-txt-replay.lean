
namespace TXTReplay
def RootH2 : Prop :=
  ∀ C : ℕ → ℕ → ℕ,
    ((∀ i, C 0 i = (if i = 0 then 2 else if i = 2 then 0 else i) ∧
             C i 0 = (if i = 0 then 2 else if i = 2 then 0 else i)) ∧
      ∀ i j : ℕ, 0 < i → 0 < j →
        IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)) →
    ∀ k : ℕ, 2 ≤ k →
      let m := 4*k
      let t := 8*k-1
      (∃ N, ∀ a < t, ∀ j, N ≤ C a j → C a j < j+m) →
      ∃ B, ∀ j, B ≤ C (t+1+1) j → C (t+1+1) j ≤ j+(m+1)
theorem checked : RootH2 := ThirdOneLucky.officialH2
end TXTReplay
#check ThirdOneLucky.officialH2
#print axioms ThirdOneLucky.evenFrameNoLong
#print axioms ThirdOneLucky.officialH2
#print axioms TXTReplay.checked
