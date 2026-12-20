import Std
namespace StarCut

theorem large_component_cases (a b N M : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn₁ : 2*a-2 ≤ N) (hn₂ : a+2*b-2 ≤ N)
    (hm : M ≤ a+b-1) (hx : N-a < M) :
    (M=a-1 ∧ N=2*a-2) ∨
      (a≤M ∧ b≤N-M) ∨
      (M=a+b-1 ∧ N=a+2*b-2 ∧ N-M=b-1) := by omega

theorem two_internal_edges (n m p c₁ c₂ h degSum covered left : Nat)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (h₁ : c₁ ≤ 1) (h₂ : c₂ ≤ 1) (hsize : c₁+c₂+h≤p)
    (hdeg : degSum≤2*h)
    (hcovered : covered≤c₁*(n+1)+c₂*(m+1)+degSum)
    (htotal : left+covered=n+m+2*p) : 2≤left := by
  have hc₁ : c₁=0 ∨ c₁=1 := by omega
  have hc₂ : c₂=0 ∨ c₂=1 := by omega
  rcases hc₁ with h0|h0 <;> rcases hc₂ with h'|h' <;>
    subst c₁ <;> subst c₂ <;>
    simp at hcovered <;> omega

def matchGaps (p : Nat) : List Nat := [3,3] ++ List.replicate (p-3) 2

theorem match_gap_length (p : Nat) (hp : 3≤p) :
    (matchGaps p).length = p-1 := by
  simp [matchGaps]; omega

theorem match_gap_sum (p : Nat) (hp : 3≤p) :
    (matchGaps p).sum = 2*p := by
  simp [matchGaps]; omega

theorem boundary_comparison (n m p : Nat) (hp : 2≤p) :
    (2*(n+m+p)-2 ≥ n+m+p+2*(p+1)-2 ↔ n+m≥p+2) ∧
    (2*(n+m+p)-2 ≤ n+m+p+2*(p+1)-2 ↔ n+m≤p+2) := by omega

#print axioms large_component_cases
#print axioms two_internal_edges
#print axioms match_gap_length
#print axioms match_gap_sum
#print axioms boundary_comparison
end StarCut
