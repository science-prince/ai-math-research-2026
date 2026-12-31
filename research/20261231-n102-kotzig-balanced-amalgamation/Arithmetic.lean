import Init

namespace KotzigAssemblyAudit

-- Integer least nonnegative representative of b-a, including the negative carry.
theorem signedCarry (N a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haN : a < N) (hbN : b < N) :
    b - a = (b - a) % N + N * (if b < a then -1 else 0) := by
  by_cases h : b < a
  · have hm : (b - a) % N = b - a + N := by
      rw [← Int.add_emod_right (b - a) N]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [if_pos h, hm, Int.mul_neg, Int.mul_one]
    omega
  · rw [if_neg h, Int.mul_zero, Int.add_zero]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

-- Nat high-digit normalization in the product. No assumption gcd(N,M)=1.
theorem normalizedPair (N M d H : Nat) (hd : d < N) (hm : 0 < M) :
    (d + N * H) % (N * M) = d + N * (H % M) := by
  have hb := Nat.mod_lt H hm
  have small : d + N * (H % M) < N * M := by
    calc
      d + N * (H % M) < N + N * (H % M) := Nat.add_lt_add_right hd _
      _ = N * (H % M + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ N * M := Nat.mul_le_mul_left N (by omega)
  calc
    (d + N * H) % (N * M) =
        (d + N * (H % M) + (N * M) * (H / M)) % (N * M) := by
          have hz := Nat.mod_add_div H M
          congr 1
          conv => lhs; arg 2; arg 2; rw [← hz]
          rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    _ = (d + N * (H % M)) % (N * M) := Nat.add_mul_mod_self_left _ _ _
    _ = d + N * (H % M) := Nat.mod_eq_of_lt small

theorem lowRemainder (N M d H : Nat) (hd : d < N) :
    ((d + N * H) % (N * M)) % N = d := by
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right N M),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

theorem oddTwoUnit (k : Nat) : (2*(k+1)) % (2*k+1) = 1 % (2*k+1) := by
  have h : 2*(k+1) = 1+(2*k+1) := by omega
  rw [h, Nat.add_mod_right]

def moduleA : List (Nat × Nat) := [(2,3),(1,3),(1,4),(0,4)]
def moduleB : List (Nat × Nat) := [(2,3),(2,4),(1,4),(0,4)]
def piTable : List Nat := [8,1,7,2,0,5,6,3,4]
def rootAt (j : Nat) : Nat := (j+9-piTable.getD j 0)%9
def onSheet (j u : Nat) : Nat :=
   if u = 0 then 9 * rootAt j
   else (u+9*(if u > 2 then 1 else 2)*j)%81
def piece (j : Nat) : List (Nat × Nat) :=
   (if j%2=0 then moduleA else moduleB).map (fun (a,b) => (onSheet j a,onSheet j b))
def mixedEdges : List (Nat × Nat) :=
  [(0,36),(36,9),(9,27),(27,18)] ++ (List.range 9).flatMap piece
def mixedVertices : List Nat :=
  [0,9,18,27,36] ++ (List.range 9).flatMap (fun j => [1,2,3,4].map (onSheet j))
def signedDiff81 : List Nat := mixedEdges.flatMap (fun (a,b) => [(a+81-b)%81,(b+81-a)%81])

theorem routePerm : piTable.Nodup ∧ piTable.all (fun j => j<9) = true := by decide
theorem rootLoads : (List.range 9).map rootAt = [1,0,4,1,4,0,0,4,4] := by decide
theorem mixedVertexCert : mixedVertices.length = 41 ∧ mixedVertices.Nodup := by decide
theorem mixedEdgeCert : mixedEdges.length = 40 ∧ signedDiff81.Nodup := by decide
theorem mixedCovers : (List.range 80).all (fun i => signedDiff81.contains (i+1)) = true := by decide

#print axioms signedCarry
#print axioms normalizedPair
#print axioms lowRemainder
#print axioms oddTwoUnit
#print axioms routePerm
#print axioms rootLoads
#print axioms mixedVertexCert
#print axioms mixedEdgeCert
#print axioms mixedCovers
end KotzigAssemblyAudit
