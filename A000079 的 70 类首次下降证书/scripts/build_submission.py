"""Assemble the one-file submission from local lemmas and independently computed data.

The JSON is untrusted witness data: all certificates are rechecked by Lean's kernel.
Run with D:/Anaconda3/envs/selfcontrol/python.exe.
"""
import json
from pathlib import Path

root = Path(__file__).resolve().parent.parent
trace = (root / 'Trace.lean').read_text(encoding='utf-8')
certificates = (root / 'Certificates.lean').read_text(encoding='utf-8')
results = json.loads((root / 'scout/a000079_h1_results.json').read_text(encoding='utf-8'))
pairs = [(f['residue'], f['first_descent_k']) for f in results['families']]
assert len(pairs) == 70 and len(set(r for r, _ in pairs)) == 70
rows = [', '.join(f'({r}, {k})' for r, k in pairs[i:i + 6]) for i in range(0, len(pairs), 6)]
schedule = ',\n    '.join(rows)
start = '''import OMAReductions.R_oeis_a000079_R1_H4_R1

-- Step: oeis-a000079.R1.H4.R1.H1
-- Credit: @science-prince
-- Exact first descent for all 70 residue families, with sharp bounds.
-- Each finite certificate is checked by decide in Lean's kernel.
-- This proves this reduction step only, not the Collatz conjecture.

'''
body = trace.split('\n', 1)[1].strip() + '\n\n'
body += certificates.split('\n', 1)[1].strip() + '\n\n'
tail = '''namespace OMA.HailstoneCertificate

/-- Pairs of residue and exact first descent time, in ordinary hailstone steps. -/
def schedule : List (ℕ × ℕ) :=
  [SCHEDULE]

def residues : List ℕ := schedule.map Prod.fst

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem schedule_checked : ∀ p ∈ schedule,
    p.2 ≤ 21 ∧ firstDrop 8192 p.1 p.2 = true ∧
      contracts 8192 p.1 p.2 6561 10433 = true := by
  decide

/-- The first descent time, its minimality, and a quantitative contraction. -/
theorem first_descent (n : ℕ) (h : n % 8192 ∈ residues) :
    ∃ k : ℕ, k ≤ 21 ∧ hailstoneStep^[k] n < n ∧
      (∀ j < k, n ≤ hailstoneStep^[j] n) ∧
      8192 * hailstoneStep^[k] n ≤ 6561 * n + 10433 := by
  obtain ⟨⟨r, k⟩, hm, he⟩ := List.mem_map.mp h
  change r = n % 8192 at he
  have hc := schedule_checked (r, k) hm
  have hn : 8192 * (n / 8192) + r = n := by
    rw [he]
    exact Nat.div_add_mod n 8192
  have hd := firstDrop_sound 8192 r k hc.2.1 (n / 8192)
  have hb := contracts_sound 8192 r k 6561 10433 hc.2.2 (n / 8192)
  rw [hn] at hd hb
  exact ⟨k, hc.1, hd.1, hd.2, hb⟩

/-- The family containing 191 attains the uniform upper bound. -/
theorem sharp_witness :
    (∀ j : Fin 21, 191 ≤ hailstoneStep^[j.val] 191) ∧
      hailstoneStep^[21] 191 = 154 := by
  decide

/-- Twenty-one is the least uniform ordinary-step bound for these classes. -/
theorem optimal_uniform_bound (K : ℕ) :
    (∀ n : ℕ, n % 8192 ∈ residues →
      ∃ k : ℕ, k ≤ K ∧ hailstoneStep^[k] n < n) ↔ 21 ≤ K := by
  constructor
  · intro h
    by_contra hK
    obtain ⟨k, hk, hd⟩ := h 191 (by decide)
    have ht : k < 21 := by omega
    exact (not_lt_of_ge (sharp_witness.1 ⟨k, ht⟩)) hd
  · intro hK n hn
    obtain ⟨k, hk, hd, _, _⟩ := first_descent n hn
    exact ⟨k, le_trans hk hK, hd⟩

/-- The contraction's additive constant is attained at the first descent. -/
theorem contraction_witness :
    firstDrop 8192 1247 21 = true ∧
      hailstoneStep^[21] 1247 = 1000 ∧
      8192 * hailstoneStep^[21] 1247 = 6561 * 1247 + 10433 := by
  decide

/-- No smaller nonnegative constant works at every first descent. -/
theorem optimal_contraction_constant (C : ℕ)
    (h : ∀ n k : ℕ, n % 8192 ∈ residues →
      hailstoneStep^[k] n < n → (∀ j < k, n ≤ hailstoneStep^[j] n) →
      8192 * hailstoneStep^[k] n ≤ 6561 * n + C) : 10433 ≤ C := by
  have hd := firstDrop_sound 8192 1247 21 contraction_witness.1 0
  simp only [Nat.mul_zero, Nat.zero_add] at hd
  have hc := h 1247 21 (by decide) hd.1 hd.2
  rw [contraction_witness.2.1] at hc
  omega

end OMA.HailstoneCertificate

theorem OMA.solution : OMA.R_oeis_a000079_R1_H4_R1.H1 := by
  intro n _ _ h
  change n % 8192 ∈ OMA.HailstoneCertificate.residues at h
  obtain ⟨k, _, hd, _, _⟩ := OMA.HailstoneCertificate.first_descent n h
  exact ⟨k, hd⟩
'''.replace('SCHEDULE', schedule)
output = root / 'proofs/oeis-a000079.R1.H4.R1.H1.lean'
output.write_text(start + body + tail, encoding='utf-8', newline='\n')
print(f'Wrote {output}: {len(pairs)} certificate entries')
