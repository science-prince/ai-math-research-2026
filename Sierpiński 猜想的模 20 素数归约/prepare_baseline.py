"""Extract the unmodified R1 dependency closure and add an exact-target adapter."""
from pathlib import Path
import hashlib
import json
import re

CASE = Path(__file__).resolve().parent
old = (CASE/'source/baseline-R1.lean').read_text(encoding='utf-8-sig')
new = (CASE/'Proof.lean').read_text(encoding='utf-8')
closure = old[old.index('lemma decomposition_of_identity'):old.index('lemma class_one_eighty_sixty_one')]
scale = old[old.index('lemma scale_decomposition'):old.index('-- The first remaining family')]
adapter = '''
theorem of_dvd {d n : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (h : HasSierpinskiDecomposition d) : HasSierpinskiDecomposition n := by
  obtain ⟨k, rfl⟩ := hd
  exact scale_decomposition (Nat.pos_of_mul_pos_left hn) h

theorem prime_nonexceptional {p : ℕ} (hp : p.Prime) (hmod : p % 20 ≠ 1) :
    HasSierpinskiDecomposition p := by
  by_cases hsmall : p ≤ 5
  · have hp2 := hp.two_le
    interval_cases p
    · exact ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact class_five_three 0
    · norm_num at hp
    · exact ⟨2, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · apply prime_outside_one_mod_sixty p hp (by omega)
    intro h
    apply hmod
    have h20 := congrArg (fun n : ℕ => n % 20) h
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 20 ∣ 60), Nat.one_mod] using h20

'''
tail = new[new.index('/-- Every prime divisor'):]
baseline = '''import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture

/-
Comparison baseline, Apache-2.0. The identity lemma, five class lemmas,
prime_outside_one_mod_sixty, and scale_decomposition are copied unchanged from
Krgrocon's merged R1 (PR #5503). They are not our contribution.
The adapter and final statements align it with exactly the new proof's goals.
-/
namespace SierpinskiEgyptianFractionConjecture.PrimeReduction

''' + closure + scale + adapter + tail
(CASE/'Baseline.lean').write_text(baseline,encoding='utf-8',newline='\n')

def measure(source):
    code = re.sub(r'/\-.*?\-/', '', source, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    return len(re.sub(r'\s+', '', code))

metrics = {'metric':'Unicode characters after removing comments and whitespace; both complete standalone files',
    'baseline': measure(baseline), 'candidate': measure(new),
    'baseline_sha256': hashlib.sha256(baseline.encode()).hexdigest(),
    'candidate_sha256': hashlib.sha256(new.encode()).hexdigest(),
    'comparison_scope':'Same mod-20 equivalence and counterexample prime-factor theorem; not the stronger R1/R2 reduction.',
    'attribution':'Krgrocon, merged upstream PR #5503; baseline adapter by science-prince.'}
metrics['reduction_percent'] = round(100*(metrics['baseline']-metrics['candidate'])/metrics['baseline'],2)
(CASE/'comparison.json').write_text(json.dumps(metrics,indent=2)+'\n',encoding='utf-8')
print(json.dumps(metrics))
