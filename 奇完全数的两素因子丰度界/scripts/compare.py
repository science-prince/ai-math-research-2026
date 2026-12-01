"""Measure the complete called helper closure for one identical expanded target."""
from pathlib import Path
import hashlib
import json
import re

CASE = Path(__file__).resolve().parents[1]

def strip_comments(text):
    out=[]
    i=depth=0
    while i<len(text):
        if text.startswith('/-',i):
            depth+=1;i+=2
        elif depth and text.startswith('-/',i):
            depth-=1;i+=2
        elif depth:
            i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i)
            i=len(text) if j<0 else j
        else:
            out.append(text[i]);i+=1
    assert depth==0
    return ''.join(out)

candidate=(CASE/'Proof.lean').read_text(encoding='utf-8')
baseline=(CASE/'Baseline.lean').read_text(encoding='utf-8')
def common(t):
    return strip_comments(t[t.index('private lemma ordered_bound'):t.index('theorem not_perfect')])
assert common(candidate)==common(baseline), 'Common target changed'
def metric(t,start):
    closure=t[t.index(start):t.index('theorem not_perfect')]
    return len(re.sub(r'\s','',strip_comments(closure)))
before=metric(baseline,'private lemma sum_divisors_prime_pow_bound')
after=metric(candidate,'private lemma geometric_bound')
data={'target':'PerfectNumbers.TwoPrimeFactors.abundancy_bound',
      'expanded_target':'∀ p q a b : ℕ, p.Prime → q.Prime → Odd p → Odd q → 8 * (∑ d ∈ (p ^ a * q ^ b).divisors, d) < 15 * (p ^ a * q ^ b)',
      'metric':'Unicode code points excluding comments and whitespace; exact-target declarations and necessary called helper closure only',
      'baseline_kind':'Adapted same-target comparison using current-main @sukhman31 natural-number helpers; not raw whole upstream proof size',
      'baseline_declarations':['sum_divisors_prime_pow_bound','sum_divisors_prime_pow_lt','prime_power_bound','ordered_bound','abundancy_bound'],
      'candidate_declarations':['geometric_bound','prime_power_bound','ordered_bound','abundancy_bound'],
      'excluded':'imports, namespaces, comments, whitespace, identical not_perfect corollary; all unused upstream stronger branches',
      'common_target_code_identical':True,'baseline_characters':before,'candidate_characters':after,
      'reduction_characters':before-after,'reduction_percent':round(100*(before-after)/before,2),
      'candidate_sha256':hashlib.sha256((CASE/'Proof.lean').read_bytes()).hexdigest(),
      'baseline_sha256':hashlib.sha256((CASE/'Baseline.lean').read_bytes()).hexdigest(),
      'limitations':['Not a global shortest-proof claim.','The upstream prime-dependent bound is more general and often numerically sharper.','No new number theory or full odd-perfect-number solution.']}
(CASE/'verification/comparison.json').write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
print(json.dumps(data,indent=2,ensure_ascii=False))
