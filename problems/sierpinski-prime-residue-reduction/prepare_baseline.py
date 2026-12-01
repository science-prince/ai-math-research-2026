"""Compare only the four necessary R1 families with identical mod-20 glue."""
from pathlib import Path
import hashlib
import json
import re

CASE = Path(__file__).resolve().parent
old = (CASE/'source/baseline-R1.lean').read_text(encoding='utf-8-sig')
new = (CASE/'Proof.lean').read_text(encoding='utf-8')
def lemma(name):
    start = old.index('lemma '+name)
    end = re.search(r'\n(?:lemma |-- )', old[start+1:])
    assert end
    return old[start:start+1+end.start()].rstrip()+'\n\n'

helpers = ['decomposition_of_identity', 'class_five_three', 'class_five_four',
           'class_ten_seven', 'class_twenty_eleven', 'scale_decomposition']
closure = ''.join(lemma(name) for name in helpers)
divisor = new[new.index('theorem of_dvd'):new.index('theorem family_five_three')]
divisor = divisor.replace('mul_closed h (Nat.pos_of_mul_pos_left hn)',
                          'scale_decomposition (Nat.pos_of_mul_pos_left hn) h')
glue = new[new.index('theorem prime_nonexceptional'):]
for suffix in ['five_three', 'five_four', 'ten_seven', 'twenty_eleven']:
    glue = glue.replace('family_'+suffix, 'class_'+suffix)
baseline = '''import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture

/-!
Corrected mod-20 comparison, Apache-2.0. Only the identity helper, four used
class lemmas, and scaling lemma are retained verbatim from Krgrocon's merged
R1 (PR #5503). No mod-60 theorem, mod-15 family, or mod-60 branch is included.
The prime classifier, divisor interface and final targets are identical to
the candidate after renaming the family/scaling calls. Not our contribution.
-/
namespace SierpinskiEgyptianFractionConjecture.PrimeReduction

''' + closure + divisor + glue
assert 'class_fifteen_eleven' not in baseline
assert 'prime_outside_one_mod_sixty' not in baseline
assert '% 60' not in baseline
(CASE/'Baseline.lean').write_text(baseline,encoding='utf-8',newline='\n')

def measure(source):
    code = re.sub(r'/\-.*?\-/', '', source, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    return len(re.sub(r'\s+', '', code))

metrics = {'metric':'Unicode characters after removing comments and whitespace; both complete standalone files',
    'baseline': measure(baseline), 'candidate': measure(new),
    'baseline_sha256': hashlib.sha256(baseline.encode()).hexdigest(),
    'candidate_sha256': hashlib.sha256(new.encode()).hexdigest(),
    'comparison_scope':'Exact mod-20 equivalence and counterexample prime-factor theorem; identical classifier and final glue.',
    'retained_upstream_helpers':helpers,
    'removed_mod60_material':['class_fifteen_eleven','prime_outside_one_mod_sixty','small-prime adapter and mod60-to-mod20 bridge'],
    'dependency_edges':{'class_five_three':['decomposition_of_identity'],
      'class_five_four':['decomposition_of_identity'],'class_ten_seven':['decomposition_of_identity'],
      'class_twenty_eleven':['decomposition_of_identity'],'of_dvd':['scale_decomposition'],
      'prime_nonexceptional':['class_five_three','class_five_four','class_ten_seven','class_twenty_eleven'],
      'counterexample_prime_factors':['of_dvd','prime_nonexceptional'],
      'mod_twenty':['of_dvd','prime_nonexceptional']},
    'fairness':'No unused or stronger-goal declarations. Minimal reachable helper set for this direct specialization, not a global shortest-proof claim.',
    'supersedes':'Initial 3900-vs-2967 / 23.92% claim withdrawn as unfair.',
    'attribution':'Krgrocon, merged upstream PR #5503; direct mod-20 specialization by science-prince.'}
metrics['reduction_percent'] = round(100*(metrics['baseline']-metrics['candidate'])/metrics['baseline'],2)
normalized_baseline = baseline.replace('scale_decomposition','mul_closed')
for suffix in ['five_three','five_four','ten_seven','twenty_eleven']:
    normalized_baseline=normalized_baseline.replace('class_'+suffix,'family_'+suffix)
metrics['common_helper_names_metric']={'baseline':measure(normalized_baseline),'candidate':measure(new),
    'reduction_percent':round(100*(measure(normalized_baseline)-measure(new))/measure(normalized_baseline),2)}
decls=re.findall(r'(?m)^(?:lemma|theorem)\s+(\w+)',baseline)
reachable={'mod_twenty','counterexample_prime_factors'}
changed=True
while changed:
    before=set(reachable)
    for name in list(reachable):
        reachable.update(metrics['dependency_edges'].get(name,[]))
    changed=reachable!=before
assert set(decls)==reachable, (set(decls)-reachable,reachable-set(decls))
metrics['unused_declarations']=[]
metrics['same_classifier_after_family_renaming']=True
metrics['same_final_statements_and_proofs']=True
(CASE/'comparison.json').write_text(json.dumps(metrics,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:metrics[k] for k in ['baseline','candidate','baseline_sha256','candidate_sha256','reduction_percent']}))
