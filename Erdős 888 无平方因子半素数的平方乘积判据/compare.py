"""Count only the code needed for the same ordered H2 target; never the PNT port."""
from pathlib import Path
import hashlib, json, re
ROOT = Path(__file__).resolve().parent
def strip_comments(s):
    result, i, depth = [], 0, 0
    while i < len(s):
        if depth == 0 and s.startswith('--', i):
            j = s.find('\n',i); i = len(s) if j < 0 else j; continue
        if s.startswith('/-',i): depth += 1; i += 2; continue
        if depth and s.startswith('-/',i): depth -= 1; i += 2; continue
        if depth == 0: result.append(s[i])
        i += 1
    assert depth == 0
    return ''.join(result)
def count(s):
    code = strip_comments(s)
    code = re.sub(r'^import .*\n','',code,flags=re.M)
    return len(re.sub(r'\s+','',code))
old = (ROOT/'source/main-Erdos888.erdos_888.variants.semiprimes.R1.H2.lean').read_text(encoding='utf-8-sig')
new = (ROOT/'Proof.lean').read_text(encoding='utf-8')
# Exclude only the new standalone application that is NOT an H2 proof dependency.
new_core = new.split('\ntheorem requiredCondition')[0]+'\nend Erdos888.SquarefreeSemiprimes\n'
wrapper = (ROOT/'ExactH2.lean').read_text(encoding='utf-8').split('\nexample :')[0]
new_core += wrapper
main_path = ROOT/'source/main-Erdos888.erdos_888.variants.semiprimes.lean'
if main_path.exists():
    main = main_path.read_text(encoding='utf-8-sig')
    start = main.index('/-!\n# Square-product rigidity')
    end = main.index('\ntheorem OMA.solution',start)
    excerpt = main[start:end]
    (ROOT/'source/main-rigidity-excerpt.lean').write_text(excerpt.rstrip()+'\n',encoding='utf-8',newline='\n')
else:
    assert (ROOT/'source/main-rigidity-excerpt.lean').is_file()
result = {
 'comparison':'same ordered squarefree-semiprime H2; all helper proof code included',
 'metric':'Unicode characters excluding comments, whitespace, and imports',
 'baseline_author':'OrangeHeadz', 'baseline_pr':2643,
 'observed_main_commit':'65bff871c5343f19ba9a4d3b7e5c90c07e620841',
 'baseline_retrieval':'successful GitHub contents API ref=main capture; later immutable-ref readback failed HTTP 429/502, so exact equality to the contemporaneous main SHA is not asserted',
 'baseline_effective_characters':count(old),
 'candidate_effective_characters':count(new_core),
 'candidate_includes':'all Proof helpers through ordered_product, including both directions of the iff, plus exact H2 adapter',
 'excluded':'requiredCondition application; audit guards; documentation; no PNT or asymptotic counting code is counted in either side',
 'stronger_main_framework':'Main also proves prime-or-squarefree-semiprime rigidity; no stronger-result comparison percentage is claimed.',
 'mathematical_novelty':False,
 'source_sha256':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in ['Proof.lean','ExactH2.lean','source/main-Erdos888.erdos_888.variants.semiprimes.R1.H2.lean']}}
result['saved_characters']=result['baseline_effective_characters']-result['candidate_effective_characters']
result['reduction_percent']=round(100*result['saved_characters']/result['baseline_effective_characters'],2)
(ROOT/'verification/comparison.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,ensure_ascii=False,indent=2))
