"""Fair closure sizes for the one shared natural four-tuple endpoint."""
from pathlib import Path
import hashlib
import json
import re
import sys

assert Path(sys.executable).resolve() == Path('D:/Anaconda3/envs/selfcontrol/python.exe').resolve()
root=Path(__file__).resolve().parent
proof=(root/'Proof.lean').read_text(encoding='utf-8')
baseline=(root/'Baseline.lean').read_text(encoding='utf-8')
plus=proof[proof.index('theorem plus_square'):proof.index('\ntheorem minus_square')]
target=proof[proof.index('theorem regularExtension_four_tuple'):proof.index('\nend DiophantineTuple.RegularCompletion')]
candidate_closure=plus+target
baseline_closure=baseline[baseline.index('private theorem regularExtension_formula'):baseline.index('\nend DiophantineTuple.RegularCompletionBaseline')]
def strip(s):
    return re.sub(r'\s+', '', re.sub(r'--[^\n]*','',re.sub(r'/\-.*?\-/','',s,flags=re.S)))
def normalize(s, names):
    # Identifier normalization only; preserve binders, types, tactics and proof terms.
    for index,name in enumerate(names):
        s=re.sub(r'\b'+re.escape(name)+r'\b',f'h{index}',s)
    return s
raw_c,raw_b=map(lambda s:len(strip(s)),[candidate_closure,baseline_closure])
norm_c=len(strip(normalize(candidate_closure,['plus_square'])))
norm_b=len(strip(normalize(baseline_closure,['regularExtension_formula','regularExtension_sq_roots'])))
verdict=json.loads((root/'verification/latest-verdict.json').read_text(encoding='utf-8'))
hashes={name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in ['Proof.lean','Baseline.lean']}
assert verdict['verdict']=='accepted'
assert verdict['proof_sha256']==hashes['Proof.lean']
assert verdict['baseline_sha256']==hashes['Baseline.lean']
rec=dict(target='DiophantineTuple.RegularCompletion.regularExtension_four_tuple',
         baseline_target='DiophantineTuple.RegularCompletionBaseline.regularExtension_four_tuple',
         same_expanded_statement_checked=True,
         baseline_attribution='@galkatz373 PR128683 head b2ebaf4f053a5934cbdb0b8dadd8dffa6bd5a329; only two required helpers, with the same Finset adapter as candidate',
         method='Unicode characters excluding whitespace and comments; whole declarations plus their necessary in-file helper closure; no imports, namespaces or audit commands',
         candidate_helpers=['plus_square'],
         baseline_helpers=['regularExtension_formula','regularExtension_sq_roots'],
         raw=dict(candidate=raw_c,baseline=raw_b,saved=raw_b-raw_c,percent=100*(raw_b-raw_c)/raw_b),
         normalized_helper_names=dict(candidate=norm_c,baseline=norm_b,saved=norm_b-norm_c,percent=100*(norm_b-norm_c)/norm_b),
         proof_sha256=hashes['Proof.lean'],baseline_sha256=hashes['Baseline.lean'],
         local_verdict='accepted for both',log=verdict['log'],
         exclusions='No count of the unrelated Euler-Jones, congruence, positive smaller-twin descent, five-tuple reduction, integer classification, minus-square or six-certificate declarations.',
         scope='This is a shorter same-target adaptation, not a reduction of the full stronger 509-line prior PR or of the earlier regularity criterion.')
(root/'verification/length-comparison.json').write_text(json.dumps(rec,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'raw':rec['raw'],'normalized_helper_names':rec['normalized_helper_names']},indent=2))
