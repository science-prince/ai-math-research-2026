"""Audit a completed kernel log against the five expected declarations."""
import json
from pathlib import Path
import re
import sys

path = Path(sys.argv[1])
log = path.read_text(encoding='utf-8')
prefix = 'Erdos366.PowerfulProduct.'
expected = {prefix+x for x in ['full_iff_factorization','full_mul_iff_of_coprime',
                              'squarefree_full_transfer','full_product_equivalence']} | {'OMA.solution'}
items = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
audits = {name:sorted(x.strip() for x in text.split(',') if x.strip()) for name,text in items}
assert set(audits) == expected, 'Missing or unexpected declaration audit'
assert len(items) == len(expected), 'Duplicate declaration audit'
assert not re.search(r'error:|sorryAx',log)
assert all(set(vals) <= {'propext','Classical.choice','Quot.sound'} for vals in audits.values())
print(json.dumps({'verdict':'accepted','axioms':audits},indent=2))
