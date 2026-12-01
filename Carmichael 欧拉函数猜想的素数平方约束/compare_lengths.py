"""Reproduce the stated standalone same-target character counts."""
import json
from pathlib import Path
import sys

if sys.platform == 'win32' and Path(sys.executable).resolve() != Path('D:/Anaconda3/envs/selfcontrol/python.exe').resolve():
    raise RuntimeError('Use D:/Anaconda3/envs/selfcontrol/python.exe')
root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / 'tools'))
import prooflen
candidate = (root / 'Proof.lean').read_text(encoding='utf-8')
candidate = candidate[:candidate.index('/-- Every positive')] + '\nend CarmichaelTotient.Counterexample\n'
baseline = (root / 'source/Baseline.lean').read_text(encoding='utf-8')
baseline = baseline[:baseline.index('\nexample :')]
counts = {'candidate_chars': len(prooflen.strip(candidate)), 'baseline_chars': len(prooflen.strip(baseline))}
saved = json.loads((root / 'source/comparison-lengths.json').read_bytes())
assert all(saved[key] == value for key, value in counts.items())
print(json.dumps(counts, indent=2))
