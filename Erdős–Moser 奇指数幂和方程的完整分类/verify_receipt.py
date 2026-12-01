"""Verify preserved evidence; this script does not run Lean or issue a new verdict."""
from pathlib import Path
import hashlib,json,re
case=Path(__file__).resolve().parent
receipt=json.loads((case/'verification/local-exact-verdict.json').read_text(encoding='utf-8'))
assert receipt['verdict']=='accepted' and receipt['exit_code']==0
allowed={'propext','Classical.choice','Quot.sound'}
for path,digest in receipt['inputs'].items():
    assert hashlib.sha256((case/path).read_bytes()).hexdigest()==digest,path
logpath=case/'verification'/receipt['log']
assert hashlib.sha256(logpath.read_bytes()).hexdigest()==receipt['log_sha256']
log=logpath.read_text(encoding='utf-8')
assert 'sorryAx' not in log and not re.search(r':\d+:\d+: error:',log)
for name,expected in receipt['axioms'].items():
    matches=re.findall("'"+re.escape(name)+r"' depends on axioms: \[(.*?)\]",log,re.S)
    assert matches,name
    actual={x.strip() for x in matches[-1].split(',') if x.strip()}
    assert actual==set(expected) and actual<=allowed,name
print(json.dumps({'preserved_receipt_consistent':True,'proof_sha256':receipt['proof_sha256'],'new_lean_run':False},indent=2))
