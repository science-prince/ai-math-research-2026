"""One tactic-line change only; exact four hypotheses and prior receipts unchanged."""
from pathlib import Path
from hashlib import sha256
import json
Q=Path(__file__).resolve().parent;P=Q.parent;V=P/'h2-v3-first-complement-local'
def H(b):return sha256(b).hexdigest()
def pin(n,hs):
    t=(V/n).read_bytes();assert H(t)==hs,n;return t
old=pin('WiderV3FirstComplementV1.lean','b6d1af4b74a20d7f19712f2e4f06db261231d1b51deb012ec31ad3a4b2e87493')
t=pin('STATIC-MANIFEST.json','2cc18282b04ca51decaf7a1613d8d7d63b3ada368ec09be346db3149d9aafa37')
R=pin('join.local.actual.json','b8becf731600733b7b5e902ddf0702049e4d310a4c033f0824158b149e9330ac')
r=json.loads(R);assert r['exit']==1 and r['guard'] is None and r['standAloneLocalH2AssemblyVerified'] is False
raw=pin('join.local.log',r['rawSHA256']);assert b'has type\n  \xe2\x84\x95 \xe2\x86\x92 \xe2\x84\x9a' in raw
delta=b'  unfold H2\n'
assert old.count(delta)==1
fixed=old.replace(delta,b'  dsimp only [H2]\n')
assert old.split(b'theorem unconditional')[0]==fixed.split(b'theorem unconditional')[0]
assert H(old.split(b'def H2 : Prop :=\n',1)[1].split(b'\n\ntheorem unconditional',1)[0])==H(fixed.split(b'def H2 : Prop :=\n',1)[1].split(b'\n\ntheorem unconditional',1)[0])
S=Q/'WiderV3FirstComplementV1.lean';S.open('xb').write(fixed)
info=json.loads(t);info.update(source=[S.name,len(fixed),H(fixed)],priorJoinActualSHA=H(R),
    repaired='Only zeta-reduce the local lets before introducing n; exact theorem/type preserved')
b=(json.dumps(info,indent=2,sort_keys=True)+'\n').encode()
(Q/'STATIC-MANIFEST.json').open('xb').write(b)
source=(V/'guard.py').read_text()
assert source.count(H(t))==1
source=source.replace(H(t),H(b)).replace('assert len(closure)==25','''assert len(closure)==25
prior=P/'h2-v3-first-complement-local'
pin(prior/'join.local.actual.json','b8becf731600733b7b5e902ddf0702049e4d310a4c033f0824158b149e9330ac')''')
source=source.replace("def mem():return",'''assert sha(B)==sha(prior/'TRANSITIVE-CLOSURE.json')=='0449d1f30412644bff85e2c63bc0cffda325b16249c11345d8819a5280f4e2ca'
def mem():return''')
(Q/'guard.py').open('x').write(source)
compile(source,'guard.py','exec')
print('V2',H(fixed),H(b))
