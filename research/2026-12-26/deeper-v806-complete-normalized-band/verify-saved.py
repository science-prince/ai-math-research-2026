
from collections import Counter
from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent;P=D.parent
def sha(x):return hashlib.sha256(x).hexdigest()
M=json.loads((D/'MANIFEST.json').read_bytes())
for base,g in [(D,'artifacts'),(P,'dependencies')]:
 for p,k in M[g].items():
  b=(base/p).read_bytes(); assert sha(b)==k['sha256'] and len(b)==k['bytes'],p
r=json.loads((D/'exact-residual-routing.json').read_bytes())
a=json.loads((P/'20261226-deeper-v803-exact-coarse-cover/exact-coarse-routes.json').read_bytes())['terminal']
x=json.loads((P/'20261226-deeper-v805-refit/flat-refits.json').read_bytes())
v=json.loads((P/'20261226-deeper-v799-nineteen-original-roots/exact-source-routing.json').read_bytes())
S=(P/'20261226-deeper-v795-exact-kink-boundary/V795KinkCover.lean').read_text()
K={int(i):([int(z)for z in [b,s,g]],json.loads(l),json.loads(u)) for i,b,s,g,l,u in re.findall(r'^def root([0-9]+) : Root := ⟨(\d+),(\d+),(\d+),\(fromArrays #(\[[0-9, ]*\]) #(\[[0-9, ]*\])\),',S,re.M)}
assert len(r)==len(a)==31
seen=set();rt=set();dest=Counter()
for i,(p,q)in enumerate(zip(r,a)):
 assert p['residue']==q['idx']==i and p['key']==q['key']
 L=q['lo'][:];U=q['hi'][:];f=p.get('fence')
 if f:
  j,rule,axis,c=f;y=x[j];assert y['source']=='V719' and y['key']==p['key'][1:]+[c] and j not in seen;seen.add(j)
  if rule=='end_lower_strict':
   assert y['L']==L and y['U']==U[:axis]+[c]+U[axis+1:];L[axis]=c
  else:
   assert rule=='end_upper_strict' and y['U']==U and y['L']==L[:axis]+[c]+L[axis+1:];U[axis]=c
 k=p['target'];dest[k]+=1
 if k!='V665':L,U=[max(L[:i+1])for i in range(7)],[min(U[i:])for i in range(7)]
 if k=='V799':
  j=p['root'];assert K[j]==(p['key'],L,U) and q['chart']==v[j]['chart'] and j not in rt
  rt.add(j)
 else:
  j=p['refit'];y=x[j];assert y['source']==k and y['key']==p['key'] and (y['L'],y['U'])==(L,U) and j not in seen
  seen.add(j)
assert rt==set(range(19)) and seen==set(range(16)) and dest=={'V665':6,'V721':6,'V799':19}
for n in ['V806CoarseCore',*[f'V806Residual{i}'for i in range(4)],'V806CompleteNormalizedBand']:
 b=(D/(n+'.lean')).read_bytes();z=json.loads((D/(n+'-strict.json')).read_bytes())
 assert (len(b),sha(b),n,0)==(z['bytes'],z['sha'],z['module'],z['exit'])
 assert not z['stderr'] and all(y.endswith('[propext, Classical.choice, Quot.sound]')for y in z['stdout'].strip().splitlines())
print('V806 exact zero-unresolved join',dict(dest),'4 closed fences and 19 verified literal links')
