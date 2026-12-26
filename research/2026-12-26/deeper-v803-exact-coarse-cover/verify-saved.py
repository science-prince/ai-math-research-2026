
from pathlib import Path
from collections import Counter
from math import isqrt
import hashlib,json
D=Path(__file__).resolve().parent;P=D.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
m=json.loads((D/'MANIFEST.json').read_bytes())
for base,group in [(D,'artifacts'),(P,'dependencies')]:
 for p,k in m[group].items():
  b=(base/p).read_bytes();assert len(b)==k['bytes'] and sha(b)==k['sha256'],p
O=json.loads((P/'20261226-deeper-v800-coarse-flat/literal-coarse-cases.json').read_bytes())['cases']
H=json.loads((D/'exact-coarse-routes.json').read_bytes())
T=H['terminal'];R=H['tops'];assert len(R)==216 and len(T)==31
seen=Counter();counts=Counter()
def norm(L,U):
 u=[min(U[i:])for i in range(7)];l=L[:]
 l[0]=max(l[0],isqrt(max(0,4000000-u[1]**2)));l[1]=max(l[1],isqrt(max(0,4000000-u[0]**2)))
 return [max(l[:i+1])for i in range(7)],u
def go(L,U,a,b,route):
 op,*x=route;counts[op]+=1
 if op=='fixed':
  i,=x;w=O[i]
  assert (w['idx'],w['lo'],w['hi'],w['shape'],w['seam'])==(i,L,U,a,b)
  seen[op,i]+=1
 elif op=='held':
  i,=x;w=T[i];assert (w['idx'],w['lo'],w['hi'],w['key'][1:])==(i,L,U,[a,b])
  seen[op,i]+=1
 elif op=='impossibleRadius':
  assert not x and U[0]**2+U[1]**2<4000000
 elif op=='impossibleOrder':
  i,=x;assert L[i]>U[i]
 elif op=='narrow':
  l,u,r=x;assert norm(L,U)==(l,u);go(l,u,a,b,r)
 elif op=='split':
  i,c,l,u,r,t=x
  assert 0<=i<7 and L[i]<c<U[i]
  ll=L[:];rr=U[:];ll[i]=rr[i]=c
  assert (l,u)==([L,rr],[ll,U])
  go(*l,a,b,r);go(*u,a,b,t)
 else:raise ValueError(op)
for i,x in enumerate(R):
 assert (x['seed'],x['chartIndex'])==divmod(i,36)
 assert x['shape']==x['chartIndex']//2 and x['seam']==4*(x['chartIndex']%2)
 assert x['lo'][2:]==[2193,2635,2828,3113,3740] and x['hi'][2:]==[3034,3107,3195,3195,3785]
 go(x['lo'],x['hi'],x['shape'],x['seam'],x['route'])
assert seen==Counter([('fixed',x) for x in range(228)]+[('held',x) for x in range(31)])
assert counts['impossibleRadius']>=36
for k in ['V803CoarseRefinement','V804CoarseInventory',*['V804Coarse'+chr(i+65)for i in range(6)],'V804CoarseAll']:
 b=(D/(k+'.lean')).read_bytes();r=json.loads((D/(k+'-strict.json')).read_bytes())
 assert r['exit']==0 and r['module']==k and len(b)==r['bytes'] and sha(b)==r['sha'] and not r['stderr']
 o=r['stdout'].strip().splitlines()
 assert o and all(row.endswith('[propext, Classical.choice, Quot.sound]') or row.endswith('does not depend on any axioms') for row in o)
print('verified six-by-36 initial routes',dict(counts),'standard-only receipt checks')
