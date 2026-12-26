
from collections import Counter
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import hashlib,json,re
D=Path(__file__).resolve().parent;P=D.parent
sha=lambda x:hashlib.sha256(x).hexdigest()
M=json.loads((D/'MANIFEST.json').read_bytes())
for base,g in [(D,'artifacts'),(P,'dependencies')]:
 for x,k in M[g].items():
  b=(base/x).read_bytes();assert len(b)==k['bytes'] and sha(b)==k['sha256'],x
S=P/'20261225-deeper-v602-split/A023393HighestBandV638.lean'
atlas=[(list(map(int,a.split(',')))[1:],list(map(int,b.split(',')))[1:])for a,b in re.findall(r'\(\[([\d,]+)\],\[([\d,]+)\]\)',S.read_text().split('def shapeAtlas',1)[1].split('def labels',1)[0])]
assert len(atlas)==18
PI=F(3141592654,10**9);T=10**6
atan=lambda m,q:sum((F((-1)**i,(2*i+1)*q**(2*i+1))for i in range(m)),F(0))
assert 16*atan(17,5)-4*atan(16,239)<PI
def norm(L,U):
 l=L[:];u=[min(U[i:])for i in range(7)]
 l[0]=max(l[0],isqrt(max(0,4000000-u[1]**2)));l[1]=max(l[1],isqrt(max(0,4000000-u[0]**2)))
 return [max(l[:i+1])for i in range(7)],u
K=Counter();A=set();I=0;mm=[]
def go(L,U,x,C):
 global I
 assert x['input']==[L,U]
 l,u=norm(L,U);assert (l,u)==(x['lo'],x['hi'])
 tag=x['status'];K[tag]+=1
 if tag=='split':
  i,c=x['axis'],x['cut'];assert l[i]<c<u[i]
  lu=u[:];rl=l[:];lu[i]=rl[i]=c
  go(l,lu,x['left'],C);go(rl,u,x['right'],C)
 elif tag=='walk':
  [(w,E,n)]=x['witnesses'];assert w>0
  t=0
  for (i,j,b,k,L0,U0,H0),c in zip(E,E[1:]+E[:1]):
   assert j==c[0] and 0<=i<14 and 0<=j<14 and i!=j
   C0=[c for c in C if i in c and j in c];assert C0 and all((c.index(i)>c.index(j))==b for c in C0)
   p,q=sorted((i,j));L=l+[5013]*7;U=u+[5013]*7
   assert (L0,U0,H0)==(L[p],min(U[p],U[q]),U[q]) and 0<L0<=U0<=H0
   assert 0<=k<=500000
   if k:
    z=max(F(0),*(F(y*y+H0*H0-4000000,2*y*H0)for y in [L0,U0]))
    W=(F(k,T)*PI)**2
    assert z<=(F(0) if k==500000 else 1-W/2+W*W/24-W*W*W/720)
    A.add((L0,U0,H0,k))
   t+=k-b*T;I+=1
  assert t==n==x['ticks']>0;mm.append(t)
 else:raise ValueError(tag)
rows=json.loads((D/'flat-refits.json').read_bytes())
for i,r in enumerate(rows):
 s,g=r['key'][:2] if r['source']=='V719' else r['key'][1:]
 a,b=atlas[s];L=[6,1,*a[:2],0,*a[2:]] if g==0 else [6,*a[:2],0,*a[2:],1]
 U=[6]
 for j in range(7):
  U.append(j+7);U.extend(v for u,v in zip(b,a)if u==j)
 go(r['L'],r['U'],r['tree'],[L,U])
 n=f'V805Refit{i:02}';b=(D/(n+'.lean')).read_bytes();z=json.loads((D/(n+'-strict.json')).read_bytes())
 assert (len(b),sha(b),n,0)==(z['bytes'],z['sha'],z['module'],z['exit'])
 assert not z['stderr'] and z['stdout'].strip().endswith('[propext, Classical.choice, Quot.sound]')
assert len(rows)==16 and K=={'split':317,'walk':333}
print('saved V805 replay',dict(K),'arc occurrences',I,'distinct nonzero gates',len(A),'min positive ticks',min(mm))
