
# Transport normalized V781 geometry into exact non-heuristic data suitable for native Lean reflection.
from pathlib import Path
from math import lcm
from fractions import Fraction as F
from itertools import product
from collections import Counter
from hashlib import sha256
import sys,json,runpy
P=Path("lts-research-recovery")
D=P/"20261226-deeper-v781-uniform-sixty-two-earlier-pieces"
def use(p,sha):
 q=p.read_bytes();assert sha256(q).hexdigest()==sha;return q
M=use(D/'MANIFEST.json','11e0fd2dd88a0c8dfc3bd58ba0b66770a1173b7b299bb7ab6eecb5992f7375ff')
audit=json.loads(use(D/'earlier-independent-exact-actual.json','06ad932bf33edda8f59c9fe1eb020a185d51b2fec91308e55f04893b19a127aa'))
scout=json.loads(use(D/'earlier-scout-candidates.json','85901798493c438d1f55b2ab7d2b4177d325e5c474789336c979496f8fff8ee0'))
use(D/'replay-uniform-cases.py','617d704dd07f3fc1d5de634008158ab459a1bd899460f0b51a2cb3eacf241083')
W=runpy.run_path(str(D/'replay-uniform-cases.py'))
TP=10**6; S=4*TP; Q=W['Q']; cap=W['CAP'];assert cap==6390

G,boxes=[],[]
arcTypes=['raw-stable','low-square-log-tangent','acute-polygon','zero','flat']
arcs=[[]for _ in arcTypes]; counts=Counter(); totalCorners=0; totalSteps=0; totalWalks=0; classes={}
for idx,(record,cand) in enumerate(zip(audit['rows'],scout,strict=True)):
 L,U=cand['lo'],cand['hi'];ky=cand['key']
 box=cand['box'];assert record['key']==[box,*ky]
 cls=classes.setdefault(tuple(ky[:2]),len(classes))
 fit=cand['fit']
 v=record['result']
 assert v==W['audit'](tuple(ky),L,U,fit['affine'],fit['positiveCirculation'],'split')
 assert U[4]+U[5]<=cap and v['fitLo']==L and v['fitHi']==U
 boxes.append(dict(n=idx,box=box,seed=ky,lower=L,upper=U,chartClass=cls))
 LL,UU=[L[0]**2,L[1]**2,*L[2:]],[U[0]**2,U[1]**2,*U[2:]]
 l,hi=LL+[5013]*7,UU+[5013]*7
 lr,hr=L+[5013]*7,U+[5013]*7
 Ly=W['intervals'](LL[:2],UU[:2])+[((-1,-1),-S)]
 Me=W['intervals'](LL[2:6],UU[2:6])+[((1,-1,0,0),0),((0,1,-1,0),0),((0,0,1,-1),0),((0,0,1,1),cap)]
 Hi=W['intervals'](LL[6:],UU[6:])
 rows=[(r+(0,)*5,b) for r,b in Ly]+[((0,0)+r+(0,),b)for r,b in Me]+[((0,)*6+r,b)for r,b in Hi]
 vp=W['P']['extremal'](Ly,2)
 assert all(y.denominator==1 if isinstance(y,F) else isinstance(y,int) for p in vp for y in p)
 vp=[tuple(map(int,q)) for q in vp]
 wt={};C=W['W']['charts'](*ky[:2])
 for w,walk in fit['positiveCirculation']:
  for i,j,st in walk:
   assert st=='ordinary' and (C[i,j] in [0,1])
   wt[i,j]=wt.get((i,j),0)+w
 by={}
 for s,t,ty,abc,cnt,T in v['arcs']:
  assert ty=='ordinary' and wt[s,t]==cnt
  i,j=sorted((s,t));a,b,c=map(F,abc)
  R=[F(0)]*8;R[-1]=c
  for k,val in ((i,a),(j,b)):
   if l[k]!=hi[k]:
    assert k<7
    R[k]+=val/(hi[k]-l[k]);R[-1]-=l[k]*R[k]
  by[s,t]=(R,cnt,T)
 D0=int(v['divisor']);D=lcm(D0,*(x.denominator for r,_,_ in by.values() for x in r));g=D//D0
 rowA=[int(x)*g for x in v['linearNum']]
 const=int(v['constantNum'])*g
 alledges={}
 for (s,t),(r,c,T) in by.items():
  i,j=sorted((s,t));a,b,c,d=l[i],hi[i],l[j],hi[j]
  uu=int(r[i]*D) if i<7 else 0;vv=int(r[j]*D) if j<7 else 0;ww=int(r[-1]*D)
  assert [F(int(z*D),D)for z in r]==r
  V,CAT=W['lower_rectangle'](i,j,'ordinary',L,U,vp)
  assert T==CAT and T in arcTypes
  f={(p,q):h for p,q,h in V}
  assert all(uu*p+vv*q+ww<=D*h for p,q,h in V)
  totalCorners+=len(V); counts[T]+=1
  pre=[idx,s,t,a,b,c,d,uu,vv,ww,D]
  if T=='raw-stable':
   assert 2<=i and min(a,c)>=2000 and max(b-c,d-a)<=2000
   z=pre+[f[p,q] for p,q in ((a,c),(a,d),(b,c),(b,d))]
  elif T=='low-square-log-tangent':
   assert i<2<=j<6
   A,B=lr[i],hr[i]; assert a==A*A and b==B*B
   assert A>0 and c>=2000 and max(B-c,d-A)<=2000 and a+c*c>=S and b+S<=c*c
   L0=[W['angle'](Q(p,r0)) for p,r0 in ((A,c),(A,d),(B,c),(B,d))]
   assert L0[1]<=L0[0] and L0[3]<=L0[2]
   for p,tl,tu in ((a,*L0[:2]),(b,*L0[2:])):
    for q in set((c,d)):
     bound=F(tl) if c==d else tl-(tl-tu)*F(d-c if q==c else d+7*c,8*c)
     assert uu*p+vv*q+ww<=D*f[p,q]<=D*bound
   z=[idx,s,t,A,B,c,d,uu,vv,ww,D,*L0]
  elif T=='acute-polygon':
   assert (i,j)==(0,1)
   rt=W['P']['root_down'](min(x*y for x,y in vp));assert rt>0
   a0=max(a,S-d);b0=max(a0,min(b,S-c));g0=lambda p:max(c,S-p)
   points=[(a0,d),(b,d),(a0,g0(a0)),(b0,g0(b0)),(b,g0(b))]
   assert set(points)==set(f)
   z=[idx,s,t,a,b,c,d,rt,uu,vv,ww,D,*[f[p] for p in points]]
  elif T=='zero':
   assert i<2 and j==6 and all(v==0 for v in f.values())
   z=pre
  else:
   assert hr[j]>=2000 and len(set(f.values()))==1 and lr[i]>0
   assert min(f.values())==W['angle'](max(Q(lr[i],hr[j]),Q(hr[i],hr[j])))
   z=pre+[lr[i],hr[i],hr[j],int(i<2),int(j<2),min(f.values())]
  arcs[arcTypes.index(T)].append(z)
  alledges[s,t]=[s,t,bool(C[s,t]),[int(x*D)for x in r[:7]],ww]
 walks=[];weight={}
 sumA=[0]*7;sumC=0
 for w,circuit in fit['positiveCirculation']:
  route=[]
  assert all(ab[1]==bc[0] for ab,bc in zip(circuit,circuit[1:]+circuit[:1]))
  for i,j,ty in circuit:
   step=alledges[i,j];route.append(step)
   weight[i,j]=weight.get((i,j),0)+w
   sumC+=w*(step[4]-step[2]*D*TP)
   for k,x in enumerate(step[3]):sumA[k]+=w*x
  walks.append([w,route])
 totalWalks+=len(walks);totalSteps+=sum(len(v)for _,v in walks)
 assert weight==wt and sumA==rowA and sumC==const
 fitrows=[];baseA=[0]*7;bound=0
 for tag,m in v['domainMultiplier']:
  raw,N=rows[tag];X=int(m)*g;assert X>0
  for k,a in enumerate(raw):baseA[k]+=X*a
  bound+=X*N;fitrows.append([X,raw,N])
 assert baseA==[-x for x in rowA] and F(const-bound,D)==F(v['margin'])>0
 G.append(dict(denom=D,linear=rowA,constant=const,walks=walks,domain=fitrows))
assert len(G)==len(boxes)==62 and totalCorners==1926 and sum(counts.values())==604 and len(arcs[-1])==19
assert sum(len(x['domain'])for x in G)==350
facts=dict(cells=len(G),domains=350,arcs=dict(counts),corners=totalCorners,walks=totalWalks,signedSteps=totalSteps,
  chartModes=len(classes),cap=cap,maxDenominator=max(x['denom']for x in G),strictlyPositive=True)
if '--json' in sys.argv: print(json.dumps(dict(rows=G,boxes=boxes,arcTypes=arcTypes,arcRows=arcs,chartModes=[list(k)for k in classes],facts=facts),sort_keys=True,separators=(',',':')))
else:print(json.dumps(facts,sort_keys=True))
