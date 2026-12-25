# V755 independent producer-free replay of the two selected V753 shape-12 pieces.
import hashlib
import itertools as I
import json
import math
import sys
import time
from fractions import Fraction as F
from functools import lru_cache

S=4000000
T=1000000
PI=F(3141592654,10**9)
ANCHORS=[
 ("V753","3c0509b3678859df9792ddfe838731fae7c67707cf8cc8b983e85055c3bed338"),
 ("V730","dfd1ed6528d61144c8a6fa5499d359c0c535fbe3aa3ce80f2cb800ead499015d"),
 ("V745","936c5f35df494c173bb8e049dceb98b5cccb66cf2974c416156772fac8cf9e91"),
 ("V752","7a48b97c3a579967beda7066fe7d20c857897df0cdf016a076d3a2d9810734a1"),
 ("V750","93c5313b091418e797a20740d5417c3f290695e662e264925db3d4da2f0c730a"),
]
CYCLES=((1,3,4,2,5),(2,5,6,7,8,9,4))
CHART=(3,4,2,5)
SLOTS=(0,2,3,5)
KEYS={(12,0,1),(12,4,1)}

def pi_certificate():
 def bracket(q,n):
  vals=[]
  for k in (n,n+1):
   vals.append(sum((F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(k)), F(0)))
  return sorted(vals)
 x,y=F(1,5),F(1,239)
 z=F(2,5)/(1-x*x)
 w=2*z/(1-z*z)
 assert 0<4*x<1 and (w-y)/(1+w*y)==1
 a,b=bracket(5,10),bracket(239,4)
 assert 3<16*a[0]-4*b[1]<16*a[1]-4*b[0]<PI<4

def dot(r,z):
 return sum(v*x for v,x in zip(r,z))

def extremal(forms,n):
 found=set()
 for eq in I.combinations(forms,n):
  a=[list(map(F,row))+[F(b)] for row,b in eq]
  for col in range(n):
   piv=next((j for j in range(col,n) if a[j][col]), None)
   if piv is None:break
   a[col],a[piv]=a[piv],a[col]
   c=a[col][col]
   a[col]=[x/c for x in a[col]]
   for k in range(n):
    if k==col or not a[k][col]:continue
    c=a[k][col];a[k]=[x-c*y for x,y in zip(a[k],a[col])]
  else:
   v=tuple(row[-1] for row in a)
   if all(dot(row,v)<=rhs for row,rhs in forms):found.add(v)
 assert found and all(x.denominator==1 for v in found for x in v)
 return sorted(tuple(int(x) for x in v) for v in found)

def intervals(box):
 out=[]
 for i,(a,b) in enumerate(box):
  out.extend([(tuple(int(i==j) for j in range(len(box))),b),
              (tuple(-int(i==j) for j in range(len(box))),-a)])
 return out

def qp(x,y):
 return F(x*x+y*y-S,2*x*y)

@lru_cache(maxsize=None)
def taylor(n):
 y=F(n)*PI/T
 return sum(((-1)**j*y**(2*j)/math.factorial(2*j) for j in range(8)),F(0))

@lru_cache(maxsize=None)
def tick(q):
 assert 0<=q<=1
 if not q:return 500000
 x,y=0,500001
 while y-x>1:
  z=(x+y)//2
  if taylor(z)>=q:x=z
  else:y=z
 assert x==0 or taylor(x)>=q
 return x

def root_down(v):
 n=math.isqrt(v*T*T)
 assert n*n<=v*T*T<(n+1)**2 and n>0
 return n

def diag(r,R):
 h=(R*R-1000000)*T*T;v=math.isqrt(h-1)+1
 assert (v-1)**2<h<=v*v and 1000<r<=R
 rat=F(2000*T,R*v)/PI
 assert rat>0 and (rat*PI*R)**2*(R*R-1000000)<=4000000
 lo=rat*T*(R-r)
 return tick(qp(R,R))+lo.numerator//lo.denominator

def replay_edge(i,j,low,high,med,L,U):
 i,j=sorted((i,j))
 assert j>=2 and i>0
 if i==1:
  assert j in (3,5) and U[1]**2<=3*(L[j]**2-S)
  x=med[j-2];p=low[1]
  return tick(F((p+x*x-S)*T,2*x*root_down(p)))
 if j<=5:
  x,y=med[i-2],med[j-2]
  return diag(x,min(U[i],U[j])) if x==y else tick(qp(x,y))
 if i<=5:
  x=med[i-2]
  if j==6:return tick(qp(x,high))
  assert (i,j)==(4,9) and L[i]>=3013
  return tick(qp(x,5013))
 if i==6:
  assert j==7
  return tick(qp(high,5013))
 assert (i,j) in ((7,8),(8,9))
 return tick(qp(5013,5013))

def backward(x,y,g):
 if 1 in (x,y):
  assert x<7 and y<7
  rank={6:0,1:1 if g==0 else 9, **{z:2+2*i for i,z in enumerate(CHART)}}
 else:
  rank={6:0,**{7+j:2*j+1 for j in range(7)},**{z:2*i+2 for z,i in zip(CHART,SLOTS)}}
 return rank[x]>rank[y]

def main():
 t=time.perf_counter();pi_certificate()
 raw=sys.stdin.buffer.read().splitlines(keepends=True)
 assert len(raw)==5 and [hashlib.sha256(v).hexdigest() for v in raw]==[h for _,h in ANCHORS]
 cert,other,old,budget,fence=map(json.loads,raw)
 assert budget["sourceBudget"]==ANCHORS[2][1] and budget["evenClosedCap"]==6376
 assert budget["strictSumCap"]==6375 and fence["actualStrictR4Shape12"]==3108
 old_rows={(r["mode"][0],r["mode"][1],p["k"]):p for r in other["rows"]
           if r["box"]==0 for p in r["parts"] if p["closure"] is None}
 assert len(old_rows)==16
 replacements={tuple(a["mode"]):a for a in old["verifiedModePieces"]}
 winners=[r for r in cert["rows"] if r["chosen"] is not None]
 assert {tuple(r["key"]) for r in winners}==KEYS and len(winners)==2
 edge_values=0
 final={}
 for row in winners:
  k=tuple(row["key"]); g=k[1]; L,U=old_rows[k]["lo"][:],old_rows[k]["hi"][:]
  assert replacements[k]["extendedAAdjacentFence"]==3108 and replacements[k]["occupiedSlots"]==list(SLOTS)
  U[4]=min(U[4],3108)
  U=[min(U[i:]) for i in range(7)]
  assert L==row["lo"] and U==row["hi"] and U[4]+U[5]<6376
  lp=extremal(intervals([(L[i]**2,U[i]**2) for i in range(2)])+[((-1,-1),-S)],2)
  mp=extremal(intervals(list(zip(L[2:6],U[2:6])))+
              [((1,-1,0,0),0),((0,1,-1,0),0),((0,0,1,-1),0),((0,0,1,1),6376)],4)
  assert [list(x) for x in lp]==row["low"] and len(lp)==3
  assert [list(x) for x in mp]==row["radiiVertices"] and len(mp)==16
  vals=[]
  for cycle in CYCLES:
   edges=tuple(zip(cycle,cycle[1:]+cycle[:1]))
   wrap=sum(backward(i,j,g) for i,j in edges);assert wrap==1
   vals.append([sum(replay_edge(i,j,p,H,h,L,U) for i,j in edges)-T
                for p,H,h in I.product(lp,(L[6],U[6]),mp)])
   edge_values+=len(edges)*96
  w=row["chosen"];assert w["recipes"]==[[list(c),[],1] for c in CYCLES]
  assert vals==w["scores"] and [min(z) for z in vals]==[-9216,-27711]
  x,y=w["mix"];assert x==783713201 and y==474976503
  normalized=F(min(x*u+y*v for u,v in zip(*vals)),x+y)
  assert str(normalized)==w["min"]=="43940345/47149"
  simplified=min(8*u+5*v for u,v in zip(*vals))
  assert simplified==14634 and min(5*u+3*v for u,v in zip(*vals))==6952
  final[",".join(map(str,k))]=dict(vertices=96,ordinaryMinima=[min(z) for z in vals],
      proposedMixMargin=str(normalized),simplerWeights=[8,5],simplerMargin=str(F(simplified,13)))
 assert edge_values==2304
 print(json.dumps(dict(wholeModes=0,closedParts=2,residualOriginalModes=6,residualParts=14,
                     exactEdgeValues=edge_values,legalVertices=192,results=final,
                     elapsedSeconds=round(time.perf_counter()-t,6)),sort_keys=True))

if __name__=="__main__":
 main()
