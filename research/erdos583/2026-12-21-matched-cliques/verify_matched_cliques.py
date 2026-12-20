from collections import Counter
from itertools import combinations,pairwise
from random import Random

def zig(a,i):
 return [(i+(j//2 if not j%2 else -(j+1)//2))%(2*a) for j in range(2*a)]
def color(a,x,y):
 return (((x+y)%(2*a)+1)//2)%a
def opair(a,i):
 x=(i-(a+1)//2)%a
 return x,x+a
def cut(a,i,x,y):
 C=zig(a,i)+[2*a]
 k=C.index(x); N=len(C)
 direction=-1 if C[(k+1)%N]==y else 1
 P=[C[(k+j*direction)%N] for j in range(N)]
 assert P[-1]==y
 return P
def special(a,t):
 # List paired bridge endpoints of left/right in the same canonical order.
 s=t//2
 if t%2:
  switched=list(range(s))
  spill=[2*a]+list(range(s,a))
  extra=None
 elif t==2:
  switched=[]
  spill=[2*a]+list(range(a))
  extra=0
 else:
  r=a-s+1
  assert 1<=r<a
  switched=list(range(r,a))
  x=a//2
  spill=[(x+2*(j//2)+a*(j%2))%(2*a) for j in range(r+1)]
  assert [color(a,x,y) for x,y in pairwise(spill)]==list(range(r))
  extra=spill[1]
 pairs=[opair(a,i) for i in switched]
 assert all(color(a,x,y)==i for i,(x,y) in zip(switched,pairs))
 assert len(set(spill))==len(spill)
 used=[v for P in pairs for v in P]+[spill[0]]+([] if extra is None else [extra])
 assert len(set(used))==len(used)==t
 return switched,pairs,spill,extra,used

def two_cliques(L,R,t):
 if not L%2 or not R%2:
  # On an even side each vertex is one standard path endpoint.
  assert not L%2
  F=[zig(L//2,j) for j in range(L//2)]
  if not R%2: G=[zig(R//2,j) for j in range(R//2)]
  else:
   b=R//2; spill=[2*b]+list(range(b))
   G=[cut(b,i,x,y) for i,(x,y) in enumerate(pairwise(spill))]
   if b: G.append(spill)
  E=[(i,i+L) for i in range(t)]
  P=[([v[0]+L] if v[0]<t else [])+v+([v[-1]+L] if v[-1]<t else []) for v in F]
  return E,P+[[u+L for u in q] for q in G]
 a,b=L//2,R//2
 SI,A,U,Ax,AV=special(a,t)
 SJ,B,V,Bx,BV=special(b,t)
 def right(Q): return [v+L for v in Q]
 out=[]
 for i,j,(x,y),(z,w) in zip(SI,SJ,A,B):
  out += [cut(a,i,x,y)+right(cut(b,j,w,z)),[y,x,z+L,w+L]]
 for x,y in pairwise(U):
  i=x if x!=2*a else y
  if x!=2*a: i=color(a,x,y)
  p=cut(a,i,x,y)
  if Ax is not None and Ax in (x,y):
   # attach extra bridge at just the first spill edge, not every occurrence
   if x==U[0]:
    if p[-1]!=Ax:p=p[::-1]
    p.append(Bx+L)
  out.append(p)
 for x,y in pairwise(V):
  j=y if x==2*b else color(b,x,y)
  out.append(right(cut(b,j,x,y)))
 out.append(U[::-1]+right(V))
 return list(zip(AV,right(BV))),out

def cover(L,R,t,rng):
 if L%2 and not R%2: L,R=R,L
 E,P=two_cliques(L,R,t)
 perm=list(range(L+R))
 rng.shuffle(perm)
 K=set(combinations(sorted(perm[:L]),2))|set(combinations(sorted(perm[L:]),2))
 ed=lambda x,y:tuple(sorted((perm[x],perm[y])))
 K|={ed(*e) for e in E}
 seen=Counter(ed(x,y) for Q in P for x,y in pairwise(Q))
 assert set(seen)==K and set(seen.values())=={1},(L,R,t,P,seen.keys()-K,K-seen.keys())
 assert all(len(Q)==len(set(Q))>=2 for Q in P)
 if (L%2 and R%2 and t==1) or (L==R==t and L%2): assert len(P)==(L+R)//2
 assert len(P)<=(L+R+1)//2,(L,R,t,len(P))
 return len(K)

rng=Random(583); cases=edges=0
for L in range(1,24):
 for R in range(1,24):
  for t in range(1,min(L,R)+1): cases+=1; edges+=cover(L,R,t,rng)
for _ in range(120):
 L,R=rng.randrange(1,100),rng.randrange(1,100)
 cases+=1; edges+=cover(L,R,rng.randint(1,min(L,R)),rng)
print(cases,edges)
