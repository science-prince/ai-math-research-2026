from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from random import Random

def edge(a,b): return (a,b) if a<b else (b,a)

def tight(n,d):
 return {edge((i,1,x),((i+1)%n,0,y))
         for i in range(n) for x,y in product(range(d),repeat=2)}

def switched(n,d,pairs):
 H=tight(n,d); G=H.copy(); ids=[0]*n
 for i,j in pairs:
  a,b=ids[i],ids[j]; ids[i]+=1;ids[j]+=1
  p,q=(i,1,a),((i+1)%n,0,a)
  r,s=(j,1,b),((j+1)%n,0,b)
  assert q[0]!=s[0] and a<d and b<d
  G.remove(edge(p,q)); G.remove(edge(r,s))
  G.add(edge(p,r)); G.add(edge(q,s))
 return G

def count(n,d,G):
 adj=[[[0]*n for _ in range(2*d)] for _ in range(n)]
 for (i,a,x),(j,b,y) in G:
  adj[i][a*d+x][j]|=1<<(b*d+y)
  adj[j][b*d+y][i]|=1<<(a*d+x)
 def f(i,left):
  if i==n-1:return left[0].bit_count()
  out=0; avail=left[0]
  while avail:
   e=avail&-avail; avail-=e
   N=adj[i][e.bit_length()-1]
   out+=f(i+1,[q&~N[j] for j,q in enumerate(left[1:],i+1)])
  return out
 return f(0,[(1<<(2*d))-1]*n)

def alternate_six(d,G):
 def good(q):
  return all(edge(u,v) not in G for u,v in combinations(q,2))
 domains=[[(i,t,x) for t in (0,1) for x in range(d)] for i in range(6)]
 a=[q for q in product(*domains[:3]) if good(q)]
 b=[q for q in product(*domains[3:]) if good(q)]
 return sum(all(edge(x,y) not in G for x in p for y in q) for p,q in product(a,b))

def test(n,d,G,expect_q=None):
 H=tight(n,d); D=H-G; F=G-H; R,A=len(D),len(F)
 rem=Counter(v for e in D for v in e); new=Counter(v for e in F for v in e)
 assert all(new[v] <= rem[v] for v in new)
 A0=sum(a[1]==b[1] for a,b in F)
 B=sum(rem[v]*new[v] for v in new)
 lower=2*d**n+((n-1)*R-A0)*d**(n-2)-(n-2)*B*d**(n-3)-(n-3)*(R*A-B)*d**(n-4)
 ans=count(n,d,G); assert ans>=lower
 if expect_q is not None:
  assert alternate_six(d,G)==ans
  degrees=Counter(v for e in G for v in e)
  assert len(degrees)==2*n*d and set(degrees.values())=={d}
  assert len({(a[0],b[0]) for a,b in G})==expect_q
  eps=Fraction(max(new.values(),default=0),d)
  assert 2*(n-2)*eps+(n-3)*Fraction(A,d*d)<n-2
  print(f"n={n} d={d} quotient={expect_q} R={R} A={A} B={B} "+
        f"baseline={2*d**n} certified={lower} actual={ans}")
 return ans

for n in range(4,31):
 m=n-2
 for (i,j),(z,w) in product(combinations(range(m),2),product((False,True),repeat=2)):
  assert sum(((i<s)==z) and ((j<s)==w) for s in range(m+1))<=m-1
 for i,z in product(range(m),(False,True)):
  assert sum(((i<s)==z) for s in range(m+1))<=m
rng=Random(2704)
for n in range(4,8):
 for d in range(1,5):
  pairs=list(combinations(range(n),2))
  assert test(n,d,tight(n,d))==2*d**n
  for _ in range(10):
   rng.shuffle(pairs)
   ids=[0]*n; p=[]
   for i,j in pairs:
    if ids[i]<d and ids[j]<d and rng.randrange(2)==1:
     ids[i]+=1;ids[j]+=1;p.append((i,j))
   test(n,d,switched(n,d,p))
   H=tight(n,d); D=set(rng.sample(sorted(H),min(3,len(H))))
   test(n,d,H-D)
test(6,4,switched(6,4,[(0,3),(1,4),(2,5)]),9)
test(6,5,switched(6,5,[(i,j) for i,j in combinations(range(6),2) if (j-i)%6 not in (1,5)]),15)
print("338 exact graph-count comparisons (336 sampled cases plus 2 saturated witnesses); alternate counts for both witnesses; finite pin checks for n=4..30.")
