from fractions import Fraction as F
from itertools import combinations,product
from random import Random

def key(x,y): return (x,y) if x<y else (y,x)
def wt(g,x,y): return g.get(key(x,y),0)
def vertices(i,d): return range(2*d*i,2*d*(i+1))
def cap(g,parts,d):
 for i in parts:
  for x in vertices(i,d):
   assert sum(wt(g,x,y) for j in parts if j!=i for y in vertices(j,d))<=d

def remove(g,parts,d,p,q,b,L):
 P,Q,B=(list(vertices(i,d)) for i in (p,q,b))
 A=[sum(wt(g,x,w) for w in B)/F(d) for x in P]
 D=[sum(wt(g,y,w) for w in B)/F(d) for y in Q]
 u,v=max(A),max(D)
 assert 1<=L<=2-max(u,v)
 K=[]; h={e:w for e,w in g.items() if not any(z in B for z in e)}
 for x in P:
  K.append([])
  for y in Q:
   C=sum((1-wt(g,x,w))*(1-wt(g,y,w)) for w in B)/F(d)
   k=max(0,1-C/L); f=wt(g,x,y); Fnew=f+(1-f)*k
   assert 0<=Fnew<=1 and (1-f)*C>=L*(1-Fnew)
   K[-1].append(k); h[key(x,y)]=Fnew
 for i,a in enumerate(A):assert sum(K[i])<=d*a
 for j,a in enumerate(D):assert sum(row[j] for row in K)<=d*a
 rest=set(parts)-{b}
 cap(g,parts,d);cap(h,rest,d)
 return h,rest,(u,v,sum(A)/d,sum(D)/d)

def factor(u,v):
 return 2*(2-u-v)/(2-min(u,v))

def count(g,parts,d):
 return sum(prod_weight(g,X) for X in product(*(vertices(i,d) for i in sorted(parts))))/F(d**len(parts))
def prod_weight(g,X):
 w=1
 for x,y in combinations(X,2):
  w*=1-wt(g,x,y)
  if not w: break
 return w

def add(g,x,y,w=1): g[key(x,y)]=w

# The degree-masked gate works despite beta>1 and U=V=1.
g={};d=2;P,Q,B=[list(vertices(i,d)) for i in range(3)]
for j in (0,1):add(g,P[0],B[j])
for i,j in product((0,1),(2,3)):add(g,Q[i],B[j])
for i in (2,3):add(g,Q[i],B[i-2])
h,ps,gate=remove(g,{0,1,2},d,0,1,2,F(1))
assert gate==(1,1,F(1,2),F(3,2))
assert [wt(h,P[0],z) for z in Q]==[1,1,0,0]
assert count(g,{0,1,2},2)>=count(h,ps,2)

# The sup-profile gate works despite alpha>1, with an existing core chord.
def heavy(g,d,p,q,b,dp,dq):
 for x,z in zip(vertices(p,d),vertices(b,d)):
  for j in range(dp): add(g,x,2*d*b+(z-2*d*b+j)%(2*d))
 for y,z in zip(vertices(q,d),vertices(b,d)):
  for j in range(dq): add(g,y,2*d*b+(z-2*d*b+j)%(2*d))

for mode in ((0,1),(0,2),(2,3)):
 d=3;g={};ports=[0]*4
 for i,j in combinations(range(4),2):
  add(g,2*d*i+ports[i],2*d*j+ports[j]);ports[i]+=1;ports[j]+=1
 # Two independent ears: same / incident / disjoint attachment pairs.
 # Use degree 2+1 for a disjoint pair, or 1+1 to fit shared core vertices.
 degree=(2,1) if mode==(2,3) else (1,1)
 heavy(g,d,0,1,4,*degree);heavy(g,d,*mode,5,*degree)
 l=factor(F(degree[0],d),F(degree[1],d))
 h,ps,gate=remove(g,set(range(6)),d,0,1,4,l)
 assert gate==(F(degree[0],d),F(degree[1],d),F(2*degree[0],d),F(2*degree[1],d))
 h,ps,_=remove(h,ps,d,*mode,5,l)
 assert count(g,set(range(6)),d)>=l*l*count(h,ps,d)
 if mode==(2,3):assert l==F(6,5)

# Random rational arms, each capped by 2d/3 at its respective pole.
rng=Random(1221);cases=96
for t in range(cases):
 d=2+t%3;g={};deg=[F(0)]*(6*d);B=list(vertices(2,d))
 for _ in range(80):
  x=rng.randrange(4*d);z=rng.choice(B);e=key(x,z);delta=F(1,4)
  if g.get(e,0)<1 and deg[x]+delta<=F(2*d,3) and deg[z]+delta<=d:
   g[e]=g.get(e,0)+delta;deg[x]+=delta;deg[z]+=delta
 u=max(deg[:2*d])/d;v=max(deg[2*d:4*d])/d
 L=factor(u,v)
 h,ps,_=remove(g,{0,1,2},d,0,1,2,L)
 assert count(g,{0,1,2},d)>=L*count(h,ps,d)
print('96 exact Fraction checks; one overlap-mask graph, three two-ear 4-core direct counts (existing chords).')
