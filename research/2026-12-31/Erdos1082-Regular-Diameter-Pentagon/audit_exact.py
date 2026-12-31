# Reproduce all finite paper lemmas using exact Q(phi) arithmetic.
# Python 3, standard library only; no numeric root or feasibility heuristics.
from fractions import Fraction as F
from itertools import combinations
class K:
 def __init__(self,a=0,b=0): self.a,self.b= F(a),F(b)
 def __add__(self,o):
  o=conv(o);return K(self.a+o.a,self.b+o.b)
 __radd__=__add__
 def __neg__(self):return K(-self.a,-self.b)
 def __sub__(self,o):return self+-conv(o)
 def __rsub__(self,o):return conv(o)+-self
 def __mul__(self,o):
  o=conv(o);a,b,c,d=self.a,self.b,o.a,o.b
  return K(a*c+b*d,a*d+b*c+b*d)
 __rmul__=__mul__
 def __truediv__(self,o):
  o=conv(o);a,b=o.a,o.b;return self*K(a+b,-b)*K(1/(a*a+a*b-b*b))
 def __bool__(self): return bool(self.a or self.b)
 def __eq__(self,o): return not bool(self-conv(o))
 def sign(self):
  x,y=2*self.a+self.b,self.b
  sx=(x>0)-(x<0);sy=(y>0)-(y<0)
  if sx==0 or sy==0 or sx==sy:return sx or sy
  return sx*((x*x>5*y*y)-(x*x<5*y*y))
 def __repr__(self):return f"{self.a}+{self.b}φ"
def conv(o):return o if isinstance(o,K) else K(o)
p=K(0,1)
def pats(n,O):
 IX=sorted(set(range(n))-set(O))
 t=[[int(IX[j]<=i<IX[j+1]) for i in range(n-1)] for j in range(4)]
 return [[t[2][i]-p*t[0][i] for i in range(n-1)],[p*t[3][i]-t[1][i] for i in range(n-1)]]
def kern(M,n):
 M=[list(map(conv,row)) for row in M];pivot=[]
 for j in range(n):
  i=next((r for r in range(len(pivot),len(M)) if M[r][j]),None)
  if i is None:continue
  t=len(pivot);M[t],M[i]=M[i],M[t];f=M[t][j];M[t]=[x/f for x in M[t]]
  for i in range(len(M)):
   if i==t or not M[i][j]:continue
   f=M[i][j];M[i]=[u-f*v for u,v in zip(M[i],M[t])]
  pivot.append(j)
 basis=[]
 for f in sorted(set(range(n))-set(pivot)):
  v=[K(int(i==f)) for i in range(n)]
  for i,j in enumerate(pivot):v[j]=-M[i][f]
  basis.append(v)
 return basis
def gd(n,O):
 m=[]
 for o in O:m+=pats(n,o)
 return kern(m,n-1)
def mfs(T):
 if not T:yield [];return
 x=T[0]
 for y in T[1:]:
  for z in mfs([t for t in T if t not in [x,y]]):yield[(x,y)]+z
def interval(B):
 if len(B)!=2:return
 lo=K(0);hi=None
 for a,b in zip(*B):
  if a.sign()>0:
   x=-b/a
   if (x-lo).sign()>0:lo=x
  elif a.sign()<0:
   x=-b/a
   if hi is None or (x-hi).sign()<0:hi=x
  elif b.sign()<=0:return
 return (lo,hi) if hi is None or (hi-lo).sign()>0 else None
def polytrim(x):
 n=len(x)
 while n and not x[n-1]:n-=1
 return x[:n]
def add(x,y):
 return polytrim([ (x[i] if i<len(x) else K(0))+(y[i] if i<len(y) else K(0)) for i in range(max(len(x),len(y)))])
def neg(x):return [-v for v in x]
def sub(x,y):return add(x,neg(y))
def scale(x,a):return polytrim([a*v for v in x])
def mul(x,y):
 if not x or not y:return []
 a=[K(0) for _ in range(len(x)+len(y)-1)]
 for i,u in enumerate(x):
  for j,v in enumerate(y):a[i+j]+=u*v
 return polytrim(a)
def quo_rem(P,Q):
 P=P[:];A=[K(0)]*max(0,len(P)-len(Q)+1)
 while len(P)>=len(Q):
  i=len(P)-len(Q);c=P[-1]/Q[-1];A[i]=c
  P=sub(P,[K(0)]*i+scale(Q,c))
 return polytrim(A),P
def gcd(x,y):
 while y:x,y=y,quo_rem(x,y)[1]
 return scale(x,K(1)/x[-1]) if x else []
def val(P,t):
 x=K(0)
 for c in P[::-1]:x=x*t+c
 return x
def sq(P):return mul(P,P)
def rm(A,B):
 while A:
  G=gcd(A,B)
  if len(G)<2:break
  A=quo_rem(A,G)[0]
 return A
def vals(B):
 W=[[]]
 for a,b in zip(*B): W.append(add(W[-1],[b,a]))
 return W
def Mo(W,o):
 V=[w for i,w in enumerate(W) if i not in o]
 M=scale(sum_poly(V),K(F(1,5)))
 R=scale(sum_poly(sq(sub(x,M)) for x in V),K(F(1,10)))
 return M,R,sub(V[1],V[0]),sub(V[2],V[1])
def sum_poly(xs):
 R=[]
 for x in xs:R=add(R,x)
 return R
from collections import Counter
def preprocess():
 outs=list(combinations(range(7),2))
 cnt=Counter()
 for o,q in combinations(outs,2):
  if set(o)&set(q):continue
  B=gd(7,[o,q]);assert len(B)==2
  I=interval(B)
  if I is None:continue
  cnt["pos"]+=1; W=vals(B)
  m,r,a,b=Mo(W,o);n,s,c,d=Mo(W,q)
  N,Q=sub(m,n),sub(r,s); G=gcd(N,Q)
  if not N or not Q:print("zero",o,q,N,Q)
  if len(G)>1:
   assert len(G)==2
   t=-G[0]/G[1]
   if (t-I[0]).sign()>0 and (I[1] is None or (I[1]-t).sign()>0):print("exception",o,q,G,B)
   else:cnt["excluded exception root"]+=1
  yield o,q,W,I,m,r,a,b,n,s,c,d,N,Q
 print("counts",cnt)
S,L=K(3,-1),K(2,1)
c=[K(1),(p-1)/2,-p/2,-p/2,(p-1)/2]
z=[K(0),K(1),p-1,1-p,K(-1)]
def orbit(A,B):
 X=scale(add(A,scale(B,K(F(1,2)))),K(1)/S)
 Y=scale(B,K(F(1,4)))
 pts=[]
 for e in (1,-1):
  for k in range(5):
   pts.append((sub(scale(X,c[k]),scale(Y,e*z[k])),add(scale(X,L*z[k]/4),scale(Y,e*c[k]))))
 return pts
def dist(a,b):return add(sq(sub(a[0],b[0])),scale(sq(sub(a[1],b[1])),K(4)/L))
def clique(g):
 m=0;L=len(g); path=[]
 def rec(bits,dep,W):
  nonlocal m,path
  if dep>m:m,path=dep,W
  while bits and dep+bits.bit_count()>m:
   h=bits&-bits;i=h.bit_length()-1;bits-=h
   rec(bits&g[i],dep+1,W+[i])
 rec((1<<L)-1,0,[])
 return m,path
def orbitmask(i,j):
 out=[]
 for k in range(5):
  for rev in (False, True):
   def ix(i):
    u=i//10;s,j=divmod(i%10,5)
    return 10*u+5*(s^rev)+(k+(-j if rev else j))%5
   a,b=ix(i),ix(j)
   out.append((min(a,b),max(a,b)))
 return sorted(set(out))

# Six labels: all incompatible systems certify a forced zero or a mixed-sign
# rank-one kernel. Compute the two remaining physical scale constraints.
def sum_at(H, omit):
 W=[K(0)]
 for h in H: W.append(W[-1]+h)
 V=[x for j,x in enumerate(W) if j!=omit]
 m=sum(V)/5; r=sum((x-m)*(x-m) for x in V)/10
 return W,m,r
pospairs=[]
for i,j in combinations(range(6),2):
 B=gd(6,[(i,),(j,)])
 if any(all(not row[h] for row in B) for h in range(5)):
  continue
 assert len(B)==1
 signs=[z.sign() for z in B[0]]
 if all(s>0 for s in signs) or all(s<0 for s in signs):pospairs.append((i,j))
assert pospairs==[(0,3),(2,5)]
for order,h in [(pospairs[0],[p*p,p,p,p*p,K(1)]),
                (pospairs[1],[2-p,K(1),p-1,p-1,K(1)])]:
 i,j=order
 assert all(x.sign()>0 for x in h)
 for om in (i,j):
  for row in pats(6,[om]):
   assert not sum(x*y for x,y in zip(h,row))
 _,m,r=sum_at(h,i);V,n,s=sum_at(h,j)
 lam=(m-n)/(r-s);d0=1+lam*lam*r-lam*m
 if i==0:assert lam==p-2 and lam.sign()<0
 else:assert lam==1 and d0+lam*V[-1]==L+K(F(1,5))

# Seven labels: the complements of three words would be three disjoint pairs.
rank=Counter()
for f in range(7):
 for omissions in mfs([i for i in range(7) if i!=f]):
  B=gd(7,omissions);rank[6-len(B)]+=1
  if B:
   assert len(B)==1
   signs=[z.sign() for z in B[0]]
   assert not all(z>0 for z in signs) and not all(z<0 for z in signs)
assert rank=={5:38,6:67}
# The middle of the fundamental wedge gives 100 finite modular obstructions.
c0=[K(-1),1-p,K(0),p-1,K(1)]; h0=[2-p,S,1+p,L,K(4)]
middle=0
for i,j in combinations(range(5),2):
 for a,b in combinations(range(5),2):
  v=c0[j]-c0[i];w=h0[b]-h0[a]
  C=w*w+L*v*c0[i]*w+L*v*v*(1-h0[a])
  assert C.a%5 or C.b%5
  middle+=1
assert middle==100
print("two-word spacing shapes:",pospairs,"triple ranks:",dict(sorted(rank.items())),
 "middle-angle nonzero mod 5:",middle,flush=True)

E=sorted(combinations(range(20),2)); D={tuple(orbitmask(i,j)) for i,j in E}
D=sorted(D); assert len(D)==24 and sum(map(len,D))==190
stats=Counter(); best=[]
for o,q,W,(lo,hi),m,r,a,b,n,s,e,f,N,Q in preprocess():
 Q2,NN,NQ=sq(Q),sq(N),mul(N,Q); den=mul(N,Q)
 Z=add(Q2,mul(NN,r)); Dlabel=[add(Z,mul(NQ,sub(w,m))) for w in W]
 P=[rm(sub(v,scale(Q2,S)),den) for v in Dlabel]
 # If possible constants survived, a candidate root imposes S at one index.
 assert all(x for x in P), (o,q,"side polynomial identically zero")
 U=orbit(a,b)+orbit(e,f);Echeck=[]
 for mask in D:
  i,j=mask[0]; w=dist(U[i],U[j]); assert all(dist(U[k],U[l])==w for k,l in mask)
  v=mul(NN,w)
  Echeck.append([sub(w,v) for w in Dlabel])
 for j,A in enumerate(P):
  stats["polys"]+=1
  stats[("degree",len(A)-1)]+=1
  if len(A)<=1:continue
  g=[0]*20
  for mask,C in zip(D,Echeck):
   if any(len(gcd(A,B))>=2 for B in C):
    for u,v in mask:g[u]|=1<<v;g[v]|=1<<u
  k,path=clique(g); stats[("clique",k)]+=1
  if k>=7:
   print("LARGE",o,q,j,k,path,flush=True);best.append((o,q,j,k,path))
assert stats["polys"]==287 and [stats[("degree",i)] for i in range(5)]==[14,28,182,0,63]
assert [stats[("clique",i)] for i in range(1,6)]==[126,133,0,0,14]
print("RESULT",sorted(stats.items(),key=str),best,flush=True)
