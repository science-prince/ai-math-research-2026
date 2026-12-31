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
 for f in set(range(n))-set(pivot):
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
 return (lo,hi) if hi is None or hi!=lo and (hi-lo).sign()>0 else None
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
E=sorted(combinations(range(20),2)); D={tuple(orbitmask(i,j)) for i,j in E}
D=sorted(D); assert len(D)==24 and sum(map(len,D))==190

# Independent mandatory chord filter before any clique search.
from itertools import product
T=Counter()
sub5=[tuple(q) for q in combinations(range(10),5)]
def lcm(x,y):
 return quo_rem(mul(x,y),gcd(x,y))[0]
def roots_with(P,target,labels):
 Q=[K(1)]
 for w in labels:
  Q=lcm(Q,gcd(P,sub(target,w)))
 return gcd(P,Q)
def ands(P,pool):
 for g in pool:
  P=gcd(P,g)
  if len(P)<=1:return P
 return P
def pos5both(mask):
 G=[set() for _ in range(20)]
 for good,E in zip(mask,D):
  if good:
   for a,b in E:G[a].add(b);G[b].add(a)
 def cliques(o):
  return [tuple(i+o for i in C) for C in sub5
   if all(j+o in G[i+o] for i,j in combinations(C,2))]
 X,Y=cliques(0),cliques(10)
 return any(all(j in G[i] for i,j in product(A,B)) for A,B in product(X,Y))
def graph(A,labels,C):
 return [any(len(gcd(A,sub(u,v)))>1 for u in labels) for v in C]
for o,q,W,I,m,r,a,b,n,s,e,f,N,Q in preprocess():
 NN,QQ,NQ=sq(N),sq(Q),mul(N,Q)
 num=[sum_poly([QQ,mul(NN,r),mul(NQ,sub(w,m))]) for w in W]
 Z=scale(QQ,S)
 smallA,largeA,smallB,largeB=[mul(NN,scale(x,k)) for x,k in [(r,S),(r,L),(s,S),(s,L)]]
 hard=[smallA,largeA,smallB,largeB]
 U=orbit(a,b)+orbit(e,f)
 C=[mul(NN,dist(U[mask[0][0]],U[mask[0][1]])) for mask in D]
 for A in [rm(sub(x,Z),NQ) for x in num]:
  assert A
  if len(A)<2:continue
  T["S in union"]+=1
  known=[roots_with(A,x,num) for x in hard]
  # If all four compulsory lengths already are pool labels, the extra
  # (if needed) can be anchored to any actual off-axis edge type.
  K0=ands(A,known)
  if len(K0)>1:
   T["all four in"]+=1
   for extra in C:
    assert not pos5both(graph(K0,num+[extra],C))
    T["all four in graphs"]+=1
  # Otherwise the extra must be one of the four compulsory lengths.
  for extra in hard:
   G=ands(A,[lcm(k,gcd(A,sub(v,extra))) for k,v in zip(known,hard)])
   if len(G)>1:
    T["compulsory extra graphs"]+=1
    assert not pos5both(graph(G,num+[extra],C))
 # If S itself is outside, label sets are now fixed. Instead of enumerating
 # the small-pair seeds as in JS, first form their common root factors.
 for u,v in product(num,repeat=2):
  A=rm(gcd(sub(u,smallA),sub(v,smallB)),NQ)
  assert A
  if len(A)<2:continue
  T["S outside union"]+=1
  G=ands(A,[roots_with(A,x,num+[Z]) for x in (largeA,largeB)])
  if len(G)>1:
   T["outside large match"]+=1
   assert not pos5both(graph(G,num+[Z],C))
assert T["S in union"]==273 and T["S outside union"]==46
assert not any(T[k] for k in ["all four in","compulsory extra graphs","outside large match"])
print("independent seven-union two-orbit audit:",dict(T),flush=True)
