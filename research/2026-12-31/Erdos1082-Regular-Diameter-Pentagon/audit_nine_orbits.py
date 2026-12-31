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

P=(K(3,-1), K(2,1))
S,L=P
def just_positive(B):
 if not B or any(all(not v[i] for v in B) for i in range(len(B[0]))):return
 if len(B)==1:
  w=B[0];sg=[x.sign() for x in w]
  if all(x<0 for x in sg):w=[-x for x in w]
  elif not all(x>0 for x in sg):return
  return [[x] for x in w],None
 assert len(B)==2
 I=interval(B)
 if I is not None:return [[b,a] for a,b in zip(*B)],I
def pool(B):
 W=[[]]
 for h in B:W.append(add(W[-1],h))
 return W
def dotshape(F,t):
 return val(F,t)
def posrange(t,I):
 return (t-I[0]).sign()>0 and (I[1] is None or (I[1]-t).sign()>0)
def limit_at(W,m,r,N,Q,t):
 # A nonzero scale and strict positive, finite labels are necessary.
 n,q=val(N,t),val(Q,t)
 if not q or (n/q).sign()<=0:return False
 l=n/q; x=1+l*l*val(r,t)-l*val(m,t)
 return x.sign()>0 and (L-x-l*val(W[-1],t)).sign()>0
C=Counter();O=list(combinations(range(8),3));D=list(map(set,O))
def run3():
 for i,j,k in combinations(range(len(O)),3):
  if len(D[i]&D[j])>1 or len(D[i]&D[k])>1 or len(D[j]&D[k])>1:continue
  C["triples"]+=1
  B=just_positive(gd(8,[O[i],O[j],O[k]]))
  if B is None:continue
  W,I=pool(B[0]),B[1]
  C[1 if I is None else 2]+=1
  m,r,*_=Mo(W,O[i]); a,b,*_=Mo(W,O[j]); c,d,*_=Mo(W,O[k])
  NP=[sub(m,a),sub(m,c)];QP=[sub(r,b),sub(r,d)]
  t=next(J for J in range(2) if NP[J] and QP[J])
  N,Q,M,R=NP[t],QP[t],NP[1-t],QP[1-t]
  h=sub(mul(N,R),mul(M,Q))
  if I is None:
   # With constant nonzero N,Q the cross equation must vanish identically.
   assert h
   continue
  J=gcd(N,Q)
  if len(J)>1:
   assert len(J)==2
   assert not posrange(-J[0]/J[1],I)
  G=rm(h,mul(N,Q))
  assert G
  C[("degree",len(G)-1)]+=1
  if len(G)==2:
   t=-G[0]/G[1]
   assert not posrange(t,I) or not limit_at(W,m,r,N,Q,t)
  if len(G)>2:
   NN,NQ,QQ=sq(N),mul(N,Q),sq(Q)
   Z=add(scale(QQ,1-S),mul(NN,r))
   assert all(len(gcd(G,add(Z,mul(NQ,sub(w,m)))))<=1 for w in W)
 assert C=={"triples":10080,1:336,2:36,("degree",0):2,("degree",1):16,("degree",2):18},C
 print("3-orbit exact audit:",dict(C),flush=True)
def one_orbit():
 a,b=[K(1)],[K(0),K(1)]
 f0=[[K(0)],[K(1)],[K(1),K(1)],[p*p,K(1)],[p*p,p]]
 m=scale(sum_poly(f0),K(F(1,5))); f=[sub(c,m) for c in f0]
 r=scale(sum_poly(sq(z) for z in f),K(F(1,10)))
 X=scale(add(a,scale(b,K(F(1,2)))),K(1)/S);Y=scale(b,K(F(1,4)))
 c=[K(1),(p-1)/2,-p/2,-p/2,(p-1)/2]
 z=[K(0),K(1),p-1,1-p,K(-1)]
 cross=[]
 for l in range(5):
  xx=add(scale(X,c[l]),scale(Y,z[l]))
  yy=sub(scale(X,L*z[l]/4),scale(Y,c[l]))
  cross.append(add(sq(sub(X,xx)),scale(sq(sub(Y,yy)),K(4)/L)))
 W=[scale(r,S),scale(r,L)]+cross
 assert W
 from itertools import permutations
 count=Counter()
 for I in permutations(range(7),4):
  N=sub(f[1],f[0]);assert N==[K(1)]
  Q=sub(W[I[1]],W[I[0]]);assert Q
  G=gcd(*(sub(sub(W[I[a]],W[I[0]]),mul(Q,sub(f[a],f[0]))) for a in [2,3]))
  H=rm(gcd(G,sum_poly([sq(Q),mul(Q,f[0]),sub(r,W[I[0]])])),Q)
  assert H
  count[len(H)-1]+=1
  if len(H)==2: 
   t=-H[0]/H[1];assert t.sign()<=0 or val(Q,t).sign()<=0
  if len(H)<=2:continue
  if all(x.sign()>=0 for x in H):continue
  if all(x.sign()<=0 for x in Q):continue
  assert I==(3,2,4,6) and len(H)==4
  G,rem=quo_rem(H,[K(1),K(1)]);assert not rem and len(G)==3
  num=sum_poly([scale(sq(Q),1-L),mul(Q,f[4]),r])
  assert quo_rem(num,G)[1]==[K(0),K(F(-1,5),F(2,5))]
 assert count=={0:767,1:68,2:1,3:4},count
 print("one-orbit exact audit:",dict(count),flush=True)
run3()
one_orbit()
