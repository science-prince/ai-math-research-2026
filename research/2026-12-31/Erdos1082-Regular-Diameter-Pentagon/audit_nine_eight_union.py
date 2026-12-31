# Independent Q(phi) verification of the eight-label/two-word linear reduction.
from itertools import combinations
from collections import Counter
from math import gcd
import hashlib, json
class F:
 __slots__=("a","b","d")
 def __init__(self,a=0,b=0,d=1):
  if d<0:a,b,d=-a,-b,-d
  assert d>0
  g=gcd(gcd(a,b),d);self.a,self.b,self.d=a//g,b//g,d//g
 def __bool__(self):return self.a!=0 or self.b!=0
 def __add__(self,y):
  if not isinstance(y,F):y=F(y)
  return F(self.a*y.d+y.a*self.d,self.b*y.d+y.b*self.d,self.d*y.d)
 __radd__=__add__
 def __neg__(self):return F(-self.a,-self.b,self.d)
 def __sub__(self,y):return self+-to(y)
 def __rsub__(self,y):return to(y)+-self
 def __mul__(self,y):
  if not isinstance(y,F):y=F(y)
  a,b,c,d=self.a,self.b,y.a,y.b
  return F(a*c+b*d,a*d+b*c+b*d,self.d*y.d)
 __rmul__=__mul__
 def __truediv__(self,y):
  y=to(y);a,b=y.a,y.b
  return self*F((a+b)*y.d,-b*y.d,a*a+a*b-b*b)
 def sign(self):
  x,y=2*self.a+self.b,self.b
  sx=(x>0)-(x<0);sy=(y>0)-(y<0)
  if not sx or not sy or sx==sy:return sx or sy
  t=x*x-5*y*y
  return sx*((t>0)-(t<0))
 def __repr__(self):return f"({self.a},{self.b},{self.d})"
def to(x):return x if isinstance(x,F) else F(x)
Z,F1,P=F(),F(1),F(0,1)
S,L=3-P,2+P
p=109
ph=next(x for x in range(p) if (x*x-x-1)%p==0)
iv=[0]+[pow(x,-1,p) for x in range(1,p)]
def fmod(x):return ((x.a+ph*x.b)*iv[x.d%p])%p
def rref(A,n,mod=False):
 A=[r[:] for r in A];piv=[]
 for j in range(n):
  k=next((k for k in range(len(piv),len(A)) if A[k][j]),None)
  if k is None:continue
  r=len(piv);A[r],A[k]=A[k],A[r];c=A[r][j]
  A[r]=[(x*iv[c])%p for x in A[r]] if mod else [x/c for x in A[r]]
  for k in range(len(A)):
   if k==r or not A[k][j]:continue
   c=A[k][j]
   A[k]=[(u-c*v)%p for u,v in zip(A[k],A[r])] if mod else [u-c*v for u,v in zip(A[k],A[r])]
  piv.append(j)
 return A,piv
def ker(A,n,mod=False):
 E,I=rref(A,n,mod)
 B=[]
 for j in range(n):
  if j in I:continue
  v=[0]*n if mod else [Z]*n;v[j]=1 if mod else F1
  for i,k in enumerate(I):v[k]=-E[i][j]%p if mod else -E[i][j]
  B.append(v)
 return B
def mean_vec(o):
 return [sum(V[j][i] for j in range(8) if j not in o)/5 for i in range(7)]
def rows(omit):
 W=[i for i in range(8) if i not in omit]
 g=[[int(W[k]<=j<W[k+1]) for j in range(7)] for k in range(4)]
 return [[g[2][j]-P*g[0][j] for j in range(7)],
         [P*g[3][j]-g[1][j] for j in range(7)]]
def vv(A,B):return [a+b for a,b in zip(A,B)]
def vs(A,B):return [a-b for a,b in zip(A,B)]
def vm(A,c):return [a*c for a in A]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def det(A,B,C):
 a,b,c=A;d,e,f=B;g,h,i=C
 return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def cross(a,b):
 return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def k3(A):
 t=next((u for u in A if any(u)),None)
 if t is None:return [[F1,Z,Z],[Z,F1,Z],[Z,Z,F1]]
 for u in A:
  w=cross(t,u)
  if any(w):
   return [] if any(dot(w,v) for v in A) else [w]
 return ker([t],3)
def recum(v):
 W=[Z]
 for t in v:W.append(W[-1]+t)
 return W
def expand(Basis,H):return [[sum(v[i]*a for v,a in zip(Basis,t)) for i in range(7)] for t in H]
def means(W,O):
 z=[w for i,w in enumerate(W) if i not in O]
 m=sum(z)/5
 r=sum((x-m)*(x-m) for x in z)/10
 return m,r
def evalShape(A,H,C):
 z=[b+a*H for a,b in zip(*A)]
 W=recum(z);b0=dot(C,z)
 return W,b0
def trigPoly(AF,O,i,j,ell,off):
 # Interpolate the two quadratic constraints from t=0,1,-1 in K.
 def vals(t):
  W,b=evalShape(AF,t,off)
  _,r=means(W,O)
  return S*S*r-(b+W[ell])*(b+W[i])
 a=vals(0);u=vals(1);v=vals(-1)
 return trim([a,(u-v)/2,(u+v)/2-a])
def trim(a):
 while a and not a[-1]:a=a[:-1]
 return a
def rem(a,b):
 a=a[:]
 while len(a)>=len(b):
  c=a[-1]/b[-1];j=len(a)-len(b);a=trim(a[:j]+[x-c*y for x,y in zip(a[j:],b)])
 return a
def GCD(a,b):
 while b:a,b=b,rem(a,b)
 return a
def interval(A):
 lo=Z;hi=None
 for a,b in zip(*A):
  if not a:
   if b.sign()<=0:return
  else:
   c=-b/a
   if a.sign()>0:
    if (c-lo).sign()>0:lo=c
   elif hi is None or (hi-c).sign()>0:hi=c
 if hi is None or (hi-lo).sign()>0:return (lo,hi)
V=[[F(int(i<j)) for i in range(7)] for j in range(8)]
O=list(combinations(range(8),3)); OS=list(map(set,O))
D=list(combinations(range(8),2))
R=[vm(vs(V[b],vm(V[a],1+P)),F1/P) for a,b in D]
A=[(i,j,h) for i,(a,b) in enumerate(D) for j,(c,d) in enumerate(D)
   if a==c and b==d or (a-c)*(b-d)>0
   for h in range(max(a,c)+1,8)]
C=Counter(); marking=hashlib.sha256(); details=[]
def mark(x):marking.update(x.encode('ascii'))
for oi,oj in combinations(range(len(O)),2):
 if OS[oi]&OS[oj]:continue
 U,T=O[oi],O[oj]; M=rows(U)+rows(T)
 B=ker(M,7);assert len(B)==3;C["wordpairs"]+=1
 V1=[[dot(v,r) for v in B] for r in V]
 I1=[[dot(v,r) for v in B] for r in R]
 m=[sum(V1[i][j] for i in range(8) if i not in U)/5 for j in range(3)]
 n=[sum(V1[i][j] for i in range(8) if i not in T)/5 for j in range(3)]
 delta=vm(vs(m,n),S); day=vm(m,S)
 Wm=[[fmod(x) for x in r] for r in V1];Rm=[[fmod(x) for x in r] for r in I1]
 deltam=list(map(fmod,delta));daym=list(map(fmod,day));s0=fmod(S-2)
 for i,j,h in A:
  C["cases"]+=1
  a,b=D[i];c,d=D[j]
  a1,b1,c1=Rm[i],Rm[j],Wm[h]
  if det(vs(a1,b1),vs(deltam,vs(Wm[a],Wm[c])),vs(vv(vm(a1,s0),daym),vv(Wm[a],c1)))%p:
   C["modular rank7"]+=1;mark("F");continue
  X=k3([vs(I1[i],I1[j]),vs(delta,vs(V1[a],V1[c])),
     vs(vv(vm(I1[i],S-2),day),vv(V1[a],V1[h]))])
  if not X:C["extra exact rank7"]+=1;mark("F");continue
  X=expand(B,X)
  if any(not any(v[k] for v in X) for k in range(7)):C["zero gap"]+=1;mark("Z");continue
  Bvec=R[i]
  if len(X)==1:
   x=X[0];signs=[v.sign() for v in x]
   if all(s<0 for s in signs):x=vm(x,-1)
   elif not all(s>0 for s in signs):C["not one positive"]+=1;mark("X");continue
   W=recum(x);b0=dot(Bvec,x)
   if b0.sign()<=0:C["not b"]+=1;mark("B");continue
   C["positive line"]+=1;mark("A")
   m1,r1=means(W,U);m2,r2=means(W,T)
   assert S*S*r1-(b0+W[h])*(b0+W[a]) or S*S*r2-(b0+W[h])*(b0+W[c])
  else:
   assert len(X)==2
   i0,j0=next((a,b) for a,b in combinations(range(7),2)
       if X[0][a]*X[1][b]-X[1][a]*X[0][b])
   aa,ab=X[0][i0],X[1][i0];ba,bb=X[0][j0],X[1][j0]
   det0=aa*bb-ab*ba
   Y=[vm(vs(vm(X[0],bb),vm(X[1],ba)),F1/det0),vm(vs(vm(X[1],aa),vm(X[0],ab)),F1/det0)]
   I=interval([v+[dot(Bvec,v)] for v in Y])
   if I is None:C["not two positive"]+=1;mark("P");continue
   C["positive plane"]+=1;mark("C")
   G=GCD(trigPoly(Y,U,a,b,h,Bvec),trigPoly(Y,T,c,d,h,Bvec))
   assert len(G) in [1,2],G
   C["degree"+str(len(G)-1)]+=1
   id="/".join(",".join(map(str,X)) for X in (U,T,D[i],D[j])) + "/" + str(h)
   if len(G)==1:details.append([id,0,False])
   if len(G)==2:
    u=-G[0]/G[1]
    # The other implementation normalizes this exact RREF's last free gap.
    rr=M+[vs(R[i],R[j]),vs(vm(vs(mean_vec(U),mean_vec(T)),S),vs(V[a],V[c])),
       vs(vv(vm(R[i],S-2),vm(mean_vec(U),S)),vv(V[h],V[a]))]
    _,I0=rref(rr,7)
    free=[g for g in range(7) if g not in I0];assert len(free)==2
    primaryInfinity=not (Y[0][free[-1]]*u+Y[1][free[-1]])
    details.append([id,1,primaryInfinity])
    if (u-I[0]).sign()<=0 or I[1] is not None and (u-I[1]).sign()>=0:continue
    W,b0=evalShape(Y,u,Bvec)
    assert (L*(b0+W[h])-S*(b0+W[-1])).sign()<=0
assert C["wordpairs"]==280 and C["cases"]==423360
assert C["positive line"]==57 and C["positive plane"]==13
assert C["degree0"]==7 and C["degree1"]==6
assert sum(d[2] for d in details)==2
print(json.dumps({"p":p,"phi":ph,"patternCount":len(A),"counts":dict(C),"digest":marking.hexdigest(),"linears":details}),flush=True)
