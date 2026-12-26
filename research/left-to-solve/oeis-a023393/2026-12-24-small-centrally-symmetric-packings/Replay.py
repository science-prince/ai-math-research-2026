
import json,math,itertools,decimal
from functools import lru_cache
P=3141592654;S=10**15;C=10**6
@lru_cache(None)
def tick(a,b):
 a,b=sorted([a,b])
 if b-a>=2000:return 0
 def ok(k):
  z=(P*k)**2
  return (360*S**4*z-30*S**2*z*z+z**3)*a*b <=360*S**6*(4000000-(b-a)**2)
 lo,hi=0,999999
 while hi-lo>1:
  t=(lo+hi)//2
  if ok(t):lo=t
  else:hi=t
 assert 0 < lo < C and ok(lo)
 return lo
def push(v):
 j=(v*v-4000000+v-1)//v
 assert j*v>=v*v-4000000>(j-1)*v
 return j
v=2586;J=push(v);d=tick(v,v);a=min(tick(1000,v),tick(J,v))
anti8=dict(v=v,J=J,d=d,w=a,outer=4*d,inner_quadr=2*J*J,one=2*d+max(d,2*a))
assert anti8['outer']>C and anti8['inner_quadr']<4000000 and anti8['one']>C
v=2828;J=push(v);d=tick(v,v);a=min(tick(1000,v),tick(J,v))
anti10=dict(v=v,J=J,d=d,w=a,outer=5*d,inner_quadr=2*J*J,one=3*d+max(d,2*a))
assert anti10['outer']>C and anti10['inner_quadr']<4000000 and anti10['one']>C
v=3113;J=push(v);d=tick(v,v);e=min(tick(1000,J),tick(J,J))
jv=tick(J,v)
cases=[]
for a in range(max(1000,math.isqrt(max(0,4000000-J*J))),J+1):
 H=min(a+1,J); b=max(a,math.isqrt(max(0,4000000-H*H)))
 u=min(tick(a,v),jv);w=min(tick(b,v),jv)
 s=2*d+max(d,2*u)+max(d,2*w)
 t=3*d+e+u+w
 cases.append([s,t,a,b,u,w])
s=min(cases);t=min(cases,key=lambda x:x[1])
assert 5*d>C and 3*e>C and s[0]>C and t[1]>C
anti12=dict(v=v,J=J,Jv=jv,d=d,e=e,boxes=len(cases),distinct=s,same=t,corners=tick.cache_info().currsize)
v=3120;J=push(v);d=tick(v,v);e=min(tick(1000,J),tick(J,J));w=min(tick(1414,v),tick(J,v))
assert 5*d>C and 3*e>C and 3*d+e+w>C

from fractions import Fraction as F
for k,n in [('lo',F(5105,1000)),('hi',F(511,100))]:
 g=n**3-3*n*n-9*n-9
 assert (g<0 if k=='lo' else g>0)
 assert (1+n*n/3>F(311,100)**2 if k=='lo' else 1+n*n/3<F(312,100)**2)
for V in [F(311,100),F(312,100),F(311362,100000)]:
 W=V*V;Y=3-4/W
 assert (W-1)*(1-4/W)**2+Y**2==W
 assert (W-1)*(4/W)**2+(Y-1)**2==4
for t in [F(51,10),F(511,100),F(512,100),F(53,10),F(6)]:
 Vsq=1+t*t/3; bSq=1+2*t-t*t/3
 assert Vsq*Vsq-bSq*(t+1)**2==F(4,9)*t*(t**3-3*t*t-9*t-9)

def Q8(v):
 x=v*v
 return x**3-6*x*x-7*x+16
assert Q8(F(2586,1000))<0<Q8(F(2587,1000))
assert 4*tick(2600,2600)>10**6 and 2*push(2600)**2<4000000
decimal.getcontext().prec=85
D=decimal.Decimal
cube=(D(2).ln()*D(2)/3).exp()
x=1+cube+cube*cube
vv=(1+x*x/3).sqrt()
assert D("3.113622")<vv<D("3.113623")
den=10**10
def witness(V0,n):
 K=D(V0)
 X=(K*K-1).sqrt(); Y=3-4/(K*K); Z=X*(1-4/(K*K))
 r=X-D(3).sqrt();s=(4-r*r).sqrt()
 if n==5:s=1
 p=[(X,1),(X,-1),(Z,Y),(-Z,Y),(0,s)]
 if n==6:p.append((r,0))
 bound=math.ceil(K*D("1.00000001")*den)+1
 grid=[(round(D(a)*D("1.00000001")*den),round(D(b)*D("1.00000001")*den)) for a,b in p]
 ext=grid+[(-a,-b) for a,b in grid]
 d0=min((a-c)**2+(b-d)**2 for (a,b),(c,d) in itertools.combinations(ext,2))
 mx=max(a*a+b*b for a,b in ext)
 assert d0>=4*den*den and mx<=bound*bound
 return {'common_denominator':den,'center_bound_numerator':bound,'min_squared_distance_numerator':d0,'max_squared_radius_numerator':mx,'representative_grid':grid}
den8=10**10
K=D("2.586291"); lo=D("2.586");hi=D("2.587")
for i in range(120):
 mid=(lo+hi)/2;x=mid*mid
 if x**3-6*x*x-7*x+16<0:lo=mid
 else:hi=mid
K=hi+D("0.0000001")
X=K-2/K;Y=2*(K*K-1).sqrt()/K
p=[(K,0),(X,Y),(-X,Y),(0,1)]
P=[(round(D(a)*D("1.00000001")*den8),round(D(b)*D("1.00000001")*den8)) for a,b in p]
U=P+[(-a,-b) for a,b in P]
m8=min((a-c)**2+(b-d)**2 for (a,b),(c,d) in itertools.combinations(U,2))
q8=max(a*a+b*b for a,b in U);R8=math.ceil(K*D("1.00000001")*den8)+1
assert m8>=4*den8*den8 and q8<=R8*R8
print(json.dumps({'anti8':anti8,'center8_bracket_high':str(hi),'rational8':{'bound':R8,'den':den8,'points':P,'dist2_min':m8,'rad2_max':q8},'anti10':anti10,'anti12':anti12,'uniform_3120':{'d':d,'e':e,'outer_among_same':w,'same':3*d+e+w},'radical_center12':str(vv),'rational10':witness(D(8).sqrt(),5),'rational12':witness("3.113623",6)}))
