
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
import itertools,math,json
lo=F(3332,1000);hi=F(3334,1000)
P=lambda v:(v-1)*v**5-4*(4-v)*(v+1)*(v*v-2)**2
assert P(lo)<0<P(hi)
logs=1/(hi-1)+5/hi+1/(4-lo)-1/(lo+1)-4*hi/(lo*lo-2)
assert logs>0
assert lo*lo-4-F(3,2)**2>F(24,5)
q=(F(3,2)**2+lo*lo-4)/(3*lo)
assert q>F(93,100) and 1-F(93,100)**2<F(37,100)**2
assert 2*hi*F(3,2)**2*F(37,100)<F(28,5)
assert F(132,100)**2<F(7,4)
assert F(98,100)**2<F(48,49)
assert F(132,100)*F(98,100)>F(5,4)
assert (1+4/lo)**2<5 # numerical bracket auxiliaries
S=10**15;T=10**6;U=3141592654
def row(a,b,k):
 z=(U*k)**2
 assert (360*S**4*z-30*S**2*z*z+z*z*z)*a*b<=360*S**6*(4000000-(b-a)**2)
for a,b,k in [(3334,3334,193932),(1000,2135,310319),(2135,2135,310319),
              (1500,3334,114163),(2135,3334,114163)]:
 row(a,b,k)
assert 6*193932>T and 4*310319>T and 4*193932+310319>T and 4*193932+2*114163>T
assert 2*351259+310319>T
assert 3*193932+2*131399+310319>T
assert 193932+4*131399+310319>T
with localcontext() as ctx:
 ctx.prec=85
 def pd(x): return (x-1)*x**5-4*(4-x)*(x+1)*(x*x-2)**2
 for _ in range(200):
  mid=(lo+hi)/2
  if P(mid)<0:lo=mid
  else:hi=mid
 R=D(hi.numerator)/D(hi.denominator)
 V=R+D("0.00000001");C=D(1)-D(2)/(V*V);S=D(2)*(V*V-1).sqrt()/(V*V)
 points=[(V,D(0)),(V*C,V*S),(V*C,-V*S),(V*(2*C*C-1),2*V*C*S),(V*(2*C*C-1),-2*V*C*S),
         (V-2,D(0)),(D(0),(V*(4-V)).sqrt())]
 den=10**12;scale=D("1.000000001")
 pts=[(round(den*x*scale),round(den*y*scale)) for x,y in points]
 bound=math.ceil(V*den*scale)+1
 ex=pts+[(-a,-b) for a,b in pts]
 low=min((a-c)**2+(b-d)**2 for (a,b),(c,d) in itertools.combinations(ex,2))
 high=max(a*a+b*b for a,b in ex)
 assert low>=4*den*den and high<=bound*bound
 print(json.dumps({'center_root':str(R),'container_radius':str(R+1),'rational_centers':pts,'center_bound_numerator':bound,'den':den,'verified_min_dist_sq':low,'verified_max_rad_sq':high}))
