from fractions import Fraction as F
from math import ceil
import json

def short_log(z,N=38):
    h=(z-1)/(z+1)
    total=2*sum((h**(2*i+1)/F(2*i+1) for i in range(N)),F(0))
    return (total,total+2*h**(2*N+1)/((2*N+1)*(1-h*h)))
L2,H2=short_log(F(2))
def log_interval(z):
    assert z>0
    k=0
    while z<1:
        z*=2
        k-=1
    while z>=2:
        z/=2
        k+=1
    a,b=short_log(z)
    return (a+k*(L2 if k>=0 else H2),b+k*(H2 if k>=0 else L2))
def lo(z): return log_interval(F(z))[0]
def hi(z): return log_interval(F(z))[1]
def lower(z,scale): return z.numerator*scale//z.denominator
def upper(z,scale): return ceil(z*scale)
T=590; L=5; x=F('6.38012'); m=10856; K=9546; R=35
rho=F('13.95'); mu=F('.55'); c=F('7.255'); r=F('5.3301'); s=F('.1297')
a=F('3.45'); b=F('1.93'); ell=F('3.006'); asup=F('7.248'); A=F('2.7591')
assert T**3>128 and lo(T)>x>4
assert 3/(1-F(1,T)-F(1,T*T))<ell
assert 1+F(1,3*T*T)<F('1.001')
assert F('1.001')/T**13<F('.01')
assert 3*F('1.001')/(1-F('.01'))<4
assert F(5,T**13)<F('.001') and 2<T**15
assert T*(9*x-F('2.101'))/ell>m
assert hi(2)<F('.7')
assert (1+F(1,16))*(1+F(1,4))**2<2
assert F(1,3)<=mu<=1 and 1<rho
assert r*x>R-1 and m*x/c>K
assert r*s*c>L and L/c+L/F(m*x)<1
sp=s+F(L,m); rp=r+1/x; Q=rp*sp*c/L
assert sp<1 and rp<6 and 1<Q
g=F(3,5)-1/(5*Q)
assert 0<g<F('.41') and 5*g*6<13
beta=sp/(R-1); D=F(R+1,3*(R-1)); E=F(R,2*(R-1))+beta/2
assert beta<F(1,2)
assert mu*L*hi(rho)<asup
assert (1-asup/c)*m>F('6.7')
assert hi(m)<F('1.5')*x and hi(4)<2 and hi(13)<3
assert asup+3+(2+F('1.5')-F('6.7'))*x<0
assert rho*ell*c*(r+sp/x)/T<A
W=c*(r+sp/x)/2
sv=[[1,2810,5463,7983,10387,12691,14906,17041,19105,21104,23044,24930,26767,28557,30305,32012,33683,35319,36922,38494,40037],[1,9467,15509,20330,24463,28137,31479,34566,37447,40160,42730,45178,47521,49770,51936,54028,56052,58015,59922,61778,63586],[53580,58044,61945,65454,68671,71657,74457,77101,79613,82011,84309,86518,88649,90709,92704,94641,96524,98357,100000,100000,100000]]
U=[]
for tau,V in enumerate(sv):
    assert len(V)==21
    row=[]
    for i,k in enumerate(V):
        d=F(i,20); v0=F(k,100000)
        assert 0<v0<=1
        lam=A*tau-a+2*d/v0
        quad=0 if lam<=0 else lam-b if lam>=2*b else lam**2/(4*b)
        row.append(upper(2*d*(hi(v0)-1)+quad,10**6))
    assert all(y<=z for z,y in zip(row,row[1:]))
    U.append(row)
def rowbound(row):
    return (F(row[0]+row[-1]+2*sum(row[1:-1]),40)+F(row[0]-row[-1],K))/10**6
rows=(rowbound(U[0])+2*rowbound(U[1])+2*rowbound(U[2]))/5
cols=Q*(a*E+b*D)
norm=8*g*c*sp
fact=hi(W)+F(3,2)+(hi(K)+F(1,2))/K
rest=2*hi(L*K)/K+F(2,L*K*K)
rhs=rows+cols+norm+fact+rest
sigma=1-(1-mu)**2/2
lhs=(sigma*L-1)*lo(rho)
assert rhs<F('9.205')<F('9.2076')<lhs
print(json.dumps(dict(T=T,q_bound=T**3,grid=(T**3-1-25)//24+1,root=dict(x0=str(x),m0=m,K0=K,Rmin=R),constants=dict(A=str(A),a=str(a),b=str(b),r=str(r),s=str(s),c=str(c),rho=str(rho),mu=str(mu),sigma=str(sigma)),tangents=sv,upper_table=U,rounded_upper_million=dict(rows=upper(rows,10**6),cols=upper(cols,10**6),norm=upper(norm,10**6),factorial=upper(fact,10**6),remainder=upper(rest,10**6),rhs=upper(rhs,10**6)),lhs_rounded_lower_million=lower(lhs,10**6),separated_margin='0.0026',status='EXACT_RATIONAL_SUCCESS'),separators=(',',':')))
