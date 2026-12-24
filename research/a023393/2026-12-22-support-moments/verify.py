"""Integer interval certificate for outer-ring rank deficits in unit disk packing.
Run: python3 -I -B verify.py. No third-party dependencies or floats."""
from math import isqrt
from fractions import Fraction
assert __debug__
S=10**24
def ceildiv(a,b): return -((-a)//b)
def I(x):
    if isinstance(x,B):return x
    a=Fraction(x)*S
    return B(a.numerator//a.denominator,ceildiv(a.numerator,a.denominator))
class B:
    def __init__(self,l,h):
        assert type(l)==type(h)==int and l<=h
        self.l,self.h=l,h
    def __neg__(x):return B(-x.h,-x.l)
    def __add__(x,y):
        y=I(y)
        return B(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __sub__(x,y):return x+(-I(y))
    def __rsub__(x,y):return I(y)+(-x)
    def __mul__(x,y):
        y=I(y)
        z=[a*b for a in (x.l,x.h) for b in (y.l,y.h)]
        return B(min(z)//S,ceildiv(max(z),S))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=I(y)
        assert y.l>0
        return x*B(S*S//y.h,ceildiv(S*S,y.l))
    def __rtruediv__(x,y):return I(y)/x
    def __lt__(x,y):return x.h<I(y).l
    def __gt__(x,y):return x.l>I(y).h
    def __repr__(x):
        s=10**12
        return '[%d,%d] e-12'%(x.l//s,ceildiv(x.h,s))
def rt(x):
    x=I(x)
    assert x.l>=0
    return B(isqrt(x.l*S),isqrt(x.h*S)+1)
def trig(x,j): # j=0 cosine; j=1 sine. Alternating, with decreasing terms from the second term for |x|<=3.
    x=I(x)
    assert x.l>=0 and x.h<=3*S
    term=x if j else I(1)
    s=term
    for k in range(1,24):
        term=-term*x*x/((2*k+j)*(2*k-1+j))
        prev=s
        s+=term
    return B(min(prev.l,s.l),max(prev.h,s.h))
def sin(x):return trig(x,1)
def cos(x):return trig(x,0)
def atan(x):
    x=I(x)
    assert x.l>=0
    if x.h>3*S//4: # atan(x)=2 atan(x/(1+sqrt(1+x^2))) for x>=0
        return 2*atan(x/(1+rt(1+x*x)))
    z=s=x
    for k in range(1,241):
        z=-z*x*x
        prev=s
        s+=z/(2*k+1)
    return B(min(prev.l,s.l),max(prev.h,s.h))
pi=16*atan(I(1)/5)-4*atan(I(1)/239) # Machin
from functools import lru_cache
M=10**7
qI=lambda k:I(k)/M
s3=rt(3)
s12=2*s3
def hi(x):return B(x.h,x.h)
def lo(x):return B(x.l,x.l)
def qprint(x):
    return '[%s,%s]/10^6' % ((x.l*10**6)//S,ceildiv(x.h*10**6,S))
def maxI(x,y):return B(max(x.l,y.l),max(x.h,y.h))
def minI(x,y):return B(min(x.l,y.l),min(x.h,y.h))
def archive(bv,N,case):
    disk=I(bv); C=disk-4/disk;u=rt(disk*disk-1)-s3
    d=2*atan(1/rt(disk*disk-1))
    maxwall=2*pi/d
    hmax=maxwall.h//S
    Wceil=ceildiv(M*maxwall.h,S)
    bmax=(pi*C).h//S
    assert disk>4 and disk* cos(2*d)>2
    # A hull not containing the origin strictly would fit in a half-disk.
    assert 1+disk*(pi+2)/4+pi*disk*disk/(4*s3) < N
    @lru_cache(None)
    def rho(k):
        z=(1+qI(k))*d/2
        sn=sin(z)
        return disk*cos(z)-rt(4-disk*disk*sn*sn)
    def F(g):return disk/2*sin(g/2)+disk*disk/(4*s3)*sin(g)
    def Fprime(g):return disk/4*cos(g/2)+disk*disk/(4*s3)*cos(g)
    def reg(m):return 1+m*F(2*pi/m)
    fewer=tuple(m for m in range(3,hmax+1) if reg(m)<N)
    allowed=tuple(m for m in range(3,hmax+1) if m not in fewer)
    assert set(case)<=set(allowed)
    total=0
    print('B=%s N=%s initially allowed=%s' % (bv,N,allowed))
    for m,rows in case.items():
        W=Wceil-m*M
        mu=2*pi/m
        Fmu,Fpmu=F(mu),Fprime(mu)
        allowance=reg(m)-N
        @lru_cache(None)
        def loss(k):
            t=maxI(mu,d*(1+qI(k)))
            return Fmu+Fpmu*(t-mu)-F(t)
        @lru_cache(None)
        def cap(j):
            if not j*loss(M)>allowance:return M
            low,upper=0,M
            while low+1<upper:
                mid=(low+upper)//2
                if j*loss(mid)>allowance:upper=mid
                else:low=mid
            assert j*loss(upper)>allowance
            return upper
        for e,row in enumerate(rows):
            tick,lam=row[:2]
            dual=I(row[2]) if len(row)>2 and row[2] is not None else None
            T=int(Fraction(tick)*M) if tick is not None else min(W,cap(e+1),M)
            l=I(lam)
            assert T>=0 and T<=M and W>=0 and l>0 and l<u
            q=N-m-e
            assert I(q)>C+1
            def J(radius):
                y=rt(radius*radius-l*l)
                return 2*(y-l*atan(y/l))
            ju=J(u)
            fill=[]; remain=W
            for j in range(e+1,e+q+1):
                v=min(T,cap(j),remain)
                if v<=0:break
                fill.append(v)
                remain-=v
            inc=sum(J(rho(k))-ju for k in fill)
            rmax=rho(T)
            if dual is not None:
                assert dual>0
                def G(r):
                    # Maximize f(r,g)-dual*g on 0<=g<=pi. Let x=cos(g/2).
                    a=r*r/s12; k=r/4
                    x=minI(I(1),(rt(k*k+4*a*(a/2+dual))-k)/(2*a))
                    sy=rt(maxI(I(0),1-x*x))
                    return (r/2+a*x)*sy-2*dual*atan(sy/x)
                gu=G(u)
                gi=sum(G(rho(k))-gu for k in fill)
            least=None
            for b in range(3,min(q,bmax)+1):
                z=pi/b
                P=hi(minI(2*b*rmax*sin(z),2*pi*l+b*ju+inc))
                f=1+P/4+P*P*cos(z)/(4*b*sin(z)*s12)
                gap=maxI(2*b-P,q-f)
                if dual is not None:
                    gap=maxI(gap,q-(1+2*pi*dual+b*gu+gi))
                assert gap>0,(bv,N,m,e,q,b,gap,l,dual)
                least=gap if least is None else minI(least,gap)
                total+=1
            print('  m=%d removed=%d q=%d T=%d/%d for lambda=%s dual=%s, comparisons=%d margin=%s' % (m,e,q,T,M,lam,row[2] if len(row)>2 else None,min(q,bmax)-2,qprint(least)))
            if tick is not None:
                W-=T
                assert e+1<len(rows)
            else: assert e+1==len(rows)
    # Passing cases are certified independently; an omitted m is not ruled out.
    remaining=tuple(m for m in allowed if m not in case)
    expected={('5.95',41):(), ('6.99',55):(), ('10.996',127):(),
              ('7',55):(16,17,18,19,20), ('9',87):tuple(range(18,28)),
              ('8',70):tuple(range(17,26)), ('10',106):tuple(range(22,30)), ('11',127):(29,30,31)}
    assert remaining==expected[(bv,N)]
    print('  certified excluded=%s remaining=%s cases=%d' % (tuple(case),remaining,total))
    return total
cases=[
 ('8',70,{16:[["0.967","5.2052031","7.5528841"],["0.977","5.2052031","7.2687344"],[None,"6.0753954","7.1072857"]]}),
 ('5.95',41,{13:[[None,"3.8849162","3.4836062"]],14:[["0.954","4.0067111","3.4391446"],["0.948","3.8480572","3.3983882"],["0.947","4.0467752","3.3279908"],["0.947","3.8160059","3.276119"],[None,"3.6621598","3.2242472"]],15:[["0.957","3.8464547","3.3983882"],["0.963","4.0451726","3.3242856"],["0.982","3.8144034","3.2724138"],[None,"3.6605572","3.220542"]],16:[["0.971","4.04357","3.3242856"],["0.994","3.8128008","3.2724138"],[None,"3.6605572","3.2168369"]],17:[["0.999","3.8111982","3.2687087"],[None,"3.6589547","3.2131318"]],18:[[None,"3.6589547","3.2131318"]]}),
 ('6.99',55,{16:[[None,"4.9857281","5.1597856"]],17:[["0.92","5.1588051","5.1194554"],["0.916","4.9889333","5.0791252"],["0.913","4.8703435","5.0387949"],["0.92","5.0626512","4.968217"],[None,"4.8879717","4.9178042"]],18:[["0.911","4.9889333","5.0740839"],["0.907","4.868741","5.0337536"],["0.908","5.0626512","4.9631758"],["0.91","4.8847666","4.9178042"],[None,"4.1860486","4.8673915"]],19:[["0.91","4.8671384","5.0287124"],["0.914","5.0610486","4.9631758"],["0.922","4.883164","4.912763"],[None,"4.1860486","4.8623502"]],20:[["0.918","5.0610486","4.9581345"],["0.93","4.8815615","4.9077217"],[None,"4.1860486","4.8573089"]],21:[[None,"4.8879717","4.9026804"]]}),
 ('10.996',127,{29:[[None,"9.0869734","14.5035824"]],30:[["0.878","8.9363324","14.4695391"],["0.926","9.0917811","14.4241481"],[None,"9.0485119","14.3901048"]],31:[["0.82","9.0917811","14.4241481"],["0.817","9.0164606","14.3901048"],["0.813","8.9507555","14.3560614"],["0.806","8.8930632","14.3220181"],[None,"9.0949863","14.2539315"]],32:[["0.825","9.0132555","14.378757"],["0.827","8.9491529","14.3447137"],["0.836","8.8898581","14.3106704"],[None,"9.1606914",None]],33:[["0.949","8.9475504","14.3333659"],[None,"8.9219093","14.2879748"]],34:[[None,"8.9251145","14.2879748"]]}),
 ('7',55,{15:[('0.857','5.1961524'),('0.872','5.1961524'),(None,'5.1961524')],21:[('0.845','5.1192293'),(None,'5.0983960')]}),
 ('9',87,{28:[(None,'7.1433108')]}),
 ('10',106,{30:[["0.874","7.8764774","11.561085"],[None,"8.0864133","11.5034368"]],31:[(None,'8.1585287')]}),
 ('11',127,{32:[["0.817","9.0172721","14.389553"],["0.814","8.951567","14.355488"],["0.809","8.8938747","14.3214231"],[None,"9.0990029","14.2646481"]],28:[('0.763','9.2224003'),('0.775','9.2224003'),(None,'9.2191952')],33:[('0.743','9.1871439'),('0.742','9.1775285'),(None,'9.1647080')],34:[(None,'9.1743234')]})
]
print('total certified hull-count comparisons:',sum(archive(*row) for row in cases))
