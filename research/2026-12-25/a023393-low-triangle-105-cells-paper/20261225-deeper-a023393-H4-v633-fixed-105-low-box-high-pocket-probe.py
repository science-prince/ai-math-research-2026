# Fixed, nonadaptive exact low-grid probe for the two-arc high-pocket projection.
from fractions import Fraction as F
from functools import cache
import json
import time

E,K,BASE=3195,3796,2000
L,U,STEP=1420,1960,40
T,P,D=10**6,3141592654,10**15
D2,D4,D6=D**2,D**4,D**6
assert BASE*E>=E*E-4*10**6 and BASE>U

def atan_bounds(z,n):
    lo=sum(((-1)**j*z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
    hi=lo+(-1)**n*z**(2*n+1)/F(2*n+1)
    return min(lo,hi),max(lo,hi)

def pi_cert():
    x,y=F(1,5),F(1,239)
    z=2*x/(1-x*x); z=2*z/(1-z*z)
    assert (z-y)/(1+z*y)==1 and 4*x<1
    a,b=atan_bounds(x,12); c,d=atan_bounds(y,6)
    lo,hi=16*a-4*d,16*b-4*c
    assert F(3141592653,10**9)<lo<hi<F(P,10**9)<4

def q(x,y):
    return F(x*x+y*y-4*10**6,2*x*y)

def over(L,H,Y):
    assert 0<L<=H<=Y
    return max(q(L,Y),q(H,Y))

@cache
def cos_low(m):
    assert 0<=m<=T//2
    x=(P*m)**2
    return F(720*D6-360*D4*x+30*D2*x*x-x*x*x,720*D6)

@cache
def tick(z):
    if z<=0:return T//2
    if z>=1:return 0
    l,h=0,T//2+1
    while l+1<h:
        m=(l+h)//2
        if cos_low(m)>=z:l=m
        else:h=m
    return l

def improve_radius(L,H,d):
    # All candidates are in the proven radial interval [BASE,E].
    if d>=T//2:
        return BASE
    if d<0:
        return E
    cap=cos_low(d)
    if over(L,H,BASE)>=cap:
        return BASE
    l,h=BASE,E+1
    while l+1<h:
        m=(l+h)//2
        if over(L,H,m)<cap:l=m
        else:h=m
    return l

def cell(a0,a1,b0,b1):
    mutual=over(a0,a1,b1)
    # This initial guarantee yields medium r>2 by nearest low phase <=pi/3.
    assert mutual<F(1,2)
    a,b=tick(over(a0,a1,E)),tick(over(b0,b1,E))
    t,c=tick(q(E,E)),tick(mutual)
    three=a+b+2*t+c-T
    if three<=0:
        return {"closed":False,"why":"needs_split_or_three_case","threeMargin":three}
    nearA=T-c-b-t
    nearB=T-c-a-t
    rA,rB=improve_radius(a0,a1,nearA),improve_radius(b0,b1,nearB)
    if rA==E or rB==E:
        return {"closed":True,"why":"refined_medium_cap",
                "threeMargin":three,"nearTicks":[nearA,nearB],"refinedMinima":[rA,rB]}
    uA,uB=tick(over(rA,E,K)),tick(over(rB,E,K))
    margins={"insideEitherArc":uA+uB-(T-c-a-b),
             "acrossLowA":2*uA-(T-2*b-2*t),
             "acrossLowB":2*uB-(T-2*a-2*t)}
    return {"closed":min(margins.values())>0, "why":"gap_budget",
            "angles":[a,b,t,c,uA,uB],"threeMargin":three,"nearTicks":[nearA,nearB],
            "refinedMinima":[rA,rB],"margins":margins}

def main():
    start=time.perf_counter()
    pi_cert()
    ends=list(range(L,U,STEP))+[U]
    cells=[]
    for i in range(len(ends)-1):
        for j in range(i,len(ends)-1):
            la,ha,lb,hb=ends[i],ends[i+1],ends[j],ends[j+1]
            cells.append({"box":[la,ha,lb,hb],**cell(la,ha,lb,hb)})
    assert len(cells)==105
    positive=[r for r in cells if r["closed"] and "margins" in r]
    min_positive=min((min(r["margins"].values()) for r in positive),default=None)
    unresolved=[r for r in cells if not r["closed"]]
    print(json.dumps({"scope":"fixed 105 sorted low cells; analytic projection exact arithmetic only, not Lean or official",
       "ends":ends,"moderateCap":E,"greatestCap":K,"phaseScale":T,
       "closed":len(cells)-len(unresolved),"inputCells":len(cells),
       "minimumAllGapMarginTicks":min_positive,
       "minimumThreeCaseMargin":min(z["threeMargin"] for z in cells),
       "unresolved":unresolved,"finiteCertificate":cells,
       "anglesEvaluated":tick.cache_info().currsize,
       "elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True,ensure_ascii=False))

if __name__=="__main__":
    main()
