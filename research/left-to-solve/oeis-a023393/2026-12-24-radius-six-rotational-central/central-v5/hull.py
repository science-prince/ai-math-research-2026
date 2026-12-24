from pathlib import Path
from math import acos as macos, cos as mcos, pi as mpi, sqrt as msqrt
from Intervals import *
W0=15602032
assert 2*pi/d < I(W0)/M
C=rt(12)
def arc_ratio(a,b):
    # arccos(a/b), 0<a<b
    a,b=I(a),I(b)
    return 2*atan(rt((b-a)/(a+b)))
def free(v,t):
    v,t=I(v),I(t)
    if v.h<=t.l:return I(0)
    # F_t is nondecreasing in v; use exact upper v if range straddles.
    if v.l<=t.h:
        v=I(Fraction(v.h,S))
        if v.h<=t.l:return I(0)
    return rt(v*v-t*t)-t*arc_ratio(t,v)
def edgeSupport(c0,lam,lo):
    c0,lam,lo=I(c0),I(lam),I(lo)
    if c0*cos(lo)<lam:
        return c0*sin(lo)-lam*lo
    return free(c0,lam)
def polyval(h,p):
    q=pi/(2*h)
    return p*p*(2*cos(q)*cos(q)-1)/(8*h*sin(q)*cos(q))
def guess(items,B0,M0=None):
    M0=[0]*len(items) if M0 is None else M0
    l,u=0,max(items)
    for _ in range(36):
        q=(l+u)/2
        if sum(max(g,macos(min(1,q/v))) for v,g in zip(items,M0))>B0:l=q
        else:u=q
    return Fraction(max(1,round((l+u)*500000)),10**6)
def rguess(w):
    z=(1+w)*2*macos(msqrt(.96))/2
    return 5*mcos(z)-msqrt(4-25*(1-mcos(z)**2))
def cmp_h(n,h,w,t):
    w=min(w,h*t)
    a,rem=divmod(w,t)
    ww=[t]*a+([rem] if a<h else [])
    ww+=[0]*(h-len(ww))
    rs=[rho(v) for v in ww]; rr=[rguess(v/10**6) for v in ww]
    q=guess(rr,mpi); a0=guess([r*r for r in rr],2*mpi)
    P=2*pi*q+2*sum((free(r,q) for r in rs),I(0))
    A=pi*a0+sum((free(r*r,a0) for r in rs),I(0))/2
    Udual=1+P/4+A/C
    Upol=1+P/4+polyval(h,P)/C
    if P<2*h:return -1.0
    assert Udual<n or Upol<n,(n,h,w,t,Udual,Upol)
    return min(Udual.h,Upol.h)/S
caps={
 8:[920000,880000,800000,680000,440000,190000],
 9:[880000,800000,680000,440000,190000],
 10:[830000,720000,470000,190000],
 11:[730000,510000,190000],
 12:[560000,190000],
 13:[190000]
}
for m,seq in caps.items():
    W=W0-m*M
    if W<0:continue
    s=[]
    for j,t in enumerate(seq):
        n=28-m-j
        bound=max(cmp_h(n,h,W,t) for h in range(3,min(n,13)+1))
        r=rho(t)
        cells=r.l*20//S
        print("cascade",m,n,t,cells,bound)
        s.append(cells)
        W-=t
    print("root radial lows",m,s)

# Hull contains the radius-3 disk if N=28; strictly verify the cap cutoff.
x=I(3); y=rt(25-x*x)
al=arc_ratio(x,5)
cap=1+(10*pi-10*al+2*y)/4+(25*pi-25*al+x*y)/C
assert cap<28
assert cos(I(".4027"))>I(".92")
assert cos(I(".4546"))>(I(9)+I("4.2")*I("4.2")-4)/(6*I("4.2"))
assert cos(I(".4546"))>(2*I("4.2")*I("4.2")-4)/(2*I("4.2")*I("4.2"))
pr=I("4.330");ar=I("17.35")
P=2*pi*pr+12*free(5,pr)
A=pi*ar+3*free(25,ar)+I("4.5")*free(I("17.64"),ar)
assert 1+P/4+A/C<28
print("analytic m≤6 verdict",1+P/4+A/C)
for h in [14,15]:
    m=8
    P=2*pi*Fraction(46194,10**4)+2*m*free(5,Fraction(46194,10**4))
    best=-1
    for t in range(1,min(m,h-m)+1):
        w=[25]*(m-t)+[21]*(2*t)+[17.64]*(h-m-t)
        l=[.4027]*(m-t)+[0]*(2*t)+[.4546]*(h-m-t)
        lam=guess(w,2*mpi,l)
        A=pi*lam+((m-t)*edgeSupport(25,lam,'.4027')+2*t*free(21,lam)+(h-m-t)*edgeSupport('17.64',lam,'.4546'))/2
        score=1+P/4+A/C
        assert score<28,(h,t,lam,score)
        best=max(best,score.h)
    print("m=8 high hull excluded",h,best/S)

