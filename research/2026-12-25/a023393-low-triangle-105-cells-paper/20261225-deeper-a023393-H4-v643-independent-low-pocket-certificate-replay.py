# Pure certificate verifier for V633/V640. No search, bisection, or trig library.
from fractions import Fraction as R
from itertools import combinations_with_replacement
from pathlib import Path
from math import factorial
import hashlib
import json
import sys

EXPECTED_SHA="ecdb82537aa0ef6179f70e7f4520bebc12479d0803b9e3f60e256e26908a259b"
T=1_000_000
PI_UP=R(3141592654,10**9)
E,K,B0=3195,3796,2000

def a_partial(x,k):
    return sum(((-1)**i * x**(2*i+1)/R(2*i+1) for i in range(k)),R(0))

def attest_pi():
    x,y=R(1,5),R(1,239)
    a=sorted((a_partial(x,9),a_partial(x,10)))
    b=sorted((a_partial(y,4),a_partial(y,5)))
    upper=16*a[1]-4*b[0]
    lower=16*a[0]-4*b[1]
    s=2*x/(1-x*x); d=2*s/(1-s*s)
    assert (d-y)/(1+d*y)==1 and 4*x<1
    assert 3<lower<upper<PI_UP<4
    return PI_UP-upper

def qc(i,j):
    x,y=R(i,1000),R(j,1000)
    return (x/y+y/x)/2-2/(x*y)

def cap(lo,hi,e):
    assert 0<lo<=hi<=e
    return max(qc(lo,e),qc(hi,e))

def ly(m):
    assert type(m) is int and 0<=m<=T//2
    z=R(m,T)*PI_UP
    assert z<2
    return sum(((-1)**i*z**(2*i)/factorial(2*i) for i in range(4)),R(0))

def validtick(m,q):
    return m==0 or q<=0 and 0<=m<=T//2 or ly(m)>=q

def main():
    b=Path(sys.argv[1]).read_bytes()
    assert len(b)==28405 and hashlib.sha256(b).hexdigest()==EXPECTED_SHA
    d=json.loads(b)
    pi_slack=attest_pi()
    grid=(1420,1460,1500,1540,1580,1620,1660,1700,1740,1780,1820,1860,1900,1940,1960)
    assert d["version"]=="V633" and (d["phaseScale"],d["moderateCap"],d["greatestCap"])==(T,E,K)
    assert tuple(d["ends"])==grid and qc(grid[-1],grid[-1])<R(1,2)
    assert R(grid[-1],4000)<R(1,2)
    assert qc(B0,B0)<=qc(E,E) and qc(B0,E)<=qc(E,E)
    expected={(grid[i],grid[i+1],grid[j],grid[j+1])
              for i,j in combinations_with_replacement(range(len(grid)-1),2)}
    checks=d["finiteCertificate"]
    found={tuple(c["box"]) for c in checks}
    assert found==expected and len(checks)==len(found)==105
    minima={k:None for k in ("insideEitherArc","acrossLowA","acrossLowB")}
    min_three=T
    for cell in checks:
        a0,a1,b0,b1=cell["box"]
        A,B,t,C,uA,uB=cell["angles"]
        assert all(type(m) is int and 0<m<=T//2 for m in (A,B,t,C,uA,uB))
        rA,rB=cell["refinedMinima"]
        assert type(rA) is int and type(rB) is int and B0<min(rA,rB)<=max(rA,rB)<E
        q_da=cap(a0,a1,E); q_db=cap(b0,b1,E); q_ab=cap(a0,a1,b1)
        assert q_ab<R(1,2)
        tests=((A,q_da),(B,q_db),(t,qc(E,E)),(C,q_ab),(uA,cap(rA,E,K)),(uB,cap(rB,E,K)))
        assert all(validtick(m,q) for m,q in tests)
        nearA,nearB=cell["nearTicks"]
        assert nearA==T-C-B-t and nearB==T-C-A-t
        assert 0<=nearA<=T//2 and 0<=nearB<=T//2
        assert cap(a0,a1,rA)<ly(nearA) and cap(b0,b1,rB)<ly(nearB)
        three=A+B+2*t-(T-C)
        assert three==cell["threeMargin"] and three>0
        min_three=min(min_three,three)
        actual={"insideEitherArc":uA+uB-(T-C-A-B),
                "acrossLowA":2*uA-(T-2*B-2*t),
                "acrossLowB":2*uB-(T-2*A-2*t)}
        assert actual==cell["margins"] and cell["closed"] is True and cell["why"]=="gap_budget"
        for tag,margin in actual.items():
            assert margin>0
            minima[tag]=margin if minima[tag] is None else min(margin,minima[tag])
    assert min_three==134554 and minima=={"insideEitherArc":69796,"acrossLowA":34684,"acrossLowB":15422}
    print(json.dumps({"verified":len(checks),"coverage":"all sorted low rectangles",
      "piUpperCertifiedSlack":str(pi_slack),"threeMediumMarginMin":min_three,"minimumGapMargins":minima,
      "certificateSha256":EXPECTED_SHA,"scope":"certificate-only rational checks, no new search and no Lean"},
      sort_keys=True))
if __name__=="__main__":
    main()
