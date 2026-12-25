# Fixed read-only V608 six-ray gate on the immutable 168 highest-band boxes.
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import re
import sys
import time

PREFIX_SHA = "4cad7ce20ba6e7d8b5b611109209f2eb78926110bcd18b0fedbeb0c103ad7d52"
MARKER = b"def boxBook : Array (Array Nat \xc3\x97 Array Nat) := #[\n"
ROW = re.compile(rb"\(#\[([0-9,]+)\],#\[([0-9,]+)\]\)")

def q(a, e):
    return (a*a+e*e-4)/(2*a*e)

def upper_cos2(l, h, e):
    z = max(F(0), min(F(1), max(q(l,e),q(h,e))))
    return z*z

def check(row):
    lo, hi = [list(map(int, p.split(b","))) for p in row]
    assert len(lo) == len(hi) == 8
    assert all(1000<=a<=b for a,b in zip(lo,hi))
    assert all(lo[i] <= lo[i+1] and hi[i] <= hi[i+1] for i in range(7))
    e, c, bmax = F(hi[5],1000), F(lo[2],1000), F(hi[1],1000)
    g = e*e
    if not (bmax <= e and c >= e-4/e and bmax*bmax-bmax <= 4 and 2 <= g
            and 4*(g-2)**2 <= 3*g*g):
        return {"premises":False}
    u = upper_cos2(F(lo[0],1000),F(hi[0],1000),e)
    v = upper_cos2(F(lo[1],1000),F(hi[1],1000),e)
    s = 4*(g-1)/(g*g)
    p = u+v+s-1
    axial = (3*g-4)**2/g**3
    margins = {"budget":2*(g-2)**2-g*g, "axisA":u-axial, "axisB":v-axial,
               "firstSum":u*v-s, "positivity":p, "lastSum":p*p-4*s*u*v}
    fails = sorted(k for k,val in margins.items() if val<0)
    return {"premises":True,"excludes":bool(fails),"gatesFailed":fails,
            "negativeMargins":{k:str(margins[k]) for k in fails},
            "largestSquaredSumMargin":str(margins["lastSum"])}

def main():
    start = time.perf_counter()
    raw=Path(sys.argv[1]).read_bytes()
    assert len(raw) == 515332 and hashlib.sha256(raw).hexdigest() == PREFIX_SHA
    assert raw.count(MARKER) == 1
    end = b"\n]\ndef splitBook :"
    trailing = raw.split(MARKER,1)[1]
    assert trailing.count(end) == 1
    literal = trailing.split(end,1)[0]
    rows = ROW.findall(literal)
    assert len(rows) == 168
    results = [check(row) for row in rows]
    result = {"scope":"immutable existing highest-band radial leaf boxes only; no new search and no Lean",
              "prefixSha256":PREFIX_SHA, "boxLiteralSha256":hashlib.sha256(literal).hexdigest(),
              "rowCount":len(rows), "allProjectionPremises":sum(r["premises"] for r in results),
              "excludedCount":sum(r.get("excludes",False) for r in results),
              "excludedRows":[{"zeroBasedRow":i, **r} for i,r in enumerate(results) if r.get("excludes")],
              "elapsedSeconds":round(time.perf_counter()-start,6)}
    print(json.dumps(result,sort_keys=True))
if __name__ == "__main__":
    main()
