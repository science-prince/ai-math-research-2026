"""Check sampled composite words independently by ordinary odd trial division."""
import json,math,sys
from pathlib import Path

def ordinary_factor(n):
    for m in range(3,math.isqrt(n)+1,2):
        if n%m==0:return m
    return 0

def audit(data):
    rows=[]
    for f in data:
        J,w=f["J"],f["w"]
        word=int(f["hex"],16)
        seen=set()
        for p,r in f["seed"]:
            assert p>3 and p not in seen and ordinary_factor(p)==0
            assert 0<=r<p and (25+24*r)%p==0 and p<25+24*J
            seen.add(p)
        z=0
        for j in range(w):
            q=25+24*(J+j)
            have=(word>>j)&1
            d=ordinary_factor(q)
            assert have==bool(d),(J,j,q,d,have)
            z+=have
        assert z==f["composites"] and word.bit_count()==z
        rows.append(dict(J=J,width=w,checked_seeds=len(seen),marked_composites=z,
                         unmarked_prime_lanes=w-z))
    return rows

x=sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("fixture.json").read_text()
print(json.dumps(audit(json.loads(x))))
