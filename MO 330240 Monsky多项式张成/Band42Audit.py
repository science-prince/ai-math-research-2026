"""Independently replay the six certificates via Lucas coefficients.
Use: python3 Band42Audit.py Band42Certificates.json
Pass '-' instead of a filename to read the JSON payload from stdin.
"""
import json,sys
from hashlib import sha256

raw=sys.stdin.buffer.read() if sys.argv[1]=="-" else open(sys.argv[1],"rb").read()
a=json.loads(raw)
assert (a["period"],a["maximum_row_offset"])==(8192,2729)
expected=[(42,694,2148),(298,667,2280),(554,391,1780),
          (4138,696,2148),(4394,681,2280),(4650,424,1780)]
assert list(map(int,a["residues"]))==[r for r,_,_ in expected]
for (r,num,J),S in zip(expected,a["residues"].values()):
    assert r%64==42 and r<8192 and len(S)==num and S==sorted(set(S))
    assert 0<=S[0] and S[-1]==J<=2729 and 3*J+2<8192
    for block in (0,1,17):
        d=r+8192*block
        for i in range(J+1):
            p=0
            for j in S:
                if j<i: continue
                bot=3*(j-i)+2
                top=d+2*j-i+2
                p^=int(top&bot==bot)
            assert p==int(i==0),(r,block,i)
print(json.dumps({"period":8192,"rows":expected,"coefficients":3*sum(j+1 for _,_,j in expected),
                  "certificate_sha256":sha256(raw).hexdigest()},separators=(",",":")))
