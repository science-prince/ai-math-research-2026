#!/usr/bin/env python3
"""N87 reproducible LP witness proposal; not needed to verify shipped certificates."""
import base64
import json
import math
import sys
from pathlib import Path
import zlib
import audit_fractional_stability as audit

def main():
    inputs=Path(sys.argv[1]).read_text().splitlines()
    out=bytearray(b"N87FRAC1")
    largest=0; cases=0; cyclic=0
    for row in inputs:
        n,codes=json.loads(row)
        if n not in (6,7,8):continue
        for code in codes:
            E,beat,cyc,_,TT=audit.problem(n,code)
            if audit.balanced(n,beat,cyc):
                out.append(0); cyclic+=1
                continue
            # Already individually verified exact lower and upper objective bounds.
            x,y,z=audit.lp_exact(n,E,TT,dual=True)
            assert sum(x)<=n*n//3-1
            d=math.lcm(*(r.denominator for r in y+z))
            assert 0<d<=255
            out.append(d)
            out.extend(int(d*a) for a in y+z)
            largest=max(largest,d)
            cases+=1
    enc=base64.encodebytes(zlib.compress(out,9))
    Path(sys.argv[2]).write_bytes(enc)
    print("noncyclic",cases,"cyclic",cyclic,"maximum common denominator",largest,
          "binary bytes",len(out),"base64 bytes",len(enc))
if __name__=="__main__":main()
