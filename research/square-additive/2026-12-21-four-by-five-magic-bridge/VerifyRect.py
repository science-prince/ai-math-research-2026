from pathlib import Path
from itertools import combinations
import os
src=Path(os.environ.get('RECT_VERIFY_SOURCE','../wider-1221-r16-squaregrid-stripes/verify.py'))
source = src.read_text().split('def check_witness')[0]
insert = """
            if (m,n,k)==(4,4,11):
                assert all(vanishes(B,tuple(int(j==i)-int(j==i+3) for j in range(dim))) for i in range(3))
                d=sum(r is not None for r in B)
                assert d in (3,4)
                if d==4:
                    assert vanishes(B,(1,0,-1,0,0,0))
            if (m,n,k)==(4,5,13):
                D=tuple(combinations(range(5),4))
                def lin(*args):
                    return tuple(sum(s*W[i][j] for i,s in args) for j in range(dim))
                subset=[p for p in D if all(vanishes(B,lin((5*i,1),(p[0],1),(p[i],-1))) for i in range(1,4))]
                rect=[q for q in D if vanishes(B,lin((q[0],1),(q[3],1),(q[1],-1),(q[2],-1)))]
                assert len(subset)==len(rect)==1 and sum(r is not None for r in B)==4
                models[case].add((subset[0],rect[0]))
"""
assert source.count('            terminals+=1\n')==1
source=source.replace('            terminals+=1\n','            terminals+=1\n'+insert)
source=source.replace('    def do(layout):','    def do(layout):\n        case=layout')
models={'ranks':set(),'frontier':set()}
exec(source)
assert problem(4,4,11)==(252,16)
assert problem(4,5,13)==(991,991)
D=tuple(combinations(range(5),4))
assert all(z=={(p,q) for p in D for q in D} for z in models.values())
for A,B,k in [
    ([0,1,10,11],[0,1,10,11],9),
    ([0,1,4,13],[0,1,4,13],10),
    ([0,1,3,4],[0,3,15,18],12),
    ([0,1,4,13],[0,1,4,13,14],13),
    ([0,1,4,13,23],[0,1,4,13,23],15)]:
    S={a+b for a in A for b in B}
    assert len(S)==k and not any(2*y-x in S and 3*y-2*x in S for x in S for y in S if x<y)
print('both traversals verify 4x4 gaps and all 25 (subset,rectangle) spaces for 4x5; five AP4-free integer witnesses passed')
