"""Exact finite sanity checks; these supplement, and do not replace, Lean."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
import random
import sys

assert Path(sys.executable).resolve() == Path('D:/Anaconda3/envs/selfcontrol/python.exe').resolve()
for n in range(7, 100001):
    k=n//3
    assert k>0 and 2*(k+1)<n and 3*n<=12*k
grid=[(F(x,10),F(y,10)) for x in range(-10,11) for y in range(-10,11) if x*x+y*y<=100]
rng=random.Random(20261129)
checked=0
for n in (7,8,9,10,11,12,17,31,64,100):
    for _ in range(32):
        points=rng.sample(grid,n)
        k=n//3
        bins=defaultdict(list)
        for point in points:
            j=(point[0]+1)*k//2
            assert 0<=j<=k
            bins[j].append(point)
        bucket=next(v for v in bins.values() if len(v)>=3)
        (x1,y1),(x2,y2),(x3,y3)=bucket[:3]
        area=abs((x2-x1)*(y3-y1)-(x3-x1)*(y2-y1))/2
        cyclic=(x2-x1)*y3+(x1-x3)*y2+(x3-x2)*y1
        assert area==abs(cyclic)/2
        assert max(x1,x2,x3)-min(x1,x2,x3)<=F(2,k)
        assert area<=F(3,k)<=F(12,n)
        checked+=1
record=dict(scope='supplementary exact-rational finite checks, not a theorem proof',
            integer_parameters='all n=7..100000',rational_configurations=checked,
            seed=20261129,result='passed')
Path(__file__).with_name('numeric-sanity.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
print(json.dumps(record,indent=2))
