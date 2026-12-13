"""Exact residue sieve and unbounded Python integer tails for the two A083514 branches."""
from pathlib import Path
from collections import Counter
import json,sys,time
import numpy as np

def hit(c):
    for j in range(1,500):
        if c%3 == 0: return j
        c += (c+2)//3
    raise ValueError(c)

def branch(r,d):
    hist=Counter(); records={}; leaves=0; bigs=0
    # y = g^(4+t)(81*i+3*r+1), following the first t decisions for i mod 3^t.
    # Each live node has one dead child and two live children in base 3.
    def walk(t,i,y):
        nonlocal leaves,bigs
        if t==d:
            leaves+=len(i);j=4+d
            while len(y):
                j+=1
                mask=(y%3==0)
                if mask.any():
                    hist[j]+=int(mask.sum()); records[j]=min(records.get(j,3**d),int(i[mask].min()))
                i=i[~mask];y=y[~mask]
                # Promote long tails before doing potentially overflowing arithmetic.
                big=y>6_000_000_000_000_000_000
                if big.any():
                    bigs+=int(big.sum())
                    for ii,yy in zip(i[big].tolist(),y[big].tolist()):
                        k=j+hit(yy+(yy+2)//3);hist[k]+=1;records[k]=min(records.get(k,3**d),ii)
                    i=i[~big];y=y[~big]
                y=y+(y+2)//3
            return
        m=4**(4+t);b=3**t
        digits=(1-y)%3
        # Subdivide once a batch reaches 65536 leaves; keep peak memory small.
        if len(i)<65536:
            z=np.concatenate([digits,(digits+1)%3]); zc=np.tile(y,2)+m*z
            walk(t+1,np.tile(i,2)+b*z,zc+(zc+2)//3)
        else:
            for z in (digits,(digits+1)%3):
                zc=y+m*z
                walk(t+1,i+b*z,zc+(zc+2)//3)
    for t in range(d):hist[t+5]=2**t*3**(d-t-1)
    a=3*r+1
    for j in range(4):
        assert a%3;a+=(a+2)//3
    walk(0,np.array([0],dtype=np.int64),np.array([a],dtype=np.int64))
    assert leaves==2**d and sum(hist.values())==3**d
    j=max(hist);idx=records[j]; n=27*idx+r
    assert hit(3*n+1)==j
    for k,ii in records.items():assert hit(81*ii+3*r+1)==k
    return dict(r=r,total=3**d,max_index=27*(3**d-1)+r,survivors=leaves,python_integer_tails=bigs,max_steps=j,first_record_n=n,histogram=dict(sorted(hist.items())))
if __name__=='__main__':
    for d in [13,26]:
        # For a lift at level t < 26 the new state is at most 3*4^(5+t), by g(c)+2 <= (4/3)(c+2).
        assert 3*4**(4+d)+2 < 2**63
        data=[]
        for r in [2,3]:
            s=time.monotonic();c=branch(r,d);data.append(c)
            print(d,r,c['max_steps'],c['first_record_n'],c['python_integer_tails'],round(time.monotonic()-s,2),flush=True)
            if d==13:
                e=json.loads(Path('experiments.json').read_bytes())['cohorts'][r-2]
                assert e['histogram']==json.loads(json.dumps(c['histogram'])) and e['first_record_n']==c['first_record_n']
        Path('sieve-'+str(d)+'.json').write_text(json.dumps(dict(depth=d,branches=data,total=2*3**d),indent=2)+'\n','utf8')
