#!/usr/bin/env python3
"""Independent literal-set replay of the synchronized offset-state obstruction."""
from hashlib import sha256
from struct import pack

def step(state,m):
    lower=set()
    result=[]
    born=[]
    for occupied in state:
        remain={d-1 for d in occupied if d>0}
        if 0 in occupied:
            born.append(0)
        else:
            a=m
            while (a-1 in remain) or (a in lower):
                a+=1
            lower.add(a)
            born.append(a)
            remain.add(a-1)
        result.append(frozenset(remain))
    return tuple(result),tuple(born)

def mask_state(masks):
    return tuple(frozenset(d for d in range(w.bit_length()) if (w>>d)&1) for w in masks)

def least(seq):
    p=len(seq)
    return next(d for d in range(1,p+1) if p%d==0 and all(seq[i]==seq[(i+d)%p] for i in range(p)))

def abstract():
    seed=mask_state((8,7,21,8,11,62,52,1))
    s=seed; broad=[]; bad=[]
    for j in range(336):
        assert all(len(w)%2==((j+1)%2) for w in s)
        assert all(max(w,default=0)<8 for w in s)
        s,out=step(s,4)
        assert all(v<=7+i for i,v in enumerate(out))
        broad.append(out)
        if any(v>7 for v in out): bad.append((j,out))
    assert s==seed and len(bad)==84 and bad[0]==(1,(4,0,5,6,0,0,7,8))
    periods=[least(list(row)) for row in zip(*broad)]
    assert periods==[8,8,2,12,12,84,84,336]
    assert periods[0] in (1,2,4,8) and 8%periods[1]==0 and 10%periods[2]==0
    assert 60%periods[3]==0 and 60%periods[4]==0
    print("abstract",periods,"defects",len(bad),"first",bad[0],"sha",sha256(bytes(v for r in broad for v in r)).hexdigest())

def final_patches():
    rows=[[16,3988138,"c883000000040b27"],[17,3988339,"100008032e25b3b"],[18,3988552,"af13764fffe8547975"]]
    for k,start,hexword in rows:
        m=4*k
        seed=mask_state([int(hexword,16)])
        s=seed; seen={}; out=[]
        j=0
        while s not in seen:
            seen[s]=j;s,obs=step(s,m);out.append(obs[0]);j+=1
        mu=seen[s]
        tail=out[mu:]
        p=least(tail)
        assert p==8*k and all(v in (0,m) for v in tail)
        assert all((tail[t]==0)!=(tail[(t+m)%p]==0) for t in range(p))
        print("shift witnesses",[(q,next(t for t in range(p) if tail[t]!=tail[(t+q)%p])) for q in (p//2,p//17) if k==17] if k==17 else [(q,next(t for t in range(p) if tail[t]!=tail[(t+q)%p])) for q in ([p//2,p//3] if k==18 else [p//2])]);
        print("actual first-row births",k,8*k-1,"anchor",start,"transient",mu,"least",p,
              "tailsha",sha256(b"".join(pack("<H",v) for v in tail)).hexdigest())

if __name__=="__main__":
    abstract()
    final_patches()
