from math import comb
from collections import Counter
import sys

def make_masks(D):
    em=sum(1<<k for k in range(0,2*D+1,2))
    return em,em^((1<<(2*D+1))-1)

def row_at(seq,t):
    h,tau,p=seq
    return h[t] if t<len(h) else h[tau+(t-tau)%p]

def least(h,T,P,mask=None):
    pattern=h[T:T+P]
    for q in powers(P):
        if mask is None:
            bad=any(x!=pattern[(i+q)%P] for i,x in enumerate(pattern))
        else:
            bad=any((x^pattern[(i+q)%P])&mask for i,x in enumerate(pattern))
        if not bad:
            break
    if mask is None:
        tau=next((i+1 for i in range(T-1,-1,-1) if h[i]!=h[i+q]),0)
    else:
        tau=next((i+1 for i in range(T-1,-1,-1) if (h[i]^h[i+q])&mask),0)
    return tau,q

def powers(P):
    q=1
    while q<=P:
        yield q
        q*=2

def affine_rows(D):
    em,om=make_masks(D)
    m=1<<D
    rows=([0],0,1),([m],0,1)
    profiles=[(0,1,0,1)]
    jumps=[]
    seen=1
    totals=Counter()
    for d in range(1,D+1):
        low,prev=rows
        start=max(low[1],prev[1])
        p=max(2,low[2],prev[2])
        v=0
        h=[v]
        f_live=(1<<(2*D+1))-1
        f_val=0
        for t in range(start+3*p):
            a,c=row_at(prev,t),row_at(low,t)
            lo,hi=(em,om) if ((t+1-d-D)&1)==0 else (om,em)
            e=(a>>1)&lo | (a<<1)&hi
            live=~(c&e)
            g=a^c^e
            if start<=t<start+p:
                f_live&=live
                f_val=(f_val&live)^g
            v=(v&live)^g
            h.append(v)
        assert h[start+p]==(h[start]&f_live)^f_val
        assert h[start+p]==h[start+3*p]
        mask=((1<<(2*d+1))-1)<<(D-d)
        # Support holds for every actual time computed, and thereafter by recurrence.
        assert all(x&~mask==0 for x in h)
        flip=mask&f_live&f_val
        reset=mask&~f_live
        assert (h[start+p]^h[start+2*p]) == flip
        totals['computations'] += start+3*p
        totals['reset'] += reset.bit_count()
        totals['flip'] += flip.bit_count()
        totals['id'] += (mask & f_live & ~f_val).bit_count()
        tau,target=least(h,start+p,2*p)
        ct,cp=least(h,start+p,2*p,m)
        profiles.append((tau,target,ct,cp))
        rows=prev,(h[:tau+target],tau,target)
        if target>seen:
            assert target==2*p
            jumps.append((d,target,[i-D for i in range(D-d,D+d+1) if flip>>i&1]))
            seen=target
    print("Affine row updates and monodromy types:",dict(totals),flush=True)
    return profiles,jumps

def literal_triangles(T,D):
    # Geometric implementation: neighbour +/- one of three coordinates.
    active={(0,0,0)}
    masks=[]
    increments=((1,0,0),(0,1,0),(0,0,1))
    def nbr(x):
        k=1-2*(sum(x)%2)
        return [tuple(v+k*w for v,w in zip(x,dx)) for dx in increments]
    for t in range(T+1):
        h=[0]*(D+1)
        for x,y,z in active:
            d=t-x+y
            assert 0<=d
            if d<=D:
                assert -d<=z<=d
                h[d]|=1<<(z+D)
        masks.append(tuple(h))
        if t==T:
            break
        counts=Counter(y for x in active for y in nbr(x))
        active ^= {y for y,n in counts.items() if n==1}
    return masks

def independent(D,profiles,witnesses):
    em,om=make_masks(D)
    T=max(x[0] for x in profiles)
    P=max(x[1] for x in profiles)
    m=1<<D
    out=[m]+[0]*D
    # Small geometry cross-check on the same coordinate convention.
    geom=literal_triangles(48,24)
    # Check support monodromy at several depths by saving complete strip states
    # at the first state and the predecessor, and at half/full-period shifts.
    keys={}
    def request(t,d,role):
        keys.setdefault(t,[]).append((d,role))
    for d in witnesses:
        td=max(x[0] for x in profiles[:d+1])
        pd=max(x[1] for x in profiles[:d+1])
        request(td,d,'start');request(td+pd,d,'end')
        if td>0:
            request(td-1,d,'before');request(td+pd-1,d,'late')
        if pd>2:
            request(td+pd//2,d,'half')
    states={}
    samples=[]
    pascal_matches=0
    for t in range(T+P+1):
        if t<len(geom):
            projection=tuple((x>>(D-24))&((1<<49)-1) for x in out[:25])
            assert projection==geom[t]
            for d,x in enumerate(projection):
                assert ((x>>(24+d))&1)==(comb((t+1)//2,d)&1)
                pascal_matches+=1
        for d,role in keys.get(t,[]):
            states[d,role]=tuple(out[:d+1])
        # A bit at position d records the slice cell at moving depth d.
        # Central predecessor and period data are all retained independently.
        samples.append(sum((bool(x&m)<<d) for d,x in enumerate(out)))
        if t==T+P:
            break
        nxt=[m]+[0]*D
        for d in range(1,D+1):
            a=out[d-1]
            b=out[d]
            c=out[d-2] if d>=2 else 0
            lo,hi=(em,om) if ((t+1-d-D)&1)==0 else (om,em)
            e=(a>>1)&lo | (a<<1)&hi
            one=(b&~(c|e))|(c&~(b|e))|(e&~(b|c))
            nxt[d]=a^one
        out=nxt
    for d in witnesses:
        assert states[d,'start']==states[d,'end']
        if (d,'before') in states:
            assert states[d,'before']!=states[d,'late']
        if (d,'half') in states:
            assert states[d,'start']!=states[d,'half']
    tail=samples[T:T+P]
    expected_pairs=[(x[2],x[3]) for x in profiles]
    unresolved=(1<<(D+1))-1
    counts={}
    for q in powers(P):
        diff=0
        for i,x in enumerate(tail):
            diff|=x^tail[(i+q)%P]
        block=unresolved&~diff
        remaining=block
        for t in range(T-1,-1,-1):
            bad=remaining&(samples[t]^samples[t+q])
            while bad:
                b=bad&-bad
                d=b.bit_length()-1
                assert expected_pairs[d]==(t+1,q)
                remaining^=b
                bad^=b
            if not remaining:
                break
        while remaining:
            b=remaining&-remaining
            d=b.bit_length()-1
            assert expected_pairs[d]==(0,q)
            remaining^=b
        counts[q]=block.bit_count()
        unresolved^=block
        if not unresolved:
            break
    assert not unresolved and counts[1]==1 and expected_pairs[0]==(0,1)
    # At least two output values in every non-front slice tail.
    assert all(q>1 for _,q in expected_pairs[1:])
    print("Independent full-strip generations, joint states with parity:",T+P+1,len(states),flush=True)
    print("Literal geometric/Pascal checks:",len(geom),pascal_matches,flush=True)
    print("Central least period histogram:",sorted(counts.items()),flush=True)
    print("Certified spatial nonperiod existence in 1..D:",D,flush=True)
    return T,P

D=1024
profiles,jumps=affine_rows(D)
cutoffs=[0,1,2,8,16,32,64,128,193,194,256,345,346,465,466,512,895,896,1024]
for d in cutoffs:
    prefix=profiles[:d+1]
    print("Depth, row tau/period, centre tau/period, prefix tau/period:",
          d,profiles[d],(max(x[0] for x in prefix),max(x[1] for x in prefix)),flush=True)
print("First strip-period increases and flipping coordinates:",jumps,flush=True)
T,P=independent(D,profiles,cutoffs)
assert (T,P)==(73723,8192)
assert max(x[2] for x in profiles)==4481 and max(x[3] for x in profiles)==2048
print("All exact comparisons passed.",flush=True)
