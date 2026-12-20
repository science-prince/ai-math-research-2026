#!/usr/bin/env python3
"""Exact order-40 inventory exclusion; Python 3.10+, standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

PAIRS = tuple(combinations(range(4), 2))
U_PAIRS = tuple(combinations(range(3), 2))

@lru_cache(None)
def old_pair_cap(s, h, t):
    """Existing R31 bounds; miss-count and private/bucket-degree relaxation."""
    if s + h + t == 4:
        return {(0, 0): 4, (0, 1): -2, (1, 1): -10}.get((s, h))
    q, r = 4+s, 4+h
    ans = None
    for m in range(4+s+h, min(q*r, q*(h+t), r*(s+t))+1):
        de = [(d, e) for d in range(q+1) for e in range(r+1)
              if d*e <= m and (not d*e or (d <= s+t and e <= h+t))
              and (not (s == h == 0 and m == 4) or not d*e or (d == e == 1))]
        if t == 0:
            P = 0
        elif t == 1:
            P = max([0] + [d+e for d, e in de if d>0 and e>0 and d+e>=5])
        elif t == 2:
            p0 = 2*max([0] + [d+e for d, e in de if d>0 and e>0 and d+e>=5])
            p1 = max([0] + [d+e+f+g for d, e in de for f, g in de
                            if d+e>=4 and f+g>=4 and d+f<=q and e+g<=r])
            P = max(p0, p1)
        else:
            P = t*max(d+e for d, e in de)
        ans = P-2*m if ans is None else max(ans, P-2*m)
    return ans

def inventories(n, min_t=0, new_caps=()):
    refined = dict(new_caps)
    for D in range(n-23):
        U = n-20-D
        for ss in combinations_with_replacement(range(D+1),4):
            if sum(ss) != D:
                continue
            options=[]
            for i,j in PAIRS:
                a,b=ss[i],ss[j]
                branch=[]
                for t in range(max(min_t, 4-a-b),U+1):
                    F=old_pair_cap(a,b,t)
                    if F is not None:
                        branch.append((t,min(F,refined.get((a,b,t),F))))
                options.append(branch)
            def visit(i,left,total,ts,caps):
                if i==6:
                    if total>=0:
                        yield ss,ts,left,caps,total
                    return
                for t,F in options[i]:
                    if t>left:
                        break
                    yield from visit(i+1,left-t,total+F,ts+(t,),caps+(F,))
            yield from visit(0,U,0,(),())

def internal_u_profiles(A, B):
    """Enumerate all internal edges on the three labeled vertices 0,1,2."""
    q, r = len(A), len(B)
    private_neigh = [sum(1<<j for j,m in enumerate(A+B) if m&(1<<k))
                     for k in range(3)]
    mask_A, mask_B = (1<<q)-1, ((1<<r)-1)<<q
    for edge_set in range(8):
        if edge_set == 7:  # triangle entirely in U
            continue
        neighbors = [0]*3
        for j,(u,v) in enumerate(U_PAIRS):
            if edge_set & (1<<j):
                if private_neigh[u]&private_neigh[v]:
                    break  # triangle with a private vertex
                neighbors[u] |= 1<<(q+r+v)
                neighbors[v] |= 1<<(q+r+u)
        else:
            N = [private_neigh[k] | neighbors[k] for k in range(3)]
            if any(x.bit_count()<5 for x in N):
                continue
            if any(i!=j and x&~y==0
                   for i,x in enumerate(N) for j,y in enumerate(N)):
                continue
            if any(neighbors[k]==0 and
                   (private_neigh[k]&mask_A==0 or private_neigh[k]&mask_B==0)
                   for k in range(3)):
                continue  # a pure U vertex without a U neighbor is dominated
            yield edge_set

def mask_multisets(count):
    # Each x has at least one U neighbor (otherwise dominated by its anchor);
    # all three would force cross degree zero, so exclude masks 0 and 7.
    for L in combinations_with_replacement(range(1,7),count):
        c = Counter(L)
        yield L,c,sum(x.bit_count() for x in L),sum(k for k in c.values() if k>=2)

def allowed_count(c, mask):
    return sum(k for z,k in c.items() if (z&mask)==0)

def cap_three(s,h):
    q,r=4+s,4+h
    hist=Counter()
    for A,a,p,extraA in mask_multisets(q):
        for B,b,z,extraB in mask_multisets(r):
            if any(allowed_count(b,i)<4-i.bit_count()+int(k>=2) for i,k in a.items()):
                continue
            if any(allowed_count(a,j)<4-j.bit_count()+int(k>=2) for j,k in b.items()):
                continue
            if not any(1 for _ in internal_u_profiles(A,B)):
                continue
            forced=sum(u*v for i,u in a.items() for j,v in b.items() if i&j)
            M=max(4+s+h,forced+max(extraA,extraB))
            hist[p+z-2*M]+=1
    assert hist
    return max(hist),dict(sorted(hist.items()))

if __name__=='__main__':
    old=list(inventories(40))
    assert len(old)==70
    filtered=list(inventories(40,min_t=2))
    assert len(filtered)==4
    print("Old order-40 records:",len(old),"; t >= 2 leaves:",len(filtered))
    g02=cap_three(0,2)
    g11=cap_three(1,1)
    assert g02==(2,{-5:12,-4:12,0:3,1:6,2:3})
    assert g11==(1,{-9:12,1:6})
    print("t=3 refined caps and exact relaxation histograms:",g02,g11)
    repl={ (0,2,3):g02[0],(1,1,3):g11[0] }
    for ss,ts,left,oldcaps,oldsum in filtered:
        caps=tuple(min(old,repl.get((ss[i],ss[j],t),old))
                   for (i,j),t,old in zip(PAIRS,ts,oldcaps))
        print("record",ss,ts,left,oldcaps,oldsum,"->",caps,sum(caps))
        assert sum(caps)<0
    assert not list(inventories(40,min_t=2,new_caps=repl.items()))
    print("Order 40 excluded in the single restricted parameter branch.")
