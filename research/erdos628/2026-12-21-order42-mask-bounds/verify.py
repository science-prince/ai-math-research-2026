#!/usr/bin/env python3
"""Complete arithmetic/order inventory and the t=3 shape certificates."""
import anchored as old
from collections import Counter

def top_shapes():
    # Recheck all surviving high-score (0,2,3) profiles, without fixing a
    # canonical permutation of the three labels.
    hist = Counter()
    n = 0
    for A,a,p,L in old.mask_multisets(4):
        for B,b,z,R in old.mask_multisets(6):
            if any(old.allowed_count(b,i)<4-i.bit_count()+int(k>=2) for i,k in a.items()):
                continue
            if any(old.allowed_count(a,j)<4-j.bit_count()+int(k>=2) for j,k in b.items()):
                continue
            F = sum(u*v for i,u in a.items() for j,v in b.items() if i&j)
            low = max(6,F+max(L,R))
            score = p+z-2*low
            if score<=0 or not any(1 for _ in old.internal_u_profiles(A,B)):
                continue
            # Every cross pair is allowed in the mask test. At score>0
            # the actual missing count is forced to be precisely 6.
            assert low==6 and F==0 and (p+z-1)//2==6
            assert len(a)==1 and len(b)==3 and score in (1,2)
            j=next(iter(a))
            assert j.bit_count()==1
            l,r=tuple(1<<i for i in range(3) if (1<<i)!=j)
            wide=b[l|r]
            if score==2:
                assert wide==4 and b[l]==b[r]==1
            else:
                assert wide==3 and sorted((b[l],b[r]))==[1,2]
            # In every shape a singleton group has more members than the
            # available 4-wide unused misses. Cross containment is forced.
            assert max(b[l],b[r])>4-wide
            hist[score]+=1
            n+=1
    assert hist=={1:6,2:3}
    print("All",n,"positive relaxed (0,2,3) profiles force a private containment:",
          dict(sorted(hist.items())))

def filter_records(rows, modifiers, no_zero_two=True):
    found=[]
    for ss,ts,left,base_caps,_ in rows:
        kinds=[(ss[i],ss[j],t) for (i,j),t in zip(old.PAIRS,ts)]
        if no_zero_two and any(s==0 and t==2 for s,h,t in kinds):
            continue
        score=sum(min(F,modifiers.get(k,F)) for k,F in zip(kinds,base_caps))
        if score>=0:
            found.append((ss,ts,left,score))
    return found

if __name__ == "__main__":
    top_shapes()
    c12,c22=old.cap_three(1,2),old.cap_three(2,2)
    assert c12[0]==1 and c22[0]==0
    print("Other t=3 caps:",c12,c22)
    t2_rows=list(old.inventories(41,min_t=2))
    assert len(t2_rows)==239
    base3={(0,2,3):2, (1,1,3):1, (1,2,3):1, (2,2,3):0}
    assert len(filter_records(t2_rows,base3))==101
    coarse4={(s,h,4):8 for s in range(3) for h in range(s,3)}
    assert len(filter_records(t2_rows,base3|coarse4))==19
    final4and5=coarse4 | {(0,1,4):6,(1,1,4):6,(0,1,5):15,(0,2,5):19,(1,1,5):15}
    check=filter_records(t2_rows,base3|final4and5|{(0,2,3):1})
    assert check==[
        ((0,1,1,2),(3,4,3,3,2,2),0,0),
        ((0,1,1,2),(4,3,3,3,2,2),0,0),
    ]
    print("order-41 counts:",239,101,19,len(check))
    print("When the last t=3 cap is loosened from 0 to 1:",check)
    assert not filter_records(t2_rows,base3|final4and5|{(0,2,3):0})
    print("Order 41 excluded in the single restricted parameter branch.")
