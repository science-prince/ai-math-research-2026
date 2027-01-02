"""Direct binary elimination versus coset/half-interval masks, no packing."""
from itertools import combinations
from math import gcd
from verify_circulants import S_of

def predicted(n):
    h=n//2
    ans={}
    for q in range(3,n+1,2):
        if n%q:continue
        t=q//2
        for a in range(1,q):
            if gcd(a,q)!=1:continue
            interval={(a*x)%q for x in range(1,1+t)}
            im={v:i for i,v in enumerate((x for x in range(1,1+q) if (a*x)%q==1))}
            inv=next(iter(im),None)
            assert inv is not None
            fixed=0; free=[];w=0
            for d in range(1,1+h):
                if d%q==0:free.append(d)
                elif d%q in interval:
                    fixed|=1<<(d-1)
                    if (inv*d)%q&1:w|=1<<(d-1)
                else:
                    if (-inv*d)%q&1:w|=1<<(d-1)
            for k in range(1<<len(free)):
                z=fixed|sum(1<<(x-1) for j,x in enumerate(free) if k>>j&1)
                assert z not in ans or ans[z]==(q,w)
                ans[z]=(q,w)
    return ans

for n in (3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33):
    P=predicted(n);h=n//2;count=0;odd=0;qhist={}
    for z in range(1<<h):
        basis={}; q,w=P.get(z,(0,0))
        for a,b in combinations(sorted(S_of(n,z)),2):
            r=0
            for x in (a,b,(b-a)%n):
                r^=1<<(min(x,n-x)-1)
            assert (w&r).bit_count()%2==0
            while r:
                j=r.bit_length()-1
                if j in basis:r^=basis[j]
                else:basis[j]=r;break
        assert h-len(basis)==(w!=0)==(q!=0)
        if q:
            qhist[q]=1+qhist.get(q,0)
            wt=w.bit_count()%2;odd+=wt
            assert wt==(q%8 in (3,5))
        count+=q>0
    print(n,1<<h,count,odd,sorted(qhist.items()),flush=True)
print('EXIT0 all coset predictions and direct equations match')
