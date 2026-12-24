
from functools import lru_cache
from collections import Counter
import json,sys
S=100_000
BUDGET=209_440
@lru_cache(None)
def angle(q,i,j):
    if i>j: return angle(q,j,i)
    if j-i>=2*q:return 0
    s2=S*S; w=720*s2**3; target=(i*i+j*j-4*q*q)*w; fac=2*i*j
    lo,hi=0,BUDGET+2
    while lo+1<hi:
        m=(lo+hi)//2; x=m*m
        if (w+x*(-360*s2*s2+x*(30*s2-x)))*fac>=target:lo=m
        else:hi=m
    return lo
def build(n,q,b,o,r):
    ct=Counter(); used=set(); worst=10**9; seq=[]
    spans=tuple((a,k,tuple((i,2*a+k-1-i) for i in range(a,a+(k+1)//2)))
          for k in range(n,1,-1) for a in range(n-k+1))
    def reject(l,h):
        for i in range(n):
            if l[i]>=h[i]:return ('E',i)
        for a,k,sp in spans:
            v=sum(angle(q,h[i],h[i]) if i==j else 2*min(angle(q,l[i],h[j]),angle(q,h[i],h[j])) for i,j in sp)
            if v>BUDGET:return ('A',a,k,v,sp)
    def box(l,h,i,m):
        return (l,tuple(min(x,m) if k<=i else x for k,x in enumerate(h))), (tuple(max(x,m) if k>=i else x for k,x in enumerate(l)),h)
    def rec(l,h,hint=None):
        nonlocal worst
        ct['nodes']+=1
        assert ct['nodes']<10000
        hit=hint if hint is not None else reject(l,h)
        if hit:
            if hit[0]=='E':
                ct['empty']+=1
                return list(hit)
            _,a,k,v,sp=hit
            for i,j in sp:
                if i==j:used.add((q,h[i],h[i],angle(q,h[i],h[i])))
                else:
                    used.add((q,l[i],h[j],angle(q,l[i],h[j])))
                    used.add((q,h[i],h[j],angle(q,h[i],h[j])))
            worst=min(worst,v-BUDGET)
            ct['angle']+=1
            return ['A',a,k]
        ii=sorted(range(n),key=lambda i:(l[i]-h[i],i))
        assert h[ii[0]]-l[ii[0]]>1,('survivor',l,h)
        for i in ii:
            if h[i]-l[i]<=1:continue
            m=l[i]+1
            fl,fr=box(l,h,i,m)
            z=reject(*fl)
            if z:return ['S',i,m,rec(*fl,z),rec(*fr)]
            m=h[i]-1
            fl,fr=box(l,h,i,m)
            z=reject(*fr)
            if z:return ['S',i,m,rec(*fl),rec(*fr,z)]
        i=ii[0];m=(l[i]+h[i])//2
        fl,fr=box(l,h,i,m)
        return ['S',i,m,rec(*fl),rec(*fr)]
    tree=rec((b,)+(o,)*(n-1),(r,)*n)
    return {'n':n,'q':q,'b':b,'o':o,'r':r,'counts':dict(ct),'min_slack':worst,'angles':sorted(used),'tree':tree}
cfgs=((9,20,40,40,102),(10,20,23,40,104))
if __name__=='__main__':
    res=[build(*cfg) for cfg in cfgs]
    if '--json' in sys.argv:print(json.dumps(res,separators=(',',':')))
    else:
        for rr in res:
            print([rr[x] for x in 'n q b o r counts min_slack'.split()], 'angle entries',len(rr['angles']))
