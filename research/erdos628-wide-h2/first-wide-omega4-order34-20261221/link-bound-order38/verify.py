from itertools import combinations, combinations_with_replacement
from functools import lru_cache
PAIRS = tuple(combinations(range(4), 2))

@lru_cache(None)
def score(s, h, t):
    q, r = 4+s, 4+h
    ans = None
    for m in range(4+s+h, min(q*r, q*(h+t), r*(s+t))+1):
        de = [(d,e) for d in range(q+1) for e in range(r+1)
              if d*e <= m and (not d*e or (d <= s+t and e <= h+t))
              and (not (s == h == 0 and m == 4) or not d*e or (d == e == 1))]
        if t == 0:
            P=0
        elif t == 1:
            P=max([0]+[d+e for d,e in de if d>0 and e>0 and d+e>=5])
        elif t == 2:
            p0=2*max([0]+[d+e for d,e in de if d>0 and e>0 and d+e>=5])
            p1=max([0]+[d+e+f+g for d,e in de for f,g in de
                       if d+e>=4 and f+g>=4 and d+f<=q and e+g<=r])
            P=max(p0,p1)
        else:
            P=t*max(d+e for d,e in de)
        ans=P-2*m if ans is None else max(ans,P-2*m)
    return ans

def lower(s,h):
    return max(0,4-s-h)

def survivors(n):
    for D in range(n-23):
        U=n-20-D
        for slacks in combinations_with_replacement(range(D+1),4):
            if sum(slacks)!=D:continue
            pairs=[(slacks[i],slacks[j]) for i,j in PAIRS]
            options=[[(t,F) for t in range(lower(s,h),U+1)
                      if (F:=score(s,h,t)) is not None] for s,h in pairs]
            def visit(i,left,total,counts):
                if i==6:
                    if total>=0: yield slacks,counts,left,total
                else:
                    for t,F in options[i]:
                        if t>left:break
                        yield from visit(i+1,left-t,total+F,counts+(t,))
            yield from visit(0,U,0,())

def priced(n=37):
    out=[]
    for D in range(n-23):
        vals=[]
        for ss in combinations_with_replacement(range(D+1),4):
            if sum(ss)!=D: continue
            ps=[(ss[i],ss[j]) for i,j in PAIRS]
            E=n-20-D-sum(lower(*p) for p in ps)
            if E<0: continue
            best = []
            for p in ps:
                lo=lower(*p)
                best.append(max([-1000000]+[w-8*e for e in range(E+1)
                    if (w:=score(*p,lo+e)) is not None]))
            vals.append(8*E+sum(best))
        out.append(max(vals,default=None))
    return out

if __name__ == '__main__':
    for n in range(24,39):
        count=sum(1 for _ in survivors(n))
        assert count==(54 if n==38 else 0)
        print(n,count)
    B=priced()
    assert B==[None]*4+[-2,-4,-8,-12,-13,-20,-28,-30,-35,-46]
    print('Uniform price 8 maxima at order 37:',B)
