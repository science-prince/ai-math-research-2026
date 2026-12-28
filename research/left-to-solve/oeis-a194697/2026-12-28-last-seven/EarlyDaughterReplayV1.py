"""Finite cross-check of two clock-deficit families from the old axial chart.
Standard library alone. Tests full physical masks, never claims an all-width result."""
from hashlib import sha256
from collections import defaultdict
import json

def edge(p,q):
    return (p,q) if p<=q else (q,p)
def opp(e):
    (x,y),(a,b)=e
    return edge((x,b),(a,y))
def diag(e):
    return e[0][0]!=e[1][0] and e[0][1]!=e[1][1]
def lit_ed(h,slant):
    m=(lambda z:z[::-1]) if slant else (lambda z:(z[0],2*h-z[1]))
    lip=(lambda i:(i,h+(i+1)//2)) if slant else (lambda i:(i+1,i//2))
    rim={e for i in range(2*h) for p,q in [(lip(i),lip(i+1))] for e in (edge(p,q),edge(m(p),m(q)))}
    for i in range(h):
        if slant:
            p=(i,h-1-i); qs=((i+1,h-1-i),(i,h-i))
        else:
            p=(0,2*i+1); qs=((1,2*i),(1,2*i+2))
        rim.update(edge(p,q) for q in qs)
    return rim

def literal(h,c,slant,T):
    E=lit_ed(h,slant)
    occupied={p for e in E for p in e}
    heads={}
    yield 0,tuple(sorted(E)),()
    for t in range(1,T+1):
        raw=set()
        for (x,y),(a,b) in heads.items():
            u,v=x-a,y-b
            d=((u,0),(0,v)) if u and v else ((u,1),(u,-1)) if u else ((1,v),(-1,v))
            raw.update(edge((x,y),(x+i,y+j)) for i,j in d)
        if slant and 3<=t<=2*h and t%2:
            x,y=t-1,h+t//2
            for p,q in [((x,y),(x+1,y-1)),((y,x),(y-1,x+1))]:
                if sum(p)<c:raw.add(edge(p,q))
        if not slant and 4<=t<=2*h and not t%2:
            x,y=t-1,t//2-1
            for p,q in [((x,y),(x,y+1)),((x,2*h-y),(x,2*h-y-1))]:
                if sum(p)<c:raw.add(edge(p,q))
        D={e for e in raw if e not in E and (not diag(e) or opp(e) not in E)}
        A={e for e in D if not diag(e) or opp(e) not in D}
        near=defaultdict(set)
        for p,q in A:
            near[p].add(q);near[q].add(p)
        heads={p:next(iter(vs)) for p,vs in near.items() if sum(p)<c and p not in occupied and len(vs)==1}
        E.update(A);occupied.update(near)
        yield t,tuple(sorted(A)),tuple(sorted(heads.items()))

DIR=((1,0),(0,1),(1,1),(1,-1))
def mk(p,q):
    a,b=edge(p,q);v=(b[0]-a[0],b[1]-a[1])
    return sum((a[0],b[0])),sum((a[1],b[1])),DIR.index(v)
def ends(e):
    x,y,d=e; a,b=DIR[d]
    c=(x-a)//2; f=(y-b)//2
    return (c,f),(c+a,f+b)

def midpoints(h,c,slant,T):
    # Independent initialization by literal midpoint coordinates.
    E=set()
    for n in range(2*h):
        if slant:
            x,y=n,h+(n+1)//2; a,b=n+1,h+(n+2)//2
            E.update((mk((x,y),(a,b)),mk((y,x),(b,a))))
        else:
            x,y=n+1,n//2; a,b=n+2,(n+1)//2
            E.update((mk((x,y),(a,b)),mk((x,2*h-y),(a,2*h-b))))
    for n in range(h):
        if slant:
            E.update(((2*n+1,2*(h-n-1),0),(2*n,2*(h-n)-1,1)))
        else:
            E.update(((1,4*n+1,3),(1,4*n+3,2)))
    seen={p for e in E for p in ends(e)}
    active=[]
    yield 0,tuple(sorted(map(ends,E))),()
    for n in range(1,T+1):
        R=set()
        for x,y,a,b in active:
            for d,(u,v) in enumerate(DIR):
                for s in (1,-1):
                    p,q=s*u,s*v
                    if (not a and q==b and p) or (not b and p==a and q) or (a and b and (p,q) in ((a,0),(0,b))):
                        R.add((2*x+p,2*y+q,d))
        if slant:
            # The <= cap is on the source, not on the midpoint or target.
            if 3<=n<=2*h and n%2 and n-1+h+n//2<c:
                q,r=2*n-1,2*(h+n//2)-1
                R.update(((q,r,3),(r,q,3)))
        else:
            if 4<=n<=2*h and not n%2:
                x=n-1
                j=n//2-1
                if x+j<c:R.add((2*x,2*j+1,1))
                if x+2*h-j<c:R.add((2*x,4*h-2*j-1,1))
        D={e for e in R-E if e[2]<2 or (e[0],e[1],e[2]^1) not in E}
        A={e for e in D if e[2]<2 or (e[0],e[1],e[2]^1) not in D}
        grouped=defaultdict(list)
        for e in A:
            p,q=ends(e)
            grouped[p].append(q);grouped[q].append(p)
        directed=tuple(sorted((p,qs[0]) for p,qs in grouped.items() if p not in seen and sum(p)<c and len(qs)==1))
        active=[(x,y,x-a,y-b) for (x,y),(a,b) in directed]
        E.update(A);seen.update(grouped)
        yield n,tuple(sorted(map(ends,A))),directed

aggregate=sha256()
total=0
for isSlant in (False,True):
    for w in (2,4,8,16,32,64,128,256,512,1024):
        cap,first=(2*w-1,6*w-10) if isSlant else (w+4,10*w-6)
        T=first+1
        digest=sha256();last=(0,())
        for one,two in zip(literal(w,cap,isSlant,T),midpoints(w,cap,isSlant,T),strict=True):
            assert one==two,(isSlant,w,one,two)
            t,added,live=one
            if live:last=(t,live)
            digest.update((json.dumps(one,separators=(',',':'))+'\n').encode())
        assert last[0]<first,(isSlant,w,first,last)
        total+=T+1
        row=[isSlant,w,cap,first,T,last[0],len(last[1]),digest.hexdigest()]
        row=(json.dumps(row,separators=(',',':'))+'\n')
        print(row,end='',flush=True);aggregate.update(row.encode())
print("EXACT_DAUGHTER_TRACE",total,aggregate.hexdigest(),flush=True)
