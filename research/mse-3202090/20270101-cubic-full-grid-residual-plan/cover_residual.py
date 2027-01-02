#!/usr/bin/env python3
"""Complete each external survey residual class by an exact, independently rechecked tail."""
import functools,json,math,sys,time
from pathlib import Path
D=2520

def primes(n):
    a=bytearray(b"\1")*(n+1)
    a[:2]=b"\0\0"
    for i in range(2,math.isqrt(n)+1):
        if a[i]: a[i*i:n+1:i]=bytes((n-i*i)//i+1)
    return [i for i in range(5,n+1) if a[i]]

def prime_factors(n):
    xs=[]
    for d in range(2,math.isqrt(n)+1):
        if d*d>n:break
        if n%d==0:
            xs.append(d)
            while n%d==0:n//=d
    if n>1:xs.append(n)
    return xs

@functools.lru_cache(None)
def image(l):
    return {(x*x*x-x)%l for x in range(l)}

def aux(q,mods):
    out=[]
    for l,ff in mods:
        a=q%l
        if not a:continue
        o=l-1
        for r in ff:
            while o%r==0 and pow(a,o//r,l)==1:o//=r
        h=o//math.gcd(D,o)
        out.append((l,a,h))
    return out

def find(e,g,b,aa,limit):
    for l,a,h in aa:
        lh=math.lcm(h,g)
        if lh//g>limit:continue
        v=pow(a,e+D*b,l)
        step=pow(a,D*g,l)
        H=image(l)
        for j in range(lh//g):
            if (v-a)%l in H:break
            v=v*step%l
        else:return (l,lh)
    return None

def verify(q,e,g,ws):
    assert len(ws)==g and 0<=e<D and e%6 in (2,4)
    for b,(l,h) in enumerate(ws):
        assert l>1 and h>0 and h%g==0 and pow(q,D*h,l)==1
        im=image(l)
        assert all((pow(q,e+D*(b+j*g),l)-q)%l not in im for j in range(h//g))

def main():
    t=time.perf_counter(); s=Path(sys.argv[1])
    qs={}
    for row in s.read_text().splitlines()[1:]:
        j,q,e=map(int,row.split("\t"))
        assert q==25+24*j
        qs.setdefault((j,q),[]).append(e)
    mods=[(p,prime_factors(p-1)) for p in primes(7000)]
    result=[];miss=[]
    for (j,q),rs in qs.items():
        assert len(rs)==len(set(rs))
        aa=aux(q,mods)
        for e in rs:
            ww=find(e,1,0,aa,30)
            if ww: g,ws=1,[ww]
            else:
                for g in [2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,28,30,35,36,42,45,54,60,64,72,84,105,120]:
                    ws=[]
                    for b in range(g):
                        w=find(e,g,b,aa,24)
                        if not w:break
                        ws.append(w)
                    if len(ws)==g:break
                else:
                    miss.append([j,q,e])
                    continue
            verify(q,e,g,ws)
            result.append(dict(j=j,q=q,e=e,g=g,ws=ws))
    assert len(result)+len(miss)==sum(len(v) for v in qs.values())
    Path(sys.argv[2]).write_text(json.dumps(dict(D=D,covered=result,missing=miss),separators=(",",":"))+"\n")
    import collections
    print(json.dumps(dict(q_lanes=len(qs),classes=len(result)+len(miss),covered=len(result),
        missing=len(miss),refinement=dict(collections.Counter(x["g"] for x in result)),
        branches=sum(x["g"] for x in result),max_auxiliary=max((l for a in result for l,_ in a["ws"]),default=0),
        seconds=time.perf_counter()-t),sort_keys=True))

if __name__=="__main__":main()
