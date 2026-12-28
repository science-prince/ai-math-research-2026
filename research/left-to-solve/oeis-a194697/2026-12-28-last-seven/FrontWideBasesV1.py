"""Literal replay of the finite oblique room of A194697 R1.H1.R1.H1.

Width need not be dyadic to define the room. This script tests a finite
range only. It does not prove the uniform stopping theorem.
"""
import argparse
import hashlib
import json

def edge(u,v):
    return (u,v) if u<=v else (v,u)

def opp(e):
    (x,y),(a,b)=e
    return edge((x,b),(a,y))

def clear(existing,e):
    (x,y),(a,b)=e
    return x==a or y==b or opp(e) not in existing

def plus(p,d):
    return (p[0]+d[0],p[1]+d[1])

def branches(dx,dy):
    if dx==0: return ((1,dy),(-1,dy))
    if dy==0: return ((dx,1),(dx,-1))
    return ((dx,0),(0,dy))

def pair(p,q):
    return {edge(p,q),edge(p[::-1],q[::-1])}

def replay(h):
    lip=lambda i:(i,h+(i+1)//2)
    wall=set()
    for i in range(2*h): wall.update(pair(lip(i),lip(i+1)))
    for i in range(h):
        p=(i,h-1-i)
        wall.update((edge(p,plus(p,(1,0))),edge(p,plus(p,(0,1)))))
    occ={p for e in wall for p in e}
    live=set()
    last=(0,())
    trace=[]
    exact=hashlib.sha256()
    def feed(row): exact.update((json.dumps(row,separators=(',',':'))+'\n').encode())
    feed([h,0,sorted(wall)])
    for n in range(2*h):
        raw={edge(p,plus(p,d)) for p,u in live for d in branches(p[0]-u[0],p[1]-u[1])}
        if 2<=n<2*h and n%2==0: raw|=pair(lip(n),plus(lip(n),(1,-1)))
        f={e for e in raw if e not in wall and clear(wall,e)}
        born={e for e in f if clear(f,e)}
        inc={}
        for p,q in born:
            inc.setdefault(p,set()).add(q)
            inc.setdefault(q,set()).add(p)
        live={(p,next(iter(us))) for p,us in inc.items() if p not in occ and len(us)==1}
        occ.update(inc)
        wall.update(born)
        trace.append((n+1,len(born),len(live)))
        feed([h,n+1,sorted(born),sorted(live)])
        if live: last=(n+1,tuple(sorted((2*h-p[0],2*h-p[1]) for p,_ in live)))
    assert not live,(h,live)
    return last,trace,len(wall),exact.hexdigest()

def check(minimum,maximum):
    templates={
      0:(5,((4,5),(5,4))),
      1:(4,((7,9),(9,7))),
      2:(5,((4,5),(5,4),(10,11),(11,10))),
      3:(4,((7,9),(9,7))),
    }
    sha=hashlib.sha256()
    aggregate={}
    set_digest=hashlib.sha256()
    for h in range(minimum,maximum+1):
        (t,p),trace,edges,digest=replay(h)
        set_digest.update((digest+'\n').encode())
        if h>=7:
            lag,expected=templates[h%4]
            assert t==2*h-lag and p==expected,(h,t,p)
        sha.update((json.dumps([h,t,p,trace,edges],separators=(',',':'))+'\n').encode())
        aggregate[h%4]=aggregate.get(h%4,0)+1
    return {'checked':[minimum,maximum],'widths':maximum-minimum+1,'clockChecks':sum(2*h for h in range(minimum,maximum+1)),'terminalNonempty':0,'templates':templates,'residueCounts':aggregate,'perClockDigest':sha.hexdigest(),'fullSetDigest':set_digest.hexdigest()}


def restricted(p):
    return p[0]<=p[1]

def half_trace(h):
    lip=lambda i:(i,h+(i+1)//2)
    S={edge(lip(i),lip(i+1)) for i in range(2*h)}
    for i in range(h):
        p=(i,h-1-i)
        for d in ((1,0),(0,1)):
            q=plus(p,d)
            if restricted(p) and restricted(q): S.add(edge(p,q))
    occ={p for e in S for p in e}
    live=set()
    yield (0,S.copy(),live)
    for n in range(2*h):
        raw={edge(p,plus(p,d)) for p,u in live for d in branches(p[0]-u[0],p[1]-u[1]) if restricted(plus(p,d))}
        if 2<=n<2*h and n%2==0:
            p=lip(n); q=plus(p,(1,-1))
            if restricted(q): raw.add(edge(p,q))
        f={e for e in raw if e not in S and clear(S,e)}
        born={e for e in f if clear(f,e)}
        inc={}
        for p,q in born:
            inc.setdefault(p,set()).add(q);inc.setdefault(q,set()).add(p)
        live={(p,next(iter(us))) for p,us in inc.items() if p[0]<p[1] and p not in occ and len(us)==1}
        occ.update(inc)
        S.update(born)
        yield (n+1,born,live)

def full_trace(h):
    lip=lambda i:(i,h+(i+1)//2)
    S=set()
    for i in range(2*h): S|=pair(lip(i),lip(i+1))
    for i in range(h):
        p=(i,h-1-i);S.update((edge(p,plus(p,(1,0))),edge(p,plus(p,(0,1)))))
    occ={p for e in S for p in e}
    live=set()
    yield (0,S.copy(),live)
    for n in range(2*h):
        raw={edge(p,plus(p,d)) for p,u in live for d in branches(p[0]-u[0],p[1]-u[1])}
        if 2<=n<2*h and n%2==0: raw|=pair(lip(n),plus(lip(n),(1,-1)))
        f={e for e in raw if e not in S and clear(S,e)}
        born={e for e in f if clear(f,e)}
        inc={}
        for p,q in born:
            inc.setdefault(p,set()).add(q);inc.setdefault(q,set()).add(p)
        live={(p,next(iter(us))) for p,us in inc.items() if p not in occ and len(us)==1}
        occ.update(inc)
        S.update(born)
        yield (n+1,born,live)

def half_check():
    sha=hashlib.sha256()
    clock_checks=0; birthsFull=0; birthsHalf=0; total_heads=0; widths=list(range(1,161))+[191,197,255,256,257,383,511,512]
    for h in widths:
        for left,ref in zip(half_trace(h),full_trace(h),strict=True):
            n,born,live=left
            assert n==ref[0]
            correct={e for e in ref[1] if all(restricted(p) for p in e)}
            assert born==correct,(h,n,'edges')
            correct_heads={(p,u) for p,u in ref[2] if p[0]<p[1]}
            assert live==correct_heads,(h,n,'heads')
            assert len(ref[2])==2*len(live),(h,n,'mirror')
            sha.update((json.dumps([h,n,sorted(born),sorted(live)],separators=(',',':'))+'\n').encode())
            clock_checks+=bool(n)
            birthsFull+=len(ref[1])
            birthsHalf+=len(born)
            total_heads+=len(live)
        assert not live
    print(json.dumps({'widths':widths,'clockChecks':clock_checks,'birthsFull':birthsFull,'birthsHalf':birthsHalf,'totalHalfHeads':total_heads,'halfDigest':sha.hexdigest()},separators=(',',':'),sort_keys=True))


K=24
L=50
def S(n):
    return 3*(n//2)+2*(n%2)

def inHead(n,p):
    return n-p[0]<=K and S(n)-sum(p)<=L

def inEdge(n,e):
    p,q=e
    return 2*n-p[0]-q[0]<=2*K+1 and 2*S(n)-sum(p)-sum(q)<=2*L+2

def wall(h,e):
    (x,y),(a,b)=e
    if x-y>h or a-b>h or (x-y==h and a-b==h): return False
    if x<0: return False
    if (a,b)==(x+1,(x+2)//2) and y==(x+1)//2: return True
    return y==-1-x and (a,b) in ((x+1,y),(x,y+1))

def band_step(h,n,existing,headSet,checks=None):
    def old(e): return e in existing or wall(h,e)
    def visited(p):
        x,y=p
        return any(old(edge(p,(x+i,y+j))) for i in range(-1,2) for j in range(-1,2) if i or j)
    F=set()
    def offer(p,q):
        if q[0]-q[1]>h: return
        e=edge(p,q)
        if inEdge(n+1,e): F.add(e)
    for p,u in headSet:
        if checks is not None:
            delta=2*(p[0]-p[1])-n
            assert delta>=0,(h,n,p,u)
        for d in branches(p[0]-u[0],p[1]-u[1]):
            q=plus(p,d)
            if checks is not None and q[0]-q[1]<=h and 2*(q[0]-q[1])<n+1:
                e=edge(p,q)
                if not visited(q) and not (all(x!=y for x,y in zip(p,q)) and old(opp(e))):
                    raise ValueError(('missing tracked blocker',h,n,p,u,q))
                checks[0]+=1
            offer(p,q)
    if 2<=n and n%2==0:
        m=n//2; p=(2*m,m); q=(2*m+1,m-1)
        if p[0]-p[1]<=h: offer(p,q)
    C={e for e in F if not old(e) and (e[0][0]==e[1][0] or e[0][1]==e[1][1] or not old(opp(e)))}
    new={e for e in C if clear(C,e)}
    inc={}
    for p,q in new:
        if inHead(n+1,p): inc.setdefault(p,set()).add(q)
        if inHead(n+1,q): inc.setdefault(q,set()).add(p)
    live={(p,next(iter(us))) for p,us in inc.items() if p[0]-p[1]<h and len(us)==1 and not visited(p)}
    return {e for e in existing if inEdge(n+1,e)}|new,live,new

def norm_state(m,es,hs):
    def rel(p): return (p[0]-2*m,p[1]-m)
    return frozenset((rel(p),rel(q)) for p,q in es),frozenset((rel(p),rel(q)) for p,q in hs)

def abs_state(m,state):
    def at(p): return (p[0]+2*m,p[1]+m)
    es,hs=state
    return set((at(p),at(q)) for p,q in es),set((at(p),at(q)) for p,q in hs)

def test_existing():
    widths=list(range(1,161))+[191,197,255,256,257,383,511,512]
    sha=hashlib.sha256(); nclocks=0; c=[0]
    for h in widths:
        E=set();F=set();R=set()
        def rel(p): return (p[0],p[1]-h)
        for n,es,live in half_trace(h):
            if n==0:
                for e in es:
                    assert wall(h,tuple(map(rel,e)))
                continue
            E,F,B=band_step(h,n-1,E,F,c)
            es0={tuple(map(rel,e)) for e in es}
            R={e for e in R|es0 if inEdge(n,e)}
            expected_live={tuple(map(rel,e)) for e in live if inHead(n,rel(e[0]))}
            assert E==R and F==expected_live and B=={e for e in es0 if inEdge(n,e)},(h,n,len(E),len(R),len(F),len(expected_live))
            sha.update((json.dumps([h,n,sorted(B),sorted(F)],separators=(',',':'))+'\n').encode())
            nclocks+=1
    return nclocks,c[0],sha.hexdigest()

def test_cycle():
    huge=100000
    seen={};hist={};E=set();F=set()
    c=[0]
    # Once m>=80, the fixed rear and the beginning of the roof are out of the band.
    for n in range(8192):
        if n%2==0 and n//2>=80:
            m=n//2; st=norm_state(m,E,F)
            hist[m]=st
            if st in seen:
                start=seen[st]; period=m-start
                results=[]
                for phase in range(period):
                    mr=start+phase+period*20
                    h=mr+L+8
                    E2,F2=abs_state(mr,hist[start+phase]);d=[0]
                    for t in range(2*mr,2*h):
                        E2,F2,_=band_step(h,t,E2,F2,d)
                    assert not F2,(h,'terminal')
                    results.append(d[0])
                return start,period,c[0],results
            seen[st]=m
        E,F,_=band_step(huge,n,E,F,c)
    raise RuntimeError('no period in range')

if __name__=='__main__':
    import time
    t=time.monotonic()
    sha=hashlib.sha256(); stats=[]; total=0
    for h in range(451,483):
        E=set();F=set();R=set();counts=[0]
        def rel(p): return p[0],p[1]-h
        for n,born,live in half_trace(h):
            if not n: continue
            E,F,NB=band_step(h,n-1,E,F,counts)
            emit={tuple(map(rel,e)) for e in born}
            expected_edges={e for e in emit if inEdge(n,e)}
            R={e for e in R|emit if inEdge(n,e)}
            heads={tuple(map(rel,e)) for e in live if inHead(n,rel(e[0]))}
            assert E==R and F==heads and NB==expected_edges,(h,n)
            sha.update((json.dumps([h,n,sorted(NB),sorted(F)],separators=(',',':'))+'\n').encode())
            total+=1
        assert not F,(h,'terminal')
        stats.append((h,counts[0],len(E),len(F)))
    print(json.dumps({'checked':[451,482],'clocks':total,'stats':stats,'digest':sha.hexdigest()},sort_keys=True,separators=(',',':')))
    print('WALL_S',round(time.monotonic()-t,6))
