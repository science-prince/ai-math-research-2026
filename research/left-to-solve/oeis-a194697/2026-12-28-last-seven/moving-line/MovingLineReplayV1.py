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


from collections import Counter,defaultdict
headKinds=defaultdict(set)
offs=defaultdict(set)
blocking=Counter()
holes=Counter()
miss={}
mcheck=0
for h in list(range(1,161))+[191,197,255,256,257,383,511,512,769,1024]:
    old=set(); visits=set()
    for n,births,live in half_trace(h):
        old|=births
        for p,q in births: visits.add(p); visits.add(q)
        for p,u in live:
            d=h+p[0]-p[1]
            D=2*d-n
            step=(p[0]-u[0],p[1]-u[1])
            assert d%2==(n//2)%2,(h,n,p,u,d)
            assert D>=0,(h,n,p,u,d)
            mcheck+=1
            if D<=12:
                headKinds[(n%4,D)].add(step)
                offs[(n%4,D)].add(p[0]-n)
            for v in (plus(p,s) for s in branches(*step)):
                if not restricted(v) or 2*(h+v[0]-v[1])>=n+1: continue
                e=edge(p,v); ko=opp(e)
                if v in visits: why='oldTarget'
                elif not clear(old,e): why='oldCrossing'
                elif e in old: why='oldEdge'
                else: why='requires simultaneous contact'
                blocking[(n%4,D,step,why)]+=1
        if h in [64,128,160]:
            md=n//2
            if 2<=md<h and n==2*md:
                bad=[]
                for d in [md-2,md]:
                    for x in range((d-1+1)//2,2*d+2):
                        p=(x,x-d+h)
                        if x+p[1]>=h-1 and p[0]<=p[1] and p[1]<=h+(p[0]+1)//2 and p not in visits:
                            bad.append((d,x))
                if bad: holes[h]+=1;miss[h]=bad[:5]
print('verified fresh heads',mcheck)
print('headKinds', {str(k):sorted(v) for k,v in sorted(headKinds.items()) if k[1]<=5})
print('low slack x offsets', {str(k):sorted(v) for k,v in sorted(offs.items()) if k[1]<=5})
print('blocking signature',list(sorted(blocking.items())))
print('uncertified coverage',[(k,holes[k],miss[k]) for k in holes])
