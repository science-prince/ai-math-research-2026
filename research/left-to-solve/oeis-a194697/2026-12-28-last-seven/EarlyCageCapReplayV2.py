def edge(p,q):
    return (p,q) if p<=q else (q,p)
def opp(e):
    (x,y),(a,b)=e
    return edge((x,b),(a,y))
def axial(w,cap,tmax):
    m=lambda z:(z[0],2*w-z[1])
    L=lambda i:(i+1,i//2)
    both=lambda p,q:{edge(p,q),edge(m(p),m(q))}
    old=set()
    for i in range(2*w):
        old|=both(L(i),L(i+1))
    for i in range(w):
        p=(0,2*i+1)
        old.add(edge(p,(1,2*i)))
        old.add(edge(p,(1,2*i+2)))
    occ={p for e in old for p in e}
    live=set()
    hist={}
    for t in range(tmax):
        raw=set()
        for p,u in live:
            x,y=p;dx=x-u[0];dy=y-u[1]
            moves=((1,dy),(-1,dy)) if not dx else ((dx,1),(dx,-1)) if not dy else ((dx,0),(0,dy))
            raw|={edge(p,(x+a,y+b)) for a,b in moves}
        if 4<=t+1<=2*w and (t+1)%2==0:
            a=L(t-1);b=(a[0],a[1]+1)
            if a[0]+2*w-a[1]<cap:raw.add(edge(a,b))
            a,b=m(a),m(b)
            if a[0]+2*w-a[1]<cap:raw.add(edge(a,b))
        C={e for e in raw if e not in old and (e[0][0]==e[1][0] or e[0][1]==e[1][1] or opp(e) not in old)}
        born={e for e in C if e[0][0]==e[1][0] or e[0][1]==e[1][1] or opp(e) not in C}
        touch={}
        for a,b in born:
            touch.setdefault(a,set()).add(b);touch.setdefault(b,set()).add(a)
        live={(a,next(iter(us))) for a,us in touch.items() if a not in occ and len(us)==1 and a[0]+2*w-a[1]<cap}
        old|=born; occ.update(touch)
        if live: hist[t+1]=tuple(sorted(live))
    return hist

# Independent midpoint-based realization of the literal one-sided room.
import hashlib
import json
dirs=((1,0),(0,1),(1,1),(1,-1))
def key(p,q):
    x,y=p;a,b=q
    if q<p:x,y,a,b=a,b,x,y
    return (x+a,y+b,dirs.index((a-x,b-y)))
def ends(k):
    x,y,d=k;u,v=dirs[d];a=(x-u)//2;b=(y-v)//2
    return (a,b),(a+u,b+v)
def single(w,c,T):
    E={key((i+1,i//2),(i+2,(i+1)//2)) for i in range(2*w)}
    for i in range(w):
        a=(0,2*i+1)
        E.add(key(a,(1,2*i)))
        E.add(key(a,(1,2*i+2)))
    seen={x for k in E for x in ends(k)}
    tips={}
    for n in range(1,T+1):
        raw=set()
        for p,u in tips.items():
            a=p[0]-u[0];b=p[1]-u[1]
            for x,y in dirs:
                for sig in (1,-1):
                    c0,d0=x*sig,y*sig
                    if (a==0 and d0==b and abs(c0)==1) or (b==0 and c0==a and abs(d0)==1) or (a and b and (c0,d0) in ((a,0),(0,b))):
                        raw.add(key(p,(p[0]+c0,p[1]+d0)))
        if 4<=n<=2*w and n%2==0:
            a=(n-1,n//2-1)
            if sum(a)<c:raw.add(key(a,(a[0],a[1]+1)))
        free=raw-E
        free={k for k in free if k[2]<2 or (k[0],k[1],k[2]^1) not in E}
        added={k for k in free if k[2]<2 or (k[0],k[1],k[2]^1) not in free}
        incidence={}
        for k in added:
            a,b=ends(k)
            incidence.setdefault(a,[]).append(b)
            incidence.setdefault(b,[]).append(a)
        tips={p:ns[0] for p,ns in incidence.items() if p not in seen and len(ns)==1 and sum(p)<c}
        E|=added
        seen.update(incidence)
        yield n,tuple(sorted(tips.items()))

global_hash=hashlib.sha256()
for w in (2,4,8,16,24,32,48,64,128,256,512,1024):
    T=2*w+2
    upper=axial(w,w+1,T)
    last=0
    packet=()
    local=hashlib.sha256()
    for t,z in single(w,w+1,T):
        ref=tuple(sorted(((p[0],2*w-p[1]),(u[0],2*w-u[1])) for p,u in upper.get(t,())))
        assert z==ref,(w,t,z,ref)
        if z: last=t;packet=z
        local.update((json.dumps([t,z],separators=(',',':'))+'\n').encode())
    if (w & (w-1))==0 and w>=8:
        assert last<2*w-7,(w,last)
    if (w & (w-1))==0 and w>=16:
        assert last==w,(w,last)
    if w in (24,48):
        assert last>w,(w,last)
    row=json.dumps([w,T,last,len(packet),local.hexdigest()],separators=(',',':'))+'\n'
    print(row,end='',flush=True)
    global_hash.update(row.encode())
print('DYADIC_CAP_TAIL_DIGEST',global_hash.hexdigest(),flush=True)
