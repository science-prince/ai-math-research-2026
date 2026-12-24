import collections
import functools
import itertools
from functools import cache

def branch_choice(nodes,U):
    best=None; bn=0; bd=1; bt=None
    for i,nb in nodes.items():
        n=len(nb);d=U[i].bit_count()-1; t=(-d,i)
        if best is None or n*bd>bn*d or (n*bd==bn*d and t>bt):
            best,bn,bd,bt=i,n,d,t
    assert best is not None
    return best

def rotation_data(n):
    N=1<<n; M=N-1
    rot=lambda x: ((x<<1)&M)|(x>>(n-1))
    necklaces=[]; cid=[-1]*N; ends=[]
    for x in range(N):
        if cid[x]>=0: continue
        p=[]; v=x
        while not p or v!=x:
            cid[v]=len(necklaces); p.append(v); v=rot(v)
        necklaces.append(p)
        h=len(p); assert h%2 and n%h==0
    return necklaces,cid,rot
def odd_count(n,defect,sym=False,stats=False):
    N=1<<n; M=N-1; alt=sum(1<<i for i in range(0,n,2))
    necklaces,cid,rot=rotation_data(n); allow=[0]*N; sizes=[]
    for j,p in enumerate(necklaces):
        h=len(p)
        if j==defect:
            if h==1: sets=[()]
            else: sets=[ss for ss in itertools.combinations(range(h),h//2-1)
                         if all((i+1)%h not in ss for i in ss)]
        elif h==1: sets=[(0,)]
        else: sets=[tuple((g+i)%h for i in range(2,h,2)) for g in range(h)]
        for g,s in enumerate(sets):
            for i in s: allow[p[i]] |= 1<<g
        sizes.append(len(sets))
    U=[(1<<s)-1 for s in sizes]; C={}; k=len(U)
    if sym:
        U[cid[alt]] &= allow[alt]
        U[cid[alt^M]] &= ~allow[alt^M]
    def forbid(x,y,p,q):
        if not p or not q: return
        i,j=cid[x],cid[y]
        if i==j:
            U[i]&=~(p&q); return
        for a,b,r,s in ((i,j,p,q),(j,i,q,p)):
            mat=C.setdefault((a,b),[(1<<sizes[b])-1]*sizes[a])
            while r:
                t=r&-r; r-=t
                mat[t.bit_length()-1]&=~s
    for x in range(N):
        y=rot(x)^1
        if x!=y: forbid(x,y,allow[x],allow[y])
    if sym:
        for x in range(N//2):
            y=x^M
            p,q=allow[x],allow[y]; cp=((1<<sizes[cid[x]])-1)^p; cq=((1<<sizes[cid[y]])-1)^q
            if x in (alt,alt^M):forbid(x,y,p,q);forbid(x,y,cp,cq)
            else: forbid(x,y,p,cq);forbid(x,y,cp,q)
    adj=[{} for _ in U]
    for (i,j),mat in C.items():adj[i][j]=tuple(mat)
    def propagate(U,queue):
        while queue:
            i=queue.pop(); cur=U[i]
            if not cur:return False
            for j,A in adj[i].items():
                ov=U[j]
                if ov==0:return False
                allowed=0
                x=cur
                while x:
                    b=x&-x
                    allowed |= A[b.bit_length()-1]
                    if ov&allowed==ov: break
                    x-=b
                nv=ov&allowed
                if nv!=ov:
                    if not nv:return False
                    U[j]=nv;queue.append(j)
        return True
    # Forward checking with optional graph component decomposition.
    @functools.lru_cache(maxsize=200000)
    def full(i,j,di,dj):
        ms=adj[i][j]
        while di:
            x=di&-di;di-=x
            if ms[x.bit_length()-1]&dj != dj:return False
        return True
    @functools.lru_cache(maxsize=200000)
    def ct(key):
        if not key:return 1
        if len(key)==1:return key[0][1].bit_count()
        U=[0]*k
        for i,d in key:U[i]=d
        ok={i:[] for i,d in key}
        for i,di in key:
            for j in adj[i]:
                if j>i and U[j] and not full(i,j,di,U[j]):
                    ok[i].append(j);ok[j].append(i)
        seen=set(); comps=[]
        for i,di in key:
            if i in seen:continue
            queue=[i];seen.add(i);comp=[]
            while queue:
                j=queue.pop();comp.append((j,U[j]))
                for l in ok[j]:
                    if l not in seen:seen.add(l);queue.append(l)
            comps.append(tuple(sorted(comp)))
        if len(comps)>1:
            out=1
            for sub in comps: out*=ct(sub)
            return out
        branch=branch_choice(ok,U)
        p=U[branch];out=0
        while p:
            v=p&-p;p-=v
            V=U.copy(); V[branch]=v; queue=[branch]
            feasible=True
            while queue and feasible:
                i=queue.pop(); cur=V[i]
                for j in ok[i]:
                    ov=V[j]; allowed=0; x=cur; Aij=adj[i][j]
                    while x:
                        bit=x&-x; x-=bit
                        allowed |= Aij[bit.bit_length()-1]
                        if ov&allowed==ov: break
                    nv=ov&allowed
                    if nv!=ov:
                        if not nv:feasible=False;break
                        V[j]=nv;queue.append(j)
            if feasible:out+=ct(tuple((i,V[i]) for i,d in key if V[i]&(V[i]-1)))
        return out
    def count(U,active):
        return ct(tuple((i,d) for i,d in enumerate(U) if d&(d-1)))
    if not propagate(U,list(range(k))):return 0
    v=count(U,list(range(k)))
    return v

def calc(n,sym=False):
    necklaces,cid,rot=rotation_data(n)
    alt=sum(1<<i for i in range(0,n,2)); M=(1<<n)-1
    defects=[cid[alt^M]] if sym else [0]+[cid[sum(2<<(2*i) for i in range(j))] for j in range(1,n//2+1)]
    c=collections.Counter()
    for i in defects:
        v=odd_count(n,i,sym)
        if v:c[necklaces[i][0]]=v if sym else 2*v
    return c

def necklaces(n):
    def rot(s):return s[1:]+s[:1]
    todo={format(x,f'0{n}b') for x in range(1<<n)}
    cs=[]; lookup={}
    while todo:
        s=min(todo)
        orb=[s]; x=rot(s)
        while x!=s:
            orb.append(x);x=rot(x)
        for w in orb:lookup[w]=len(cs);todo.remove(w)
        cs.append(orb)
    return cs,lookup
def flip(s):return ''.join('1' if x=='0' else '0' for x in s)
def deriv(s):return int(''.join(str(int(a!=b)) for a,b in zip(s,s[1:])),2)
def base_adjacency(n):
    M=(1<<n)-1; graph=[set() for _ in range(1<<n)]
    # Build from all prefixes and suffixes of words of length n+1.
    for w in range(1<<(n+1)):
        a,b=w>>1,w&M
        if a!=b:graph[a].add(b);graph[b].add(a)
    return graph
def direct_domains(n,even,d,cs,lookup):
    domains=[]; alt=('10'*(n//2))+'1'
    for i,orb in enumerate(cs):
        if even:
            j=lookup[flip(orb[0])]
            if i>j:continue
            if alt in cs[j]:orb=cs[j]
        h=len(orb)
        cap=1 if h==1 else h//2
        choose=cap-(i==d and not even)
        # Independent choices of a cyclic word, not generated by gap indexing.
        rs=[]
        for sel in itertools.combinations(range(h),choose):
            if h>1 and any((a+1)%h in sel for a in sel):continue
            if even and alt in orb and orb.index(alt) not in sel:continue
            rs.append(sum(1<<a for a in sel))
        vv=[deriv(s) if even else int(s,2) for s in orb]
        domains.append((vv,rs))
    return domains
def exact_direct(gs,domains):
    K=len(domains)
    owner={x:(i,k) for i,(vv,rr) in enumerate(domains) for k,x in enumerate(vv)}
    assert len(owner)==len(gs)
    positions=[vv for vv,_ in domains]
    opts=[]
    for i,(vv,rs) in enumerate(domains):
        keep=[s for s in rs if all(
            not(s>>a&1 and s>>owner[y][1]&1)
            for a,x in enumerate(vv) for y in gs[x] if owner[y][0]==i)]
        if not keep:return 0
        opts.append(keep)
    membership=[[sum(1<<j for j,s in enumerate(opts[i]) if s>>a&1) for a in range(len(vv))]
                for i,vv in enumerate(positions)]
    @functools.lru_cache(maxsize=200000)
    def state(i,s):
        possible=0; forced=(1<<len(positions[i]))-1
        while s:
            b=s&-s;s-=b
            pattern=opts[i][b.bit_length()-1]
            possible|=pattern;forced&=pattern
        return possible,forced
    earr=[]
    for vs in positions:
        ed=[]
        for x in vs:
            ei=set()
            for y in gs[x]:
                j,b=owner[y]; ei.add((j,b,membership[j][b]))
            ed.append(tuple(sorted(ei)))
        earr.append(ed)
    U=[(1<<len(rs))-1 for rs in opts]
    def filter_forced(U,q):
        while q:
            i=q.pop()
            if not U[i]:return False
            p,f=state(i,U[i])
            while f:
                bit=f&-f;f-=bit
                for j,b,a in earr[i][bit.bit_length()-1]:
                    if j==i or not U[j]:continue
                    s=U[j]&~a
                    if s!=U[j]:
                        if not s:return False
                        U[j]=s;q.append(j)
        return True
    if not filter_forced(U,list(range(K))):return 0
    @functools.lru_cache(maxsize=200000)
    def count(key):
        if not key:return 1
        if len(key)==1:return key[0][1].bit_count()
        U=[0]*K; O=[0]*K
        for i,s in key:
            U[i]=s
            p,f=state(i,s);O[i]=p^f
        ok={i:set() for i,s in key}
        pref={}
        for i,s in key:
            mask=O[i]
            while mask:
                bit=mask&-mask;mask-=bit;a=bit.bit_length()-1
                nb=[(j,b,bm) for j,b,bm in earr[i][a] if j!=i and O[j]>>b&1]
                for j,b,bm in nb:ok[i].add(j)
                pref[i,a]=len(nb)
        seen=set(); pieces=[]
        for i,s in key:
            if i in seen:continue
            queue=[i];seen.add(i);comp=[]
            while queue:
                j=queue.pop();comp.append((j,U[j]))
                for h in ok[j]:
                    if h not in seen:queue.append(h);seen.add(h)
            pieces.append(tuple(sorted(comp)))
        if len(pieces)>1:
            v=1
            for piece in pieces:v*=count(piece)
            return v
        i=branch_choice(ok,U)
        d=U[i]
        is_opt=[a for a in range(len(positions[i])) if O[i]>>a&1]
        a=max(is_opt,key=lambda a:(pref[i,a],min((d&membership[i][a]).bit_count(),(d&~membership[i][a]).bit_count()),a))
        v=0
        for ds in (d&membership[i][a],d&~membership[i][a]):
            V=U.copy();V[i]=ds
            if filter_forced(V,[i]):v+=count(tuple((i,V[i]) for i,s in key if V[i]&(V[i]-1)))
        return v
    c=count(tuple((i,s) for i,s in enumerate(U) if s&(s-1)))
    return c
def direct_table(n,even):
    cs,lookup=necklaces(n)
    gs=base_adjacency(n-1 if even else n)
    if even: return exact_direct(gs,direct_domains(n,True,-1,cs,lookup))
    if n>7:
        ds=[0]+[lookup['0'*(n-2*j)+'10'*j] for j in range(1,n//2+1)]
    else:ds=range(len(cs))
    D={}
    for d in ds:
        z=exact_direct(gs,direct_domains(n,False,d,cs,lookup))
        if z:D[int(cs[d][0],2)]=z
    return D

def direct_max(n):
    N=1<<n;gn=[0]*N
    if n:
        for w in range(1<<(n+1)):
            a,b=w>>1,w&(N-1)
            if a!=b: gn[a]|=1<<b;gn[b]|=1<<a
    @cache
    def rec(mask):
        if mask==0:return (0,1)
        bit=mask&-mask;seen=0;todo=bit
        while todo:
            b=todo&-todo;todo-=b;seen|=b
            todo|=gn[b.bit_length()-1]&mask&~seen
        if seen!=mask:
            a,x=rec(seen);b,y=rec(mask^seen)
            return a+b,x*y
        v=max((i for i in range(N) if mask>>i&1),key=lambda i:(gn[i]&mask).bit_count())
        a,x=rec(mask^(1<<v));b,y=rec(mask&~((1<<v)|gn[v]));b+=1
        return (a,x) if a>b else (b,y) if b>a else (a,x+y)
    a,c=rec((1<<N)-1)
    return a,c,rec.cache_info().currsize


def main():
    # Route C: deletion/inclusion does not use the known alpha formula.
    expected=[1,2,1,6,2,44,8,5160,4096,119677352368,157856825344]
    small=[direct_max(n) for n in range(7)]
    assert [x[1] for x in small]==expected[:7]
    print("Direct include/exclude orders 0..6 (max size, count, memo states):",small,flush=True)
    found=[1,2]
    for n in (3,5,7,9,11):
        ev=sum(calc(n,True).values())
        ev2=direct_table(n,True)
        assert ev==ev2==expected[n-1]
        found.append(ev)
        print("Even lift and direct base quotient",n-1,ev,flush=True)
        if n<=9:
            by=calc(n,False)
            second=direct_table(n,False)
            if n<=7:
                # Direct arbitrary necklaces and all defect scenarios.
                M=(1<<n)-1; cs,cid,_=rotation_data(n)
                assert all(z==second[min(cs[cid[x^M]])] for x,z in second.items())
                assert sum(second.values())==sum(by.values())
                assert dict(by)=={x:2*second[x] for x in by}
            else:
                assert dict(by)=={x:2*z for x,z in second.items()}
            found.append(sum(by.values()))
            assert found[-1]==expected[n]
            print("Odd full count and defect-pair subtotals",n,found[-1],dict(sorted(by.items())),flush=True)
    assert found==expected
    print("A333078 labelled counts, orders 0..10:",found)
    print("Both orbit-CSP and direct-word replays agree; no symmetry quotient.")
if __name__=='__main__':main()
