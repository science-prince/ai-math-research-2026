from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import isqrt, prod, comb

C = lambda n: n*(n-1)//2
ODD = {3:24,5:14,7:10,11:7,13:6,17:4,19:4,23:3,29:2,31:2,37:2,43:1,47:1}
POSITIVE_WITNESSES = {
    3: ([0]*5, [1]*5),
    5: ([0,0,3,3,3], [1]*5),
    7: ([0,0,1,1,1], [0,0,1,1,1]),
    11:([0,3,3,4,4],[0,0,1,1,1]),
    13:([0,9,9,11,11],[1,1,3,3,3]),
    17:([0,1,1,8,8],[0,1,1,8,8]),
    19:([0,5,5,16,16],[0,1,1,4,4]),
    23:([0,2,8,12,12],[0,1,1,4,4]),
    29:([0,5,6,23,24],[0,1,1,28,28]),
    31:([0,1,7,9,18],[0,1,1,7,7]),
    37:([0,9,25,27,33],[0,1,1,3,3]),
    43:([0,14,16,35,40],[0,1,9,24,24]),
    47:([0,2,3,17,24],[0,1,4,25,25]),
}

def val(x,p):
    assert x
    r=0
    while x%p==0:
        x//=p
        r+=1
    return r

def U(p,n):
    return sum((n-d)*val(d,p) for d in range(1,n))

def qr(p): return sorted({x*x%p for x in range(p)})

def valuations(A,B,p):
    return tuple(sum(val(b-a,p) for a,b in combinations(side,2)) for side in (A,B))

def scan_dp(p):
    Q=qr(p); qset=set(Q)
    near={b:sum(1<<((r-b)%p) for r in Q) for b in Q}
    best=2**20
    checked=0
    for Bs in combinations_with_replacement(Q,4):
        ns=Counter((1,)+Bs)
        checked+=1
        base=sum(C(k)+U(p,k) for k in ns.values())
        if base>=best: continue
        mask=(1<<p)-1
        for b in ns: mask&=near[b]
        D=[0]+[2**20]*5
        for a in range(p):
            if not (mask>>a)&1: continue
            n=ns.get((-a)%p,0)
            def cost(m):
                if m==0: return 0 if a else 2**20
                if not n: return C(m)+U(p,m)
                return 2*C(m)+C(n)-U(p,n)
            D=[min(D[i-m]+cost(m) for m in range(i+1)) for i in range(6)]
        best=min(best,base+D[5])
    assert checked==comb(len(Q)+3,4)
    return best,checked

def mixtures(total,k):
    if k==1:
        if total>0: yield (total,)
    else:
        for m in range(1,total-k+2):
            yield from ((m,)+tail for tail in mixtures(total-m,k-1))

def scan_cut(p,bound):
    Q=qr(p); qset=set(Q)
    seen=prefixes=0
    for k in range(1,6):
        for B in combinations(Q,k):
            if B==(0,): continue
            allowed=tuple(a for a in range(p) if all((a+b)%p in qset for b in B))
            assert allowed[0]==0
            for multiplicities in mixtures(5,k):
                seen+=1
                ns=dict(zip(B,multiplicities))
                bb=sum(C(n)+U(p,n) for n in multiplicities)
                if bb>=bound: continue
                current=[0]*p
                def visit(j,length,score):
                    nonlocal prefixes
                    prefixes+=1
                    if score>=bound: return
                    if length==5:
                        raise AssertionError((p,B,multiplicities,current,score,bound))
                    for i in range(j,len(allowed)):
                        a=allowed[i]; k0=current[a]; n=ns.get((-a)%p,0)
                        if n:
                            incr=2*k0+(C(n)-U(p,n) if k0==0 else 0)
                        else:
                            incr=k0+U(p,k0+1)-U(p,k0)
                        current[a]+=1
                        visit(i,length+1,score+incr)
                        current[a]-=1
                n=ns.get(0,0)
                current[0]=1
                visit(0,1,bb+(C(n)-U(p,n) if n else 0))
    assert seen==comb(len(Q)+4,5)-1
    return seen,prefixes

def zero_witness(p):
    Q=qr(p)
    for B in combinations(Q,5):
        A=tuple(a for a in range(p) if all((a+b)%p in Q for b in B))
        if len(A)>=5:
            return A[:5],B
    raise AssertionError(p)

def lift(A,B,p):
    A=Counter(A);B=Counter(B); left=[];right=[]
    for a,m in sorted(A.items()):
        b=(-a)%p
        if b not in B:
            left.extend(a+p*i for i in range(m))
            continue
        n=B[b]
        if p==7 and (m,n)==(2,2): xs,ys=[0,1],[0,1]
        elif p==11 and (m,n)==(1,2): xs,ys=[0],[1,3]
        else:
            assert (m,n)==(1,1)
            xs,ys=[0],[0]
        left.extend(a+p*p*i for i in xs)
        right.extend(-a+p*p*i for i in ys)
    for b,n in sorted(B.items()):
        if (-b)%p not in A:
            right.extend(b+p*i for i in range(n))
    return left,right

def real_local_square(x,p):
    if not x: return True
    v=val(x,p)
    q=x//(p**v)
    return v%2==0 and (q%8==1 if p==2 else (q%p in qr(p)))

def certified_witness(A,B,p,target):
    assert len(set(A))==len(set(B))==5
    assert any((a+b)%p!=0 for a in A for b in B)
    assert all(real_local_square(a+b,p) for a in A for b in B)
    vals=valuations(A,B,p)
    assert sum(vals)==target
    return vals

def trie2(K=9):
    q=1<<K
    Q=qr(q)
    inf=10**6
    def rev(a): return int(format(a,f'0{K}b')[::-1],2)
    masks={b:sum(1<<rev((r-b)%q) for r in Q) for b in Q}
    gap={b:{c:(val(b-c,2) if b!=c else K) for c in Q} for b in Q}
    @lru_cache(None)
    def dp(mask,k,anchor):
        if not mask: return (inf if anchor else 0,)+(inf,)*5
        if not k:
            return (inf if anchor else 0,)+tuple(U(2,n) for n in range(1,6))
        half=1<<(k-1)
        L=dp(mask&((1<<half)-1),k-1,anchor)
        R=dp(mask>>half,k-1,False)
        return tuple(min(L[j]+R[n-j]+C(j)+C(n-j) for j in range(n+1)) for n in range(6))
    levels=[0]*5
    def visit(extra,st,mask,bc):
        levels[len(extra)]+=1
        ac=dp(mask,K,True)[5]
        if ac+bc>=70:return
        if len(extra)==4:
            B=(1,)+extra
            correction=sum(U(2,n) for n in Counter(B).values())
            assert ac+bc+correction>=70
            return
        for j in range(st,len(Q)):
            b=Q[j]
            c=bc+gap[b][1]+sum(gap[b][x] for x in extra)
            if c<70:visit(extra+(b,),j,mask&masks[b],c)
    visit((),0,masks[1],0)
    return levels,dp.cache_info().misses

def proof4table():
    rows=[]
    for t in range(1,5):
        row=[]
        for u in range(6-t):
            z=5-t-u
            b=3*C(t)+U(2,t)+5*C(u)+U(2,u)+4*C(z)+U(2,z)+2*u*z
            row.append(b)
            for e in range(1,5):
                a=3*C(5-e)+U(2,5-e)+(9 if u else 8)*C(e)+U(2,e)
                assert a+b+40>=70
        rows.append(row)
    assert all(55+3*C(5-e)+U(2,5-e)+5*C(e)+U(2,e)>=70 for e in range(1,5))
    assert min(C(a)+C(b)+C(c) for a in range(6) for b in range(6) for c in range(6) if a+b+c==5)==2
    return rows

def main():
    dpcount=cutcount=prefixcount=0
    for p,k in ODD.items():
        m,d=scan_dp(p)
        assert m==k
        c,s=scan_cut(p,k)
        D=certified_witness(*lift(*POSITIVE_WITNESSES[p],p),p,k)
        print("Odd prime",p,"minimum",k,"normalized multisets",d,"unscaled multisets",c,"cut prefixes",s,"split",D)
        dpcount+=d;cutcount+=c;prefixcount+=s
    print("Odd tables total",dpcount,cutcount,prefixcount)
    smallprimes=[n for n in range(3,137,2) if all(n%d for d in range(2,isqrt(n)+1))]
    z=[]
    for p in smallprimes:
        if p in ODD: continue
        A,B=zero_witness(p)
        assert certified_witness(*lift(A,B,p),p,0)==(0,0)
        z.append(p)
    assert z==[41,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]
    print("Zero-collision prime witnesses",z)
    for p in (137,139,1009,10007):
        assert p*comb((p+1)//2,5)>4*comb(p,5)
    print("2-adic mixed valuation rows",proof4table())
    assert certified_witness([0,8,16,24,32],[1,9,17,25,33],2,70)==(35,35)
    assert certified_witness([1,9,17,4,36],[0,32,64,96,128],2,70)==(15,55)
    print("2-adic independent modulo 512 trie",trie2())
    M=2**70*prod(p**k for p,k in ODD.items())
    assert M==16012602509880447702844892214362401286495050230461449120752018909959639846092800000000000000
    D=256*7**7*M
    assert 27*6452120065**10 < D < 27*6452120066**10
    assert 400*400==2*80000 and 80000**2==6400000000 and 27*6400000000**10<D
    print("Exact divisor, product span floor and minimum largest root verified", len(str(M)),6452120066,401)

if __name__=="__main__": main()
