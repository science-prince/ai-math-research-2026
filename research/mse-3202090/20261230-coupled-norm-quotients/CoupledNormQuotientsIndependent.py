"""Independent paired-quotient audit using adjugates and integer bitsets."""
from time import monotonic
from functools import lru_cache
from hashlib import sha256
from json import dumps
from math import isqrt

PRIMES=[l for l in range(2,198) if all(l%d for d in range(2,isqrt(l)+1))]
CUTS=[[65536,278733],[131072,281821],[262144,284908],[524288,287996],[1048576,291084],[2097152,294172],[4194304,297260],[8388608,300348]]

def make_ring(l,q):
    def mul(a,b):
        # Take the length-five ordinary product, then reduce X^4 and X^3.
        a0,a1,a2=a
        b0,b1,b2=b
        c0,c1,c2=a0*b0,a0*b1+a1*b0,a0*b2+a1*b1+a2*b0
        c3,c4=a1*b2+a2*b1,a2*b2
        return ((c0-q*c3)%l,(c1+c3-q*c4)%l,(c2+c4)%l)
    def cross(a,b):
        i,j,k=a
        x,y,z=b
        return ((j*z-k*y)%l,(k*x-i*z)%l,(i*y-j*x)%l)
    basis=((1,0,0),(0,1,0),(0,0,1))
    def adj_and_norm(a):
        mm=[mul(a,e) for e in basis]
        r0,r1,r2=zip(*mm)
        co=cross(r1,r2)
        return co,sum(x*y for x,y in zip(r0,co))%l
    def inv(a):
        v,n=adj_and_norm(a)
        u=pow(n,-1,l)
        return tuple(x*u%l for x in v)
    return mul,adj_and_norm,inv

def prepare(l):
    g=[[] for _ in range(l)]
    for p in range(1,l):g[(p**3-p)%l].append(p)
    rows=[]
    for q in range(1,l):
        if l in (2,3) and q!=1:continue
        roots=[x for x in range(l) if (x*x*x-x+q)%l==0]
        multiple=any((3*x*x-1)%l==0 for x in roots)
        if multiple:
            assert l>2
            period=l*(l-1)
        else:
            period={0:l**3-1,1:l*l-1,3:l-1}[len(roots)]
        mul,adj,inv=make_ring(l,q)
        powers=[]
        for s in (1,-1):
            z=inv(((-s)%l,1,0))
            data=[]
            for _ in range(period.bit_length()):
                data.append(z)
                z=mul(z,z)
            powers.append(data)
        def two_fixed_powers(m,side,powers=powers,mul=mul):
            v=(1,0,0)
            i=0
            while m:
                if m&1:v=mul(v,powers[side][i])
                i+=1
                m>>=1
            return v
        iq=pow(q,-1,l)
        rows.append((q,g,mul,adj,two_fixed_powers,iq,period))
    return rows

ALL={l:prepare(l) for l in PRIMES}


Q=88448270253
def cap(m,J):
    r=isqrt(116*(J+1)//5)
    while 5*r*r<116*(J+1):r+=1
    def ceil(x,y):return (x+y-1)//y
    return r+ceil(58*(J+1),50*4455)+ceil(J+m*m+m+5,Q)+1

@lru_cache(180000)
def local(q,l,mi,s,just_one,ix):
    q0,g,mul,adj,power,invq,_=ALL[l][ix]
    assert q==q0
    candidates=g[(pow(q,mi,l)-q)%l]
    if just_one and 1 not in candidates:return ()
    if not candidates:return ()
    power_a=power(mi,int(s<0))
    out=[]
    for p in ((1,) if just_one else candidates):
        e=mul((p,l-1,0),power_a)
        ei,norm_e=adj(e)
        assert norm_e==1
        u=ei if s==1 else e
        d=mul(((u[0]-s)%l,u[1],u[2]),(invq,0,(-invq)%l))
        adjd,norm_d=adj(d)
        n=(-norm_d)%l
        A,B,C=mul(u,tuple((-x)%l for x in adjd))
        out.append((n,A,B,C))
    return out

def residue_sets(m,s,l):
    x=2*m-3
    h=0 if s==1 else x
    iv4=pow(4,-1,l) if l>2 else 0
    just_one=(m-1)%l==0
    sets=[set() for _ in range(l)]
    for ix,(q,_,_,_,_,iq,period) in enumerate(ALL[l]):
        for n,A,B,C in local(q,l,m%period,s,just_one,ix):
            j=(n-2*B-h)*iq%l
            if l==2:
                sets[0].add(j);sets[1].add(j)
            else:
                wb=(x*x-q)*iv4 if s==1 else 3-m
                # A=q(n-3B)-s Tr(eta^-1)+s+2.
                # The JS implementation instead computes Tr(eta^-1) explicitly.
                k=((A-C-j+wb)*iq-(n-3*B))%l
                sets[k].add(j)
    return sets

def positions(n):
    while n:
        e=n&-n
        yield e.bit_length()-1
        n^=e

class Mask:
    def __init__(self,maximum):
        self.maximum=maximum
        self.masks={}
    def restrict(self,n,rs,l):
        if not rs or not n:return 0
        if n.bit_count()<80:
            return sum(1<<a for a in positions(n) if a%l in rs)
        if l not in self.masks:
            self.masks[l]=((1<<(l*((self.maximum+l)//l)))-1)//((1<<l)-1)
        return n&(self.masks[l]*sum(1<<e for e in rs))

def state(m,s,jmax,kmax,jm,km,limit=197):
    K=(1<<(2*kmax+1))-1
    records=[]
    for l in PRIMES:
        if l>limit:break
        ks=residue_sets(m,s,l)
        records.append((l,ks))
        K=km.restrict(K,{(v+kmax)%l for v,S in enumerate(ks) if S},l)
        if not K:return []
    out=[]
    for h in positions(K):
        k=h-kmax
        jset=(1<<(jmax+1))-2
        for l,ks in records:
            jset=jm.restrict(jset,ks[k%l],l)
            if not jset:break
        out.extend((j,k) for j in positions(jset))
    return sorted(out)

def main():
    digest=sha256()
    total,pending=0,0
    for (_,left),(J,right) in zip(CUTS,CUTS[1:]):
        K=cap(right,J)
        jmask,kmask=Mask(J),Mask(2*K)
        count=[0,0]
        unresolved=[]
        wall=monotonic()
        for m in range(left+1,right+1):
            if m%6 not in (2,4):continue
            row=[state(m,s,J,K,jmask,kmask) for s in (1,-1)]
            if any(row):unresolved.append([m,row])
            else:count[(m%6-2)//2]+=1
            digest.update((dumps([m,row],separators=(',',':'))+'\n').encode())
            total+=1
        pending+=len(unresolved)
        print(dumps({'J':J,'K':K,'lo':left+1,'hi':right,'counts':count,
          'remaining':len(unresolved),'examples':unresolved[:8],
          'elapsedMs':round(1000*(monotonic()-wall))},separators=(',',':')),flush=True)
    print(dumps({'total':total,'pending':pending,'sha':digest.hexdigest()},separators=(',',':')))

if __name__=='__main__':main()
