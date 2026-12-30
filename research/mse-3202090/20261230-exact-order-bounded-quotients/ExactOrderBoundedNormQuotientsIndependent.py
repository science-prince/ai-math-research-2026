"""Independent modular audit using multiplication matrices and exact integer bitsets."""
from functools import lru_cache
from hashlib import sha256
from json import dumps
from math import isqrt

PRIMES=[l for l in range(2,198) if all(l%d for d in range(2,isqrt(l)+1))]
CUTS=[[1,232413],[2,234219],[3,235501],[4,236495],[5,237307],[6,237994],[7,238589],[8,239114],[9,239583],[10,240008],[11,240395],[12,240752],[13,241082],[14,241389],[15,241677],[16,241947],[24,243665],[32,244902],[48,246663],[64,247922],[96,249705],[128,250975],[192,252770],[256,254046],[384,255847],[512,257125],[768,258929],[1024,260209],[2048,263295],[4096,266382],[8192,269469],[16384,272557],[32768,275645],[65536,278733]]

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
        theta=mul(u,tuple((-x)%l for x in adjd))
        out.append(((n-2*theta[1])*invq%l,n*invq%l))
    return out

def residue_sets(m,s,l,J,A):
    jset,aset=set(),set()
    shift=0 if s==1 else 2*m-3
    just_one=(m-1)%l==0
    for ix,(q,_,_,_,_,iq,period) in enumerate(ALL[l]):
        for w,a in local(q,l,m%period,s,just_one,ix):
            if J:jset.add((w-shift*iq)%l)
            if A:aset.add(a)
    return jset,aset

def usable(a):
    v2=(a&-a).bit_length()-1
    return a%3!=0 and v2%3==0 and a&(a-1)!=0

def positive_bits(k,condition):
    data=bytearray((k+8)//8)
    for a in range(1,k+1):
        if condition(a):
            data[a>>3]|=1<<(a&7)
    return int.from_bytes(data,'little')

def ints(n):
    while n:
        e=n&-n
        yield e.bit_length()-1
        n^=e

def intersect(n,residues,l,masks):
    if not residues or not n:return 0
    if n.bit_count()<50:
        return sum(1<<a for a in ints(n) if a%l in residues)
    if l not in masks:
        masks[l]=(1<<(l*((masks['cap']+l)//l)))-1
        masks[l]//=((1<<l)-1)
    pat=sum(1<<r for r in residues)
    return n&(masks[l]*pat)

def main():
    digest=sha256()
    total=[0,0]
    for (_,left),(Jmax,right) in zip(CUTS,CUTS[1:]):
        acap=29*(Jmax+1)//10
        count=[0,0]
        open_rows=[]
        Jseed=(1<<(Jmax+1))-2
        Aseed=positive_bits(acap,usable)
        masks={'cap':acap}
        for m in range(left+1,right+1):
            if m%6 not in (2,4):continue
            row=[]
            for s in (1,-1):
                J=Jseed
                A=Aseed if s==-1 else 0
                for l in PRIMES:
                    if not J and not A:break
                    jj,aa=residue_sets(m,s,l,J,A)
                    J=intersect(J,jj,l,masks)
                    A=intersect(A,aa,l,masks)
                row.append([list(ints(J)),list(ints(A))])
            if any(c for x in row for c in x):open_rows.append([m,row])
            else:count[(m%6-2)//2]+=1
            digest.update((dumps([m,row],separators=(',',':'))+'\n').encode())
        total=[a+b for a,b in zip(total,count)]
        print(dumps({'jcap':Jmax,'lo':left+1,'hi':right,'aCap':acap,'ruled':count,
          'remaining':len(open_rows),'examples':open_rows[:6]},separators=(',',':')),flush=True)
        assert not open_rows
    print(dumps({'count':sum(total),'open':0,'classes':total,'sha':digest.hexdigest()},separators=(',',':')))

if __name__=='__main__':main()
