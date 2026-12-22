# Exact integer replay. No floats, external dependencies, or hidden data.
from fractions import Fraction
from math import gcd, isqrt
from hashlib import sha256
import sys

def atan_interval(y,scale):
    "Inclusive integer endpoints at the given scale, using alternate remainders."
    lo=hi=0
    i=0
    power=y
    while True:
        t=scale//((2*i+1)*power)
        if t==0:
            return (lo-1,hi) if i%2 else (lo,hi+1)
        if i%2:
            lo-=t+1
            hi-=t
        else:
            lo+=t
            hi+=t+1
        i+=1
        power*=y*y

def pi_interval(scale,which):
    if which==1:
        al,ah=atan_interval(5,scale)
        bl,bh=atan_interval(239,scale)
        return 16*al-4*bh,16*ah-4*bl
    al,ah=atan_interval(2,scale)
    bl,bh=atan_interval(7,scale)
    return 8*al-4*bh,8*ah-4*bl

def cf_candidates(lo,hi,s,bound):
    "Collect exact permissible convergent/first-last intermediate candidates."
    lnum,lden,hnum,hden=lo,s,hi,s
    pprev,p=0,1
    qprev,q=1,0
    cand=set()
    digits=0
    while True:
        a=lnum//lden
        assert a==hnum//hden
        if digits:
            for t in {1,a-1}:
                if 1<=t<a and qprev+t*q<=bound:
                    cand.add((pprev+t*p,qprev+t*q))
        pn,qn=pprev+a*p,qprev+a*q
        digits+=1
        if qn>bound:
            return cand,digits
        if pn>0:
            cand.add((pn,qn))
        pprev,p=p,pn
        qprev,q=q,qn
        lp,hp=lnum-a*lden,hnum-a*hden
        assert 0<lp and 0<hp
        lnum,lden,hnum,hden=hden,hp,lden,lp

def hit(p,q,lo,hi,s):
    if not (p>0 and q>0 and q%2):
        return False
    dl,dh=q*lo-p*s,q*hi-p*s
    if dh<0:
        return False
    assert dl>0
    if p==1:
        # atan(1)=pi/4=alpha/2.
        if 2*dh<lo:
            return True
        assert 2*dl>hi
        return False
    if p*dl>=s:
        return False
    pp=3*p*p
    if pp*p*dh<(pp-1)*s:
        return True
    al,ah=atan_interval(p,s)
    if dh<al:
        return True
    assert dl>ah
    return False

def complete_census(lo,hi,s,limit):
    candidates,digits=cf_candidates(lo,hi,s,(limit+1)*s//lo)
    groups=[]
    for p,q in sorted(candidates):
        if not(q%2) or p>limit:
            continue
        dl,dh=lo*q-p*s,hi*q-p*s
        if dh<0:
            continue
        assert dl>0
        bound=min(limit//p,isqrt((s-1)//(p*dl)))
        # Need k odd. A binary search on 1,3,5,... exploits monotonicity.
        a,b=0,(bound+1)//2
        while a<b:
            m=(a+b+1)//2
            t=2*m-1
            if hit(t*p,t*q,lo,hi,s):
                a=m
            else:
                b=m-1
        if a:
            groups.append((p,q,a))
            assert hit((2*a-1)*p,(2*a-1)*q,lo,hi,s)
        assert 2*a+1>limit//p or not hit((2*a+1)*p,(2*a+1)*q,lo,hi,s)
    return groups,len(candidates),digits

def direct_small(lo,hi,s,limit):
    ans=[]
    for n in range(1,limit+1):
        q=n*s//hi+1
        assert q==n*s//lo+1
        if hit(n,q,lo,hi,s):
            ans.append(n)
    return ans

def capped(groups,limit):
    return sum(min(m,(limit//p+1)//2) for p,q,m in groups)

def sign(x):
    return (x>0)-(x<0)

def radical_sign(a,b,D):
    if not a or not b or sign(a)==sign(b):
        return sign(a or b)
    return sign(a)*sign(a*a-D*b*b)

def mul(u,v,w,q,D):
    return u*w+D*v*q,v*w+u*q

def finite_orbits(A,B,D,root_sign,u,v,maxm):
    assert u*u-D*v*v==1 and (u-1)%(4*A)==v%(4*A)==0
    reps={}
    for m in range(1,maxm+1):
        norm=-4*A*root_sign*m
        row=[]
        # xi>=1, xi<epsilon, and |xi'|<=|norm|.
        # epsilon=u+v*sqrt(D); replace sqrt(D) by adjacent integer bounds.
        qbound=(u+v*(isqrt(D)+1)+abs(norm))//(2*isqrt(D))+1
        for q in range(-qbound,qbound+1):
            if not q%2:
                continue
            val=D*q*q+norm
            if val<0:
                continue
            w=isqrt(val)
            if w*w!=val:
                continue
            for w0 in set((w,-w)):
                if (root_sign*w0-B*q)%(2*A):
                    continue
                if radical_sign(w0-1,q,D)>=0 and radical_sign(w0-u,q-v,D)<0:
                    row.append((w0,q))
        reps[m]=sorted(row)
        for w,q in row:
            for _ in range(4):
                w,q=mul(u,v,w,q,D)
                assert q%2==1 and (root_sign*w-B*q)%(2*A)==0
                assert w*w-D*q*q==norm
            p=(root_sign*w-B*q)//(2*A)
            assert p>0 and q>0 and radical_sign(w,-q,D)==-root_sign
    return reps

def bound_coefficient_and_endpoint_tests():
    assert Fraction(7,2)+Fraction(1,15)==Fraction(107,30)
    assert Fraction(107,30)*Fraction(5,6)==Fraction(107,36)<3
    assert Fraction(21,32)>Fraction(1,4)
    # Exact support signs and uniform near-convergent coefficient comparisons.
    fixtures=0
    for A in range(1,37):
        for x in range(0,8):
            for y in range(1,8):
                r=Fraction(x,8)
                f=Fraction(y,8)
                if f>=1:
                    continue
                T=A+f
                for t in range(1,A):
                    z=(t+r)*(T-t)/(T+r)
                    if 2<=t<=A-2:
                        assert z>1
                    fixtures+=1
    return fixtures

def direct_fraction_candidates():
    fixtures=0
    for den in (97,101,127,151):
        for num in range(den//3,2*den,3):
            if gcd(num,den)!=1:
                continue
            c,_=cf_candidates(num,num,den,50)
            for q in range(1,51):
                j=num*q//den
                for p in (j,j+1):
                    if p>0 and gcd(p,q)==1 and abs(num*q-p*den)*q<den:
                        assert (p,q) in c
                        fixtures+=1
    return fixtures

def main():
    S=10**2080
    a,b=pi_interval(S,1)
    c,d=pi_interval(S,2)
    assert a<b and c<d and max(a,c)<min(b,d)
    assert 3*S<a<b<4*S
    cap=10**1000
    g1,k1,j1=complete_census(a,b,2*S,cap)
    g2,k2,j2=complete_census(c,d,2*S,cap)
    assert (g1,k1,j1)==(g2,k2,j2)
    small=direct_small(c,d,2*S,100000)
    assert small==sorted(t*p for p,q,m in g1 for t in range(1,2*m,2) if t*p<=100000)
    assert all(gcd(p,q)==1 for p,q,m in g1)
    assert len(g1)==len({(p,q) for p,q,m in g1})
    print("Two independent Machin identities: matching exact pi census")
    print("Certified CF digits and candidate fractions:",j1,k1)
    print("Primitive hits, all hits:",len(g1),sum(m for p,q,m in g1))
    print("Hit counts at powers of ten:",[(e,capped(g1,10**e)) for e in (1,2,3,4,5,10,25,50,100,250,500,1000)])
    print("Brute force n<=100000:",small)
    full=sorted(t*p for p,q,m in g1 for t in range(1,2*m,2))
    assert len(full)==len(set(full))
    serial="".join(f"{n}\n" for n in full)
    print("First six hits:",full[:6])
    print("Ordered decimal witness list SHA256:",sha256(serial.encode("ascii")).hexdigest())
    print("Reduced rational CF candidate checks:",direct_fraction_candidates())
    if sys.argv[1:]==["--dump"]:
        print("Ordered witnesses:")
        print(serial,end="")
    print("Largest odd multiplier and coefficient fixture count:",max(2*m-1 for p,q,m in g1),bound_coefficient_and_endpoint_tests())
    r2=finite_orbits(1,0,8,1,577,204,1)
    r3=finite_orbits(1,0,12,1,97,28,2)
    rf=finite_orbits(2,-10,12,-1,18817,5432,2)
    assert len(r2[1])==4 and len(r3[2])==4 and not r3[1]
    assert all(not xs for xs in rf.values())
    print("Quadratic exact orbit representatives at threshold:",r2,r3,rf)
    print("All comparisons passed.")
if __name__=="__main__":
    main()
