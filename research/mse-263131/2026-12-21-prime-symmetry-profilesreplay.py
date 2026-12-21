"""Exact integer cross-check of prime-order fixed point filters."""
from math import comb

def C(n,k): return comb(n,k) if n>=k else 0
def ps(v): return [p for p in range(2,v+1) if all(p%d for d in range(2,p) if d*d<=p)]
def small(p,f):
    if f<6: return True
    return f>=9 and all(C(f-i,6-i)%C(9-i,6-i)==0 for i in range(6))
def admissible(p,f,reverse):
    m=(45-f)//p
    if p>=5:
        if not small(p,f): return False
        B=C(45,6)//C(9,6)
        if p>9: return B%p==0
        if p==5: return f==0
        assert p==7 and f==3
        assert 3*((C(43,4)//C(7,4))%7)>m
        return False
    if f>=42 and p in (2,3):
        assert m==1 and C(40,1)//C(4,1)==10
        return False
    if reverse:
        for z in range(1+C(m,3 if p==2 else 2)//(4 if p==2 else 3)):
            if p==2:
                x3=C(m,3)-4*z
                t=C(m,2)*C(f,2)-9*x3
                if t%10: continue
                x2=t//10
                t=m*C(f,4)-10*x2
                if t%35: continue
                x1=t//35
                t=C(f,6)-7*x1
            else:
                x2=C(m,2)-3*z
                t=m*C(f,3)-2*x2
                if t%20: continue
                x1=t//20
                t=C(f,6)-x1
            if t%84: continue
            x0=t//84
            if min(x0,x1,x2)<0 or (p==2 and x3<0): continue
            if p==2 and 82*C(f,4)-50*C(f,5)+10*C(f,6)-336*x0<0: continue
            return True
    else:
        for x0 in range(C(f,6)//84+1):
            t=C(f,6)-84*x0
            if p==2:
                if t%7: continue
                x1=t//7
                t=m*C(f,4)-35*x1
                if t<0 or t%10: continue
                x2=t//10
                t=C(m,2)*C(f,2)-10*x2
                if t<0 or t%9: continue
                x3=t//9
                if (C(m,3)-x3)<0 or (C(m,3)-x3)%4: continue
                if 82*C(f,4)-50*C(f,5)+10*C(f,6)-336*x0<0: continue
            else:
                x1=t
                t=m*C(f,3)-20*x1
                if t<0 or t%2: continue
                x2=t//2
                if (C(m,2)-x2)<0 or (C(m,2)-x2)%3: continue
            return True
    return False

expected={(2,1),(2,3),(3,0),(3,3),(5,0),(11,1),(41,4),(43,2)}
for rev in (False,True):
    remaining={(p,45-p*m) for p in ps(45) for m in range(1,45//p+1) if admissible(p,45-p*m,rev)}
    print("reverse" if rev else "forward", sorted(remaining))
    assert remaining-{(2,5),(2,7)} == expected
