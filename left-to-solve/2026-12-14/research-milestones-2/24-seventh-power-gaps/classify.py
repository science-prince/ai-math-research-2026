"""Exact integer local admissibility for fixed positive seventh-power gaps."""
from math import gcd, isqrt

def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
def factors(n):
    out={}
    d=2
    while d*d<=n:
        while n%d==0:
            n//=d
            out[d]=out.get(d,0)+1
        d+=1
    if n>1:out[n]=1
    return out

def local(p,a,b,x,y):
    """g=p^a*x,h=p^b*y with x and y p-adic units."""
    assert a>=0 and b>=0 and x%p and y%p
    if p%7==1:return True
    if a<b:a,b,x,y=b,a,y,x
    k=a-b
    u=x*pow(y,-1,p)%p
    if p==7:return u==1 and (k==0 or (k%6 in (0,5) and b>=k//6+1))
    if p==3 and u!=1:return False
    if k==0:return True
    if k%6 or b<k//6:return False
    if p==13:return u not in (4,9) and (u not in (1,12) or b>k//6)
    if p==19:return u not in (2,3,14)
    return True

def failures(g,h):
    assert g>0 and h>0
    G,H=factors(g),factors(h)
    return [p for p in sorted(G.keys()|H.keys()|{3,7}) if not local(p,G.get(p,0),H.get(p,0),g//p**G.get(p,0),h//p**H.get(p,0))]

if __name__=='__main__':
    assert __debug__
    for X in (128,256,512):
        a=[(g,h) for g in range(1,X+1) for h in range(1,g) if not failures(g,h)]
        print('X=',X,'count=',len(a),'first=',a[:15])
    for g,h in [(43,1),(29,1),(64,1),(128,2),(128,86),(64,43),(2*13**7,13),(13**7,13),(13**8,13**2),(7**6,7),(7**7,7),(7**8,49)]:
        print(g,h,'bad primes',failures(g,h))
