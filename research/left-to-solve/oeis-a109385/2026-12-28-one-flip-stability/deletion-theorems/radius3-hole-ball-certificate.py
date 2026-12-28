from fractions import Fraction
from math import comb, isqrt

def colex_triangles(e):
    t=(1+isqrt(1+8*e))//2
    r=e-comb(t,2)
    return comb(t,3)+comb(r,2)

def zero_bound(d):
    sizes=range(2,d+1)
    a={s:Fraction(1,comb(d,s)) for s in sizes}
    b={s:Fraction(1,3**s) for s in sizes}
    weight={s:Fraction(1,comb(d+s,s)) for s in sizes}
    best=max(weight[s]/max(a[s],b[s]) for s in sizes)
    for s in sizes:
        for t in range(s+1,d+1):
            det=a[s]*b[t]-a[t]*b[s]
            if not det: continue
            x=(b[t]-a[t])/det
            y=(a[s]-b[s])/det
            if min(x,y)>=0: best=max(best,x*weight[s]+y*weight[t])
    return best

total=0
for d in range(13,48):
    cover=zero_bound(d)
    c2=comb(d+2,2)
    c3=comb(d+3,3)
    U=(d+1)*c2*c3
    v1=U//(d+1)
    v2=U//c2
    v3=U//c3
    tri=[colex_triangles(e) for e in range(comb(d,2)+1)]
    n=0
    peak=-1
    arg=None
    for b in range(1,d+1):
        for e in range(comb(b,2)+1):
            upper=(d-b)*v1+(comb(b,2)-e)*v2+e*v3
            tmax=max(0,(b-2)*e//3)
            for k in range(min(b,2*e)+1):
                T=min(tmax,tri[min(e,2*e-k)])
                score=upper+min(2*k,2*e)*v2+T*v3
                n+=1
                if score>peak:
                    peak=score
                    arg=(b,e,k,T)
    bound=Fraction(peak,U)+cover
    assert bound<=1,(d,bound,arg)
    total+=n
    print(d,n,'max',bound,'witness_parameters',arg,'zero_bound',cover)
assert (3**48)*comb(50,2)<=9*comb(96,48)
assert 48**2>=32*(48+3)
assert 48*(48-3)>=32*(48+3)
print('CERTIFIED_TOTAL',total,'and analytic base d=48')
