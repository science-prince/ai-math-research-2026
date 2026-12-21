"""Independent exact checks of the triangle-free-label seven-part certificate."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
V=tuple(range(7))
E=tuple(combinations(V,2))
cor={frozenset(e):i for i,e in enumerate(E)}
b=lambda i:1<<i
reps=[0,1,3,7,15,31,63,68,69,76,77,92,93,124,125,198,202,206,216,217,218,222,248,249,250,254,462,470,478,498,502,510,990,1006,1022,2046,2320,2321,2323,2352,2353,2355,2380,2388,2389,2396,2416,2417,2420,2421,2428,2840,2842,2856,2858,2872,2874,2906,2908,2922,2924,2936,2938,2940,3896,3898,3962,3964,6576,6577,6579,6808,6812,6820,6824,6825,6828,6840,6844,7068,7084,7088,7090,7092,7100,7740,7804,7860,7864,7868,8124,15260,15276,15292,15796,15804,16316,32700,42096,42100,42218,42232,44336,44340,44404,44856,61112]
def trianglefree(n):
    if n==0:
        yield ()
        return
    for es in trianglefree(n-1):
        bit={frozenset(e) for e in es}
        for m in range(1<<(n-1)):
            N=[i for i in range(n-1) if m>>i&1]
            if all(frozenset(ij) not in bit for ij in combinations(N,2)):
                yield es+tuple((i,n-1) for i in N)
def mask(es):return sum(b(cor[frozenset(e)]) for e in es)
def verifies(h):
    es={frozenset(e) for i,e in enumerate(E) if h>>i&1}
    assert all(sum(frozenset(e) in es for e in combinations(T,2))<3 for T in combinations(V,3))
    h_count=len(es)
    I1=sum(all(i in e for e in es) for i in V)
    I2=sum(all(set(T)&e for e in es) for T in combinations(V,2))
    P,M=(sum(all(not a&c for a,c in combinations(T,2)) for T in combinations(es,k))
         for k in (2,3))
    W=R5=B=G4=J24=Zf=0
    for S in combinations(V,3):
        st=[e for e in es if e<=set(S)]
        if len(st)==2:
            W+=1
            R5+=sum(not e&set(S) for e in es)
            B+=sum(sum(v in e and len(e&set(S))==1 for e in es)
                  for v in S if sum(v in e for e in st)==1)
    for S in combinations(V,4):
        hsub=sum(e<=set(S) for e in es)
        w={3:1,4:3}.get(hsub,0)
        G4+=w
        J24+=w*sum(not e&set(S) for e in es)
    for S in combinations(V,5):
        inner=[e for e in es if e<=set(S)]
        if len(inner)==3 and len(set().union(*inner))==5:
            Zf+=4*sum(not e&set(S) for e in es)-2
    Ze=0
    for e in es:
        for v in e:
            deg=sum(v in f for f in es)-1
            Ze+=4*comb(deg,2)-deg
    rhs=688800-590400*h_count+413280*P-157440*M+376134*W-28224*G4+10752*J24-227272*R5-88616*B-11993*Ze-6074*Zf
    return 19680*(8*I1-I2)-rhs

perms=list(permutations(V))
covered=set()
slacks=[]
for r in reps:
    es=[(u,v) for i,(u,v) in enumerate(E) if r>>i&1]
    orbit={mask((p[u],p[v]) for u,v in es) for p in perms}
    assert not covered&orbit
    covered|=orbit
    slacks.append(verifies(r))
assert len(reps)==107 and min(slacks)==0
assert covered==set(map(mask,trianglefree(7)))
print("triangle-free label-mask representatives",len(reps),"labeled masks",len(covered),
      "zero-slack types",slacks.count(0),"minimum positive integer slack",min(s for s in slacks if s>0))

c=F(9171,820); alpha=F(31,80)-c/32; beta=F(25,96)-c/128; gamma=c/256
delta=F(101,640)-beta; leading=F(13,3840)-F(1,32)+gamma
assert beta-F(14,9)*(2*gamma-F(1,32))>0
assert leading>0 and 4*alpha*leading>delta*delta
count=0
for i,j in product(range(141),range(101)):
    U=F(14,9)*F(i,140)
    r=F(j,100)
    reduced=alpha*U+F(101,640)*U**2-beta*r*U**2+U**3*(F(13,3840)-r/32+gamma*r*r)
    c0=U*(alpha+delta*U+leading*U**2)
    assert reduced>=c0>=0
    count+=1
print("deficit polynomial grid",count)

def fixture(d):
    w=2*d; g=[0]*(7*w)
    def insert(i,j,x,y):
        a=i*w+x;b1=j*w+y
        assert not (g[a]>>b1)&1
        g[a]|=b(b1)
        g[b1]|=b(a)
    for i,j,x,y in ((0,1,0,0),(1,2,d,0),(3,4,0,0),(5,6,0,0)):
        for a,t in product(range(d),repeat=2):
            insert(i,j,x+a,y+t)
    for i,j in ((0,3),(0,5),(2,4),(2,6),(3,4),(5,6)):
        for a,t in product(range(d),range(d//2)):
            insert(i,j,d+a,d+(a+t)%d)
    assert all(x.bit_count()==d for x in g)
    assert all(g[i*w+d]&b(j*w+d) for i,j in ((0,3),(3,4),(4,2)))
    def rank(k):
        def dfs(labels,ban):
            if not labels:return 1
            i,*tail=labels
            can=((1<<w)-1)&~(ban>>(i*w))
            result=0
            while can:
                x=can&-can
                can-=x
                result+=dfs(tail,ban|g[i*w+x.bit_length()-1])
            return result
        return sum(dfs(S,0) for S in combinations(V,k))
    a5,a6=rank(5),rank(6)
    assert 4*a6>d*a5
    return a5,a6,F(4*a6-d*a5,4*d**6)
for d in (2,4,6):
    print("saturated theta",d,fixture(d))

