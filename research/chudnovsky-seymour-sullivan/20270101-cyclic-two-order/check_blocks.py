"""Sixteen-block inverse-cyclic feedback estimates: exact arithmetic audit."""
from fractions import Fraction as F
from itertools import chain
from random import Random

def cost_formula(p,S):
    W=sum(S)
    Z=sum(s+max(0,p-16*s) if s<=p//2 else s-max(0,p-16*(p-s)) for s in S)
    return W,Z

def cost_literal(p,S):
    q,r=divmod(p,16)
    blocks=[];x=0
    for j in range(16):
        width=q+(j<r)
        blocks.append(list(range(x+width-1,x-1,-1)));x+=width
    order=list(chain.from_iterable(blocks))
    inv=[0]*p
    for j,v in enumerate(order):inv[v]=j
    W=0;Z=0
    for s in S:
        assert 0<s<p
        for a in range(p):
            b=(a+s)%p
            W+=(a>b);Z+=(inv[a]>inv[b])
    return W,Z

def isthreefree(p,S):
    Q={(a+b)%p for a in S for b in S}
    return 0 not in S and 0 not in Q and not any((-c)%p in Q for c in S)

def closed_integral(d):
    a=2*d/3;b=(1+2*d)/3;L=F(1,16);ell=d/8;r=7*d/8
    assert 0<=a<=L-ell<=L<=L+r<=b<F(1,2)
    U=a/2+F(7,2)*a*a
    Y=L-ell
    U+=(Y-a)/2-F(7,2)*(Y*Y-a*a)
    U+=(b*b-(L+r)**2)/2
    assert U==(1668*d*d+92*d+41)/576
    assert (1+2*d)/12-U>=F(193,90000)
    return U

def validate(p,S,verify_order=True):
    k=len(S);d=1-F(3*k,p)
    if not 0<=d<=F(3,50):return False
    a=2*d/3;b=(1+2*d)/3
    signed=[s if s<p/2 else s-p for s in S]
    if min(signed)<-a*p or max(signed)>b*p:return False
    assert isthreefree(p,S)
    U=closed_integral(d);W,Z=cost_formula(p,S)
    if verify_order:assert (W,Z)==cost_literal(p,S)
    assert F(W+Z,2*p*p)<=U+F(7,6*p)
    G=p*(p-1-2*k)//2
    assert 2*min(W,Z)<G
    return True

eta=F(47,150)
alpha=F(193,1000)
# Conservative bound on the sine quotient for p≥5000.
R=(3-F(5,5000**2))/(1-eta*eta/7)
assert 9+8*R>(5+4*alpha)**2
assert (alpha*eta-F(3,50))*5000>=2
assert F(193,90000)>F(17,12*5000)

for j in range(60001):closed_integral(F(j,10**6))

npts=0; dense=0; new_scope=0; improves=0
for p in (127,151,211,307,409,503,601,1009,5003,7001,10007):
    added=0
    for D in range(1,3*p//50+1):
        if (p-D)%3:continue
        k=(p-D)//3
        for t in set((1,max(1,(D-1)//4),max(1,(D-1)//3))):
            if 3*t>=D:continue
            S={p-r for r in range(1,t+1)}|set(range(2*t+1,k+t+1))
            assert len(S)==k
            if p>1000 and added>=9:continue
            if validate(p,S,verify_order=p<=1000 or added<2):
                added+=1;dense+=1;new_scope+=D*25>p
                w,z=cost_formula(p,S);improves+=z<w
    npts+=1
r=Random(5830505)
other=0
for p in (31,39,63,83,127,511):
    for i in range(13):
        S=set(r.sample(range(1,p),k=min(31,i+1)))
        assert cost_formula(p,S)==cost_literal(p,S)
        other+=1
print(dict(arithmeticD=60001,dense_orders=npts,dense_graphs=dense,new_density_scope=new_scope,
           reverse_order_strictly_better=improves,additional_arc_order_instances=other))

