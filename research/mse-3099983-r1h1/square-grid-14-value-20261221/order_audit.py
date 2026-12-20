"""Exactly certify rank-order feasibility or infeasibility, without any solver."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd,lcm
from pathlib import Path
import json
import sys
from certify_spaces import FORMS, delta, canon, ap4_free, reconstruct_spaces

def det2(a,b,c,d):
    return a*d-b*c

def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def exact_space(R):
    reps={}
    eq=[]
    for i,r in enumerate(R):
        if r not in reps:reps[r]=i
        else:eq.append(delta(FORMS[i],FORMS[reps[r]]))
    return reps,canon(eq)

def int_kernel(E):
    p=[next(j for j,a in enumerate(r) if a) for r in E]
    kernels=[]
    for k in range(8):
        if k in p:continue
        z=[F(0)]*8
        z[k]=F(1)
        for j,r in zip(p,E):z[j]=-r[k]
        D=lcm(*(a.denominator for a in z))
        kernels.append(tuple(int(D*x) for x in z))
    assert len(kernels)==3
    assert all(dot(v,r)==0 for v,r in product(kernels,E))
    return kernels

def covectors(R):
    reps,E=exact_space(R)
    N=int_kernel(E)
    # Strictly positive input gaps and strictly increasing adjacent ranks.
    return [tuple(v[j] for v in N) for j in range(8)]+[
        tuple(dot(delta(FORMS[reps[i+1]],FORMS[reps[i]]),v) for v in N)
        for i in range(13)]

def normalize(c):
    if any(x>0 for x in c) and all(x>=0 for x in c):
        d=gcd(*c);return [x//d for x in c]
    if any(x<0 for x in c) and all(x<=0 for x in c):
        d=gcd(*c);return [-x//d for x in c]
    return None

def nonnegative_relation(V):
    for j,v in enumerate(V):
        if v==(0,0,0):return [j],[1]
    for i,j in combinations(range(len(V)),2):
        v,w=V[i],V[j]
        k=next(k for k,x in enumerate(v) if x)
        c=normalize((w[k],-v[k]))
        if c and all(a*c[0]+b*c[1]==0 for a,b in zip(v,w)):return [i,j],c
    for js in combinations(range(len(V)),3):
        W=[V[j] for j in js]
        for s,t in ((0,1),(0,2),(1,2)):
            a,b,c=(w[s] for w in W);d,e,f=(w[t] for w in W)
            coeff=normalize((det2(b,c,e,f),-det2(a,c,d,f),det2(a,b,d,e)))
            if coeff and all(dot(aa,coeff)==0 for aa in zip(*W)):return list(js),coeff
    for js in combinations(range(len(V)),4):
        W=[V[j] for j in js]
        coeff=normalize(tuple((-1)**i*det3(*(W[:i]+W[i+1:])) for i in range(4)))
        if coeff and all(dot(aa,coeff)==0 for aa in zip(*W)):return list(js),coeff
    raise ValueError("No short nonnegative certificate found")

def verify_witness(R,A,B):
    assert len(A)==len(B)==5 and all(a<b for a,b in zip(A,A[1:])) and all(a<b for a,b in zip(B,B[1:]))
    vals=[a+b for a,b in product(A,B)]
    vals_s=sorted(set(vals))
    assert len(vals_s)==14 and ap4_free(set(vals_s))
    assert R==tuple(vals_s.index(s) for s in vals)

def run():
    build='--generate' in sys.argv
    orders=[tuple(map(int,L.split(':')[1].split())) for L in Path("rankmap14.log").read_text().splitlines()
            if L.startswith("surviving rank assignment:")]
    witnesses={tuple(R):(A,B) for R,A,B in json.loads(Path('integer-witnesses.json').read_text())}
    if build:
        cd={}
    else:
        cd={tuple(R):(js,coeff) for R,js,coeff in json.loads(Path('order-dual-certificates.json').read_text())}
        assert set(orders)==set(cd)|set(witnesses) and not set(cd)&set(witnesses)
    c=Counter(); expected=reconstruct_spaces()
    for R in orders:
        _,E=exact_space(R)
        shape=expected[E]
        if R in witnesses:
            verify_witness(R,*witnesses[R])
            c[shape]+=1
        else:
            V=covectors(R)
            if build:
                cd[R]=nonnegative_relation(V)
            js,coeff=cd[R]
            assert len(js)==len(coeff) and len(set(js))==len(js) and all(0<=j<len(V) for j in js)
            assert min(coeff)>=0 and max(coeff)>0
            assert all(sum(h*V[j][i] for j,h in zip(js,coeff))==0 for i in range(3))
    if build:
        Path('order-dual-certificates.json').write_text(json.dumps([[R,J,W] for R,(J,W) in cd.items()],separators=(',',':'))+'\n')
    print('Exact realization witnesses:',len(witnesses),'by rectangle index quadruple:',sorted(c.items()))
    print('Exact strict order contradictions:',len(cd),'out of',len(orders),'candidates')
if __name__=='__main__':
    run()
