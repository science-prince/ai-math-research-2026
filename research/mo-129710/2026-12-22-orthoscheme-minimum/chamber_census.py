#!/usr/bin/env python3
"""Exact chamber census in three rank-four reflection arrangements.

Only the Python stdlib. Coefficients are pairs (a,b) representing a+b*t,
where t is sqrt(2) in B4 and (1+sqrt(5))/2 in H4. In A4 b=0.
The exact field sign uses only integer squares. No floating point.
"""
from collections import Counter, deque
from hashlib import sha256
from fractions import Fraction as F
from functools import reduce
from operator import mul as product
import json

zero, one, two = (0, 0), (1, 0), (2, 0)

def add(x, y): return x[0]+y[0], x[1]+y[1]
def neg(x): return -x[0], -x[1]

def run(label, relation, lhs, alternate, expected_group, expected_base=1):
    s, u = relation     # t^2 = s + u*t
    delta = u*u+4*s
    def mul(x, y):
        a,b=x
        c,d=y
        return a*c+s*b*d, b*c+a*d+u*b*d
    def sum_(xs):
        v=zero
        for x in xs: v=add(v,x)
        return v
    def sign(x):
        a,b=x
        A,B=2*a+u*b,b
        if A==0: return (B>0)-(B<0)
        if B==0 or (A>0)==(B>0): return (A>0)-(A<0)
        assert A*A != delta*B*B
        v=A if A*A>delta*B*B else B
        return (v>0)-(v<0)

    edges = [lhs,one,one]
    gram = tuple(tuple(two if i==j else neg(edges[min(i,j)]) if abs(i-j)==1 else zero
        for j in range(4)) for i in range(4))  # 2G
    def dot(x,y): return sum_(mul(a,b) for a,b in zip(x,y))
    def reflect(x,i):
        return tuple(add(e, neg(dot(gram[i],x))) if j==i else e for j,e in enumerate(x))
    simple=tuple(tuple(one if i==j else zero for j in range(4)) for i in range(4))
    def closure(seeds):
        found=set(seeds)
        q=deque(seeds)
        while q:
            x=q.popleft()
            for i in range(4):
                y=reflect(x,i)
                if y not in found:
                    found.add(y); q.append(y)
                    assert len(found) <= 15000
        return found
    roots=closure(simple)
    assert len(roots) == {'A4':20, 'B4':32, 'H4':120, 'H4-72':120}[label]
    if label != 'H4-72':
        assert all(all(sign(v)>=0 for v in r) or all(sign(v)<=0 for v in r) for r in roots)
    assert all(dot(r,tuple(dot(row,r) for row in gram)) == two for r in roots)
    for r in roots:
        for i in range(4):
            assert reflect(reflect(r,i),i) == r
    # The candidate is generic iff no root is perpendicular.
    generic=((1,0),(9,0),(81,0),(729,0))
    assert all(dot(r,tuple(dot(row,generic) for row in gram))!=zero for r in roots)
    orbit=closure([generic])
    assert len(orbit)==expected_group
    def sign_matrix(x):
        ds=tuple(dot(row,x) for row in gram)
        assert all(v!=zero for v in ds)
        return ds
    base=Counter(''.join('+' if sign(v)==1 else '-' for v in sign_matrix(x)) for x in orbit)
    assert len(base)==16 and base['++++']==expected_base and sum(base.values())==expected_group
    check_walsh(base, expected_group, {'A4':F(1,3), 'B4':F(1,4), 'H4':F(1,5), 'H4-72':F(2,5)}[label])
    output=dict(label=label, roots=len(roots), generic=generic, orbit=len(orbit),
                sign_counts=sorted(base.items()), orbit_sha256=sha256(
                  json.dumps(sorted(orbit),separators=(',',':')).encode()).hexdigest())
    if alternate:
        assert alternate in roots
        alt=lambda x:(dot(alternate,sign_matrix(x)), *sign_matrix(x)[1:])
        assert all(alt(x)[0]!=zero for x in orbit)
        ag=tuple(dot(alternate,row) for row in gram)
        assert ag[1]==(1,-1) and ag[2]==ag[3]==zero
        assert dot(alternate,ag)==two
        alt=Counter(''.join('+' if sign(v)==1 else '-' for v in alt(x)) for x in orbit)
        assert len(alt)==16 and sum(alt.values())==expected_group
        check_walsh(alt, expected_group, F(2,5))
        # A concrete word producing the 72-degree root from a simple root.
        paths={r:(i,[]) for i,r in enumerate(simple)}
        pending=deque(simple)
        while alternate not in paths:
            x=pending.popleft()
            orig,word=paths[x]
            for i in range(4):
                y=reflect(x,i)
                if y not in paths:
                    paths[y]=orig,word+[i]; pending.append(y)
        output['alternate_word']=paths[alternate]
        output['alternate_coords']=alternate
        output['alternate_sign_counts']=sorted(alt.items())
    print(json.dumps(output,sort_keys=True))
    return output

def check_walsh(count, normalizer, q):
    """An independent check of the 16-bin sign pattern table.
    The three pairwise sign moments follow from the two-dimensional
    Gaussian angular probabilities; antipodal symmetry kills odd moments.
    The 4th-order moment is inferred from the all-positive value.
    """
    tau=[2*q-1,-F(1,3),-F(1,3)]
    kappa=16*F(count['++++'],normalizer)-1-sum(tau)
    for pattern,c in count.items():
        signs=[1 if b=='+' else -1 for b in pattern]
        spec=1+sum(a*b*t for a,b,t in zip(signs,signs[1:],tau))
        spec+=reduce(product,signs,1)*kappa
        assert F(c,normalizer)==spec/16
    return kappa

if __name__=='__main__':
    run('A4',(2,0),one,None,120)
    run('B4',(2,0),(0,1),None,384)
    h4=run('H4',(1,1),(0,1),((2,3),(3,3),(2,2),(1,1)),14400)
    independent=run('H4-72',(1,-1),(0,1),None,14400,191)
    assert h4['alternate_sign_counts']==independent['sign_counts']
    report=[(F(1,5),F(1,14400)),(F(1,4),F(1,384)),(F(1,3),F(1,120)),(F(2,5),F(191,14400))]
    print("two exact H4 basis censuses and 64 spectral bins agree")
    print("u/pi, orthoscheme fraction, t, normalized original integral")
    for u,v in report:
        t=2*u-F(1,2)
        print(u,v,t,t-16*(v-F(1,384)))
