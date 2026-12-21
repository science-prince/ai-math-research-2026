from itertools import product
from collections import Counter
Z=(0,0,0)
U=(Z,(1,0,0),(0,1,0),(0,0,1))
add=lambda v,w:tuple(x+y for x,y in zip(v,w))
sub=lambda v,w:tuple(x-y for x,y in zip(v,w))
mul=lambda n,v:tuple(n*x for x in v)
norm=lambda f: (-sum(f),)+f
P=U
for label, A5, B5, xs,ys in (
    ("I",(0,1,1),(1,0,1),(0,2,3),(0,1,3)),
    ("II",(0,1,1),(1,-1,0),(0,2,3),(2,0,1))
):
    # Vectors label the offsets of p_i from p_0. All cells also carry 2p_0.
    S={add(a,b) for a,b in product(P+(A5,),P+(B5,))}
    assert len(S)==16
    arrays=[]
    for outside,idx in ((A5,xs),(B5,ys)):
        r,h,k=map(P.__getitem__,idx)
        d,e=sub(h,r),sub(k,r)
        assert outside==add(r,add(d,e))
        forms={add(mul(2,r),add(mul(i,d),mul(j,e))) for i,j in product(range(3),repeat=2)}
        missing=mul(2,outside)
        assert len(forms)==9 and forms-S=={missing}
        c=add(mul(2,r),add(d,e))
        off=(d,sub(Z,add(d,e)),e,sub(e,d),Z,sub(d,e),mul(-1,e),add(d,e),mul(-1,d))
        M=tuple(add(c,o) for o in off)
        assert set(M)==forms
        lines=((0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6))
        assert all(add(M[i],add(M[j],M[k]))==mul(3,c) for i,j,k in lines)
        arrays.append(forms-{missing})
        assert M.index(missing)==7
        # Reconstruct zero-sum coefficients for differences of cells; B5 covers them.
        cfull=lambda v: (2-sum(v),)+v
        D={sub(cfull(missing),cfull(v)) for v in S}
        assert all(0<sum(x for x in d if x>0)<=5 for d in D)
        print(label,"missing (as offset of 2*p0)",missing,"literal positions",len(forms & S))
    assert len(arrays[0]&arrays[1])==3
    idx=set(xs)&set(ys)
    expected={add(P[i],P[j]) for i,j in product(idx,repeat=2)}
    assert arrays[0]&arrays[1]==expected
    print(label,"shared square AP length",len(expected))
