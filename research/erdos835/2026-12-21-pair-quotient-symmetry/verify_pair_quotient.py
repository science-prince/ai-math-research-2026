from itertools import combinations
from math import comb

def choose(n,k): return comb(n,k) if 0 <= k <= n else 0
def power_pass():
    count=0
    for q in (2,3,5,7):
        h=q
        while h<=64:
            for m in range(1,64//h+1):
                k=m*h
                for j in range(m):
                    v=choose((2*m-j)*h,(m-j)*h)
                    w=choose(2*m-j,m-j)
                    assert v%q==w%q and (k+1)%q==1
                    count+=1
            h*=q
    return count

def all_sqs08():
    triples=list(combinations(range(8),3))
    blocks=list(combinations(range(8),4))
    which={t:i for i,t in enumerate(triples)}
    masks=[sum(1<<which[s] for s in combinations(b,3)) for b in blocks]
    options=[[i for i,m in enumerate(masks) if (m>>j)&1] for j in range(56)]
    def walk(rem, chosen):
        if not rem:
            yield chosen
            return
        j=(rem&-rem).bit_length()-1
        for i in options[j]:
            m=masks[i]
            if rem&m==m:
                yield from walk(rem^m, chosen | (1<<i))
    systems=sorted(set(walk((1<<56)-1,0)))
    def pack(i,used,k):
        return max([k]+[pack(j+1,used|b,k+1) for j,b in
                        enumerate(systems[i:],start=i) if not used&b])
    assert all(b.bit_count()==14 for b in systems)
    assert len(systems)==30
    max_pack=pack(0,0,0); assert max_pack<5
    # An independent source of all systems: relabel the affine quadruples in F2^3.
    from itertools import permutations
    affine=[b for b in blocks if b[0]^b[1]^b[2]^b[3]==0]
    ix={b:i for i,b in enumerate(blocks)}
    transports={sum(1<<ix[tuple(sorted(p[i] for i in b))] for b in affine)
                for p in permutations(range(8))}
    assert transports==set(systems)
    return len(systems),max_pack

def compare_subspaces():
    # For two independent binary characters, fix them as the first two
    # coordinates by a basis change. The third and fourth coordinates are free.
    nonzero=range(1,16)
    subspaces=sorted({frozenset((u,v,u^v)) for u,v in combinations(nonzero,2)},
                     key=lambda H: tuple(sorted(H)))
    common_kernel={v for v in nonzero if v&3==0}
    simultaneous_one={v for v in nonzero if v&3==3}
    usable=[H for H in subspaces if not H&common_kernel]
    decomp=0
    for A,B,C in combinations(usable,3):
        if A&B or A&C or B&C: continue
        decomp+=1
        assert len(A&simultaneous_one)==len(B&simultaneous_one)==len(C&simultaneous_one)==1
        assert not simultaneous_one<=A|B|C
    assert len(subspaces)==35 and len(usable)==16
    return len(usable),decomp

assert comb(11,3)==165 and 165%9==3
for t in range(9):
    f=17-2*t
    if 3<=f<=9 and f!=9:
        assert t in (5,6,7)
for j in range(5):
    if 2*j in (5,6,7): assert j==3
assert all(4*j not in (5,6,7) for j in range(3))
assert [(a,b) for a in range(9) for b in range(5) if 2*a+4*b<=17 and a+3*b>=11]==[(0,4),(2,3)]
print("prime-power quotient coefficient checks:",power_pass())
print("SQS(8) labeled systems and max disjoint:",all_sqs08())
print("rank-four kernels and disjoint triples:",compare_subspaces())
