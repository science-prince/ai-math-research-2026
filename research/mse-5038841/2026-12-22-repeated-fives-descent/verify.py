from collections import Counter
from fractions import Fraction as F
from math import prod

g = {"A": (1, 2, 2), "B": (3001, 2000, 2), "C": (1, 5, 10),
     "D": (1, 5, 5), "E": (3001, 2000, 1)}

def row(s):
    r = s % 5
    if s < 5:
        yield "A", 3*r % 5
        if r:
            yield "B", (9*r+3) % 5
        else:
            yield from (("C", j) for j in range(5, 10))
    elif r:
        yield "E", (9*r+3) % 5
    else:
        yield from (("D", j) for j in range(5, 10))

rows = [list(row(s)) for s in range(10)]
for D, B, T, S, caps, V, constant in [
    (24, 21, 16, 100000, (34349, 71465, 4561, 8365, 131067),
     (1000, 2706, 2867, 1906, 3464, 1203, 3761, 3551, 1312, 4544), 22),
    (4000, 3971, 80, 10000000, (4956007, 5066141, 984625, 1959378, 10081490),
     (100000, 102529, 102760, 101826, 103230, 100370, 103602, 103369, 100819, 104075), 11),
]:
    C = dict(zip("ABCDE", caps))
    for k, (u, v, d) in g.items():
        assert C[k]**D * d**B * v**T > S**D * u**T
    margins = [S*V[i] - sum(C[k]*V[j] for k, j in R) for i, R in enumerate(rows)]
    assert min(margins)>0
    assert sum(V[:5])**D * 2**B < (constant * min(V))**D
    print("certificate", D, B, T, "strict row margins", *margins)

pi = [16,24,22,12,16,2,2,2,2,2]
for R in rows:
    assert sum(F(1,g[k][2]) for k,_ in R) == 1
for j in range(10):
    assert sum(F(pi[s],g[k][2]) for s,R in enumerate(rows) for k,i in R if i==j) == pi[j]
assert 50000**16 >= 1000**25 and 5*3971 + 16*9 == 19999

# Node (starting residue b, scale C, current value x at b, coefficient a,
# known-odd flag K, literal move count). Starting residues are in 1..5*C.
def advance(x):
    if x % 2 == 0:
        return x//2, 1, False
    if x % 5 == 0:
        return x//5, 1, True
    return (3*x+1)//2, 2, False

def children(node):
    b,C,x,a,K,T = node
    if K:
        specs = [(5,t,True,a) for t in range(5)] if x%5==0 else [(1,0,False,3*a)]
    else:
        e=x%2
        specs=[(2,e,False,a)]
        if x%5:
            specs.append((2,1-e,False,3*a))
        else:
            specs.extend((10,1-e+2*t,True,a) for t in range(5))
    assert sum(F(1,d) for d,*_ in specs)==1
    observed = []
    for d,t,K_new,a_new in specs:
        x_new,steps,is_odd_known = advance(x+5*a*(1+K)*t)
        assert K_new == is_odd_known
        child = b+5*C*t,C*d,x_new,a_new,K_new,T+steps
        assert 1 <= child[0] <= 5*child[1]
        for q in (0,1,2,13):
            lhs=advance(x+5*a*(1+K)*(t+d*q))[0]
            assert lhs==x_new+5*a_new*(1+K_new)*q, (node, child, q)
        label = {(False,False,2): "A" if t == x%2 else "B",
                 (False,True,10): "C", (True,True,5): "D", (True,False,1): "E"}
        observed.append((label[K,K_new,d], x_new%5+5*K_new))
        yield child
    assert Counter(observed)==Counter(rows[x%5+5*K])

def horizon_audit(X):
    stack=[(b,1,b,1,False,0) for b in range(1,6)]
    done={}
    intact=[]
    checks=0
    while stack:
        node=stack.pop()
        b,C,x,a,K,T=node
        if 5*C >= X:
            assert C < 2*X and T <= 3*(X-1).bit_length()
            intact.append(C)
            if b<=X:
                assert b not in done
                done[b]=(x,T)
        else:
            batch=list(children(node))
            checks+=4*len(batch)
            stack.extend(batch)
    assert sorted(done)==list(range(1,X+1))
    assert sum(F(1,5*C) for C in intact)==1
    for n,(x,T) in done.items():
        literal=0
        y=n
        while literal<T:
            y,c,_=advance(y)
            literal+=c
        assert literal==T and x==y
    print("horizon",X,"leaves",len(intact),"source starts",len(done),
          "child progression checks",checks,"max represented literal moves",max(t for _,t in done.values()))

for X in (73,791,4096):
    horizon_audit(X)

def n64_test(X):
    budget=3*(X-1).bit_length()
    n_power, n_strict, max_fast, first_failure = 0, 0, 0, None
    for n in range(50000,X+1):
        T,z,exponent=0,n,n**16
        done_power,done_strict=False,False
        while T<budget:
            z,c,_=advance(z)
            T+=c
            if T>budget:
                break
            if z<n:
                done_strict=True
            if z**25<exponent:
                done_power=True
                max_fast=max(max_fast,T)
                break
        if not done_power and first_failure is None:
            first_failure=n
        n_power+=done_power
        n_strict+=done_strict
    print("finite policy check",50000,X,"literal budget",budget,
          "strict reached",n_strict,"16/25 reached",n_power,
          "maximum successful moves",max_fast,"first 16/25 failure",first_failure)

n64_test(250000)
