from collections import defaultdict, deque
from itertools import product
from math import gcd, isqrt

DIGITS = tuple(product((0, 1), repeat=2))
CASES = {
    2: (7, {(3, 4): 2, (3, 5): 1, (4, 5): 1}),
    3: (18, {(7, 10): 2, (8, 11): 4}),
    4: (171, {(145, 157): 1}),
}

def value(B, mask):
    out, place = 0, 1
    while mask:
        if mask & 1:
            out += place
        place *= B
        mask >>= 1
    return out

def forward(B, N, p, q):
    # p/q>1, gcd 1, padded extent N. Visit a state at its least length.
    first = (0, 0, 0)
    todo = deque([(first, 0, 0, 0)])
    seen = {first}
    max_d = N // p
    while todo:
        (c, i, j), length, X, Y = todo.popleft()
        if c == 0 and i > 0 and p*i == q*j:
            assert i == X.bit_count() and j == Y.bit_count()
            assert p*value(B, X) == q*value(B, Y)
            assert p*i == q*j and X != Y
            return (length, X, Y, i, j), len(seen)
        if length == N:
            continue
        rem = N-length-1
        for x, y in DIGITS:
            u, v = i+x, j+y
            nxt, remainder = divmod(c+p*x-q*y, B)
            if remainder:
                continue
            min_d = max(1, (u+q-1)//q, (v+p-1)//p)
            if min_d > max_d or min_d*q-u > rem or min_d*p-v > rem:
                continue
            state = (nxt,u,v)
            if state not in seen:
                seen.add(state)
                todo.append((state,length+1,X+(x<<length),Y+(y<<length)))
    return None, len(seen)

def forward_scan(B,N):
    best = N+1
    hits = {}
    visits = checks = 0
    for p in range(2,N+1):
        for q in range(1,p):
            if gcd(p,q) != 1:
                continue
            checks += 1
            # A nonzero first digit cannot leave 0 unless an edge is integral.
            if all(t%B for t in (p,q,p-q)):
                continue
            hit,count = forward(B,N,p,q)
            visits += count
            if hit is not None:
                length=hit[0]
                if length<best:
                    best,hits=length,{}
                if length==best:
                    hits[q,p]=hit
    return best,hits,checks,visits

def reverse_count(B,N,k,l,S):
    # Deliberately use the actual sizes k,l, not their gcd-reduced ratio.
    # At depth i, (c,u,v) is the state for an as-yet-unwritten i-digit
    # prefix carrying into the already chosen high digits. Odd phases of
    # the forward search are not used here; prefix-sum bounds are independent.
    states = {(0,k,l):1}
    lower, upper = -(k//(B-1)), l//(B-1)
    nr=1
    for i in range(N-1,-1,-1):
        nxt=defaultdict(int)
        Bi=B**i
        for (c,u,v), multiplicity in states.items():
            for x,y in DIGITS:
                old=B*c-l*x+k*y
                a,b=u-x,v-y
                if not (0<=a<=i and 0<=b<=i and lower<=old<=upper):
                    continue
                # Smallest/largest possible weighted sum of a fixed-bit-size
                # prefix are its bottom/top a (or b) positions.
                if not (l*S[a]-k*(S[i]-S[i-b]) <= Bi*old <=
                        l*(S[i]-S[i-a])-k*S[b]):
                    continue
                nxt[old,a,b]+=multiplicity
        states=nxt
        nr+=len(states)
        if not states:
            break
    return states.get((0,0,0),0),nr

def reverse_scan(B,N):
    S=[0]
    for i in range(N):
        S.append(S[-1]+B**i)
    res={}
    states=0
    for l in range(2,N+1):
        for k in range(1,l):
            n,v=reverse_count(B,N,k,l,S)
            states+=v
            if n:res[k,l]=n
    return res,states

def literal_scan(B,N):
    words=[(0,0)]
    for i in range(N):
        words += [(x+B**i,k+1) for x,k in words]
    counts={}
    pairs=defaultdict(int)
    highest_first=N+1
    for mask,(x,k) in enumerate(words[1:],1):
        g=gcd(x,k)
        key=x//g,k//g
        if key in counts:
            highest_first=min(highest_first,mask.bit_length())
            for j in counts[key]:
                pairs[min(j,k),max(j,k)]+=1
        counts.setdefault(key,[]).append(k)
    return highest_first,dict(pairs),len(words)-1

def odd_prime_at_least(b):
    for p in range(max(3,b),2*b):
        if all(p%d for d in range(2,isqrt(p)+1)):
            return p
    raise AssertionError('Bertrand prime missing')

def convolution(A,B):
    out=defaultdict(int)
    for a in A:
        for b in B:
            out[a+b]+=1
    return out

def from_exponents(b, exponents):
    value=0
    prev=0
    place=1
    for i in sorted(exponents):
        place*=b**(i-prev)
        value+=place
        prev=i
    return value

def construct(b):
    p=odd_prime_at_least(b)
    F=[2*(2*p*i+(i*i)%p) for i in range(b)]
    T=F[-1]
    H=[T-i for i in F]
    G=[T]+[T-j for j in range(3,b+2)]
    assert (len(set(F))==len(F)==len(set(G))==len(G)==b
            and len({i-j for i in F for j in F if i!=j})==b*(b-1))
    assert T<8*b*b and min(F[i+1]-F[i] for i in range(b-1))>b+1
    FH, GH=convolution(F,H),convolution(G,H)
    assert FH[T]==b and FH.get(T+1,0)==0 and all(x==1 for j,x in FH.items() if j!=T)
    assert len(GH)==b*b and set(GH.values())=={1}
    X1=sorted((set(FH)-{T})|{T+1})
    Y1=sorted(GH)
    assert len(X1)==b*b-b+1
    Fv=from_exponents(b,F);Gv=from_exponents(b,G);Hv=from_exponents(b,H)
    assert Fv<Gv and Gv*(b*b-b+1)<Fv*b*b
    assert from_exponents(b,X1)==Fv*Hv and from_exponents(b,Y1)==Gv*Hv
    neg=b*(Fv-Gv)
    pos=Fv*b*b-Gv*(b*b-b+1)
    assert neg<0<pos
    W=pos*(T+1)-neg*(2*T+1)
    k=pos*b-neg*(b*b-b+1)
    l=pos*b-neg*b*b
    assert 0<k<l<=W and Gv*k==Fv*l and W<36*b**(8*b*b+4)

for B,(N,expected) in CASES.items():
    best,hits,scans,states=forward_scan(B,N)
    assert best==N and set(hits)==set(expected)
    lower,_=reverse_scan(B,N-1)
    counts,revstates=reverse_scan(B,N)
    assert lower=={} and counts==expected
    print(f'Base {B}: first length {best}, {sum(counts.values())} unordered collisions, sizes/counts {sorted(counts.items())}.')
    print(f'  Forward ratio tests {scans}, distinct visited states {states}; reverse counted states {revstates}.')
    for (q,p),(_,X,Y,_,_) in hits.items():
        print(f'  Example sizes {q},{p}, masks {X},{Y}, mean {value(B,X)//q}.')
    if B<=3:
        first,direct,literal=literal_scan(B,N)
        assert first==N and direct==counts
        print(f'  Independent literal enumeration: {literal} nonempty subsets.')
for b in range(2,49):
    construct(b)
print('Universal construction: exact exponent, convolution, drift and length fixtures in each base from 2 through 48.')
print('All checks passed.')
