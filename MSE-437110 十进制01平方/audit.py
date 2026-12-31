"""Exact finite checks for stretched binary-decimal masks, not a root-range sweep."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import isqrt

L = 25200
MASK_MOD9 = {0,1,4,7}
ODD_CLASSES = tuple(range(1,L,2))
PRIMES = (3,7,11,13,17,19,29,31,37,41,43,61,71,73,101,113,127,137,151,181,211,239,241,251,271,281,337,401,421,601,631,701,1009,1051,1201,1601,1801,1933,2161,2521,2689,2801,3169,3361,3541,4201,4649,5051,6301,7841,8929,9091,9901,10837,12601,14401,20161,21401,21601,23311,25601,27961,29611,32401,33301,33601)
D = 13
RAW_RESIDUE = {
    "11101100110011": tuple(1575*i for i in range(1,16,2)),
    "11001110110011": tuple(1575*i for i in range(1,16,2)),
    "11001100111011": tuple(1575*i for i in range(1,16,2)),
}

def label(e,d):
    return "".join("1" if i in e else "0" for i in range(d+1))

def exponents(d):
    for bits in range(1<<(d-1)):
        e = (0,) + tuple(i+1 for i in range(d-1) if (bits>>i)&1) + (d,)
        if len(e)%9 in MASK_MOD9:
            yield e

def a_horner(e,d,B,p):
    out = 0
    S = set(e)
    for j in range(d,-1,-1):
        out = (out*B+(j in S))%p
    return out

def bank():
    for p in PRIMES:
        assert p>2 and p%2 and all(p%k for k in range(2,isqrt(p)+1))
        assert pow(10,L,p)==1
    divs = [d for d in range(1,L+1) if L%d==0]
    return {p:next(t for t in divs if pow(10,t,p)==1) for p in PRIMES}

def modular_A(order):
    data = {p:([pow(10,r,p) for r in range(t)], {i*i%p for i in range(p)})
            for p,t in order.items()}
    survivors = {}
    totals = {}
    for d in range(1,D+1,2):
        count=0
        for e in exponents(d):
            count += 1
            possible = ODD_CLASSES
            for p in PRIMES:
                if p==3:
                    continue
                t=order[p]; vals,S = data[p]
                local={}
                nxt=[]
                for s in possible:
                    r=s%t
                    if r not in local:
                        local[r] = a_horner(e,d,vals[r],p) in S
                    if local[r]:
                        nxt.append(s)
                possible=nxt
                if not possible:
                    break
            if possible:
                survivors[label(e,d)] = tuple(possible)
        totals[d]=count
    return survivors,totals

def modular_B(order):
    groups={}; powers={}
    for p,t in order.items():
        group=[0]*t
        for idx,s in enumerate(ODD_CLASSES):
            group[s%t] |= 1<<idx
        groups[p]=group
        powers[p]=[tuple(pow(10,j*r,p) for j in range(D+1)) for r in range(t)]
    family=tuple(sorted((p for p in PRIMES if p!=3),key=lambda p:(order[p],p)))
    full=(1<<len(ODD_CLASSES))-1
    survivors={}
    counts={}
    for d in range(1,D+1,2):
        count=0
        for internal in product((0,1),repeat=d-1):
            a=(1,)+internal+(1,)
            if sum(a)%9 not in MASK_MOD9: continue
            count+=1
            loc=tuple(i for i,bit in enumerate(a) if bit)
            dist=full
            for p in family:
                if not dist:break
                group,pows=groups[p],powers[p]
                keep=0
                if dist.bit_count()>64:
                    for pattern,vec in zip(group,pows):
                        if dist&pattern:
                            residue=sum(vec[i] for i in loc)%p
                            if pow(residue,(p-1)//2,p)!=p-1:
                                keep |= pattern
                    dist &= keep
                else:
                    working=dist
                    while working:
                        bit=working&-working
                        idx=bit.bit_length()-1
                        s=ODD_CLASSES[idx]
                        v=pows[s%order[p]]
                        residue=sum(v[i] for i in loc)%p
                        if pow(residue,(p-1)//2,p)!=p-1:
                            keep |= bit
                        working ^= bit
                    dist=keep
            if dist:
                survivors["".join(map(str,a))]=tuple(s for j,s in enumerate(ODD_CLASSES) if (dist>>j)&1)
        counts[d]=count
    return survivors,counts

def finite_even_exponent():
    count=0; max_root_digits=0; max_root_digits_by_d={}
    for d in range(1,D+1):
        rows=0
        for e in exponents(d):
            stretch = 1 if d%2==0 else 2
            # For odd degree and even s, use P(X^2), X=10^(s/2).
            degree=stretch*d
            r=stretch*(d-e[-2])
            h=degree//(2*r)+1
            cap=2+2*(4*(r+1))**h
            B=10; width=1
            while B<=cap:
                sq=sum(pow(B,stretch*i) for i in e)
                # Independent decimal packing: bits occupy slots with no carries.
                t=stretch*width
                chars=["0"]*(t*d+1)
                for i in e: chars[t*(d-i)]="1"
                assert sq==int("".join(chars))
                y=isqrt(sq)
                assert y*y!=sq
                max_root_digits=max(max_root_digits,len(str(y)))
                max_root_digits_by_d[d]=max(max_root_digits_by_d.get(d,0),len(str(y)))
                rows+=1
                B*=10; width+=1
        count+=rows
    return count,max_root_digits,max_root_digits_by_d

def dyadic_checks():
    seen=0
    for d in range(2,9,2):
        for bits in range(1<<(d-1)):
            # Taylor about infinity, with coefficients listed in decreasing degree.
            a=[1]+[(bits>>i)&1 for i in range(d-1)]+[1]
            r=next(j for j in range(1,len(a)) if a[j])
            b=[Fraction(1)]
            for j in range(1,2*d+1):
                b.append((Fraction(a[j] if j<=d else 0)-sum(b[i]*b[j-i] for i in range(1,j)))/2)
                k=j//r
                E=2*k-k.bit_count()
                assert (1<<E)%b[j].denominator==0
                if j%r==0:
                    assert b[j].numerator%2 and b[j].denominator==(1<<E)
                seen+=1
            assert any(b[j] for j in range(d//2+1,r*(d//(2*r)+1)+1))
    return seen

def obstruct_third_class():
    # P=(X^2+X+1)*(X^11-X^9+X^8+X^7-X^6+X^4+1),
    # and the second factor reduces to -3 modulo X^2+X+1.
    Q={0:1,1:1,2:1}
    F={0:1,4:1,6:-1,7:1,8:1,9:-1,11:1}
    c=[0]*14
    for i,a in Q.items():
        for j,b in F.items():c[i+j]+=a*b
    assert "".join(map(str,c))=="11101100110011"
    coef=[0]*3
    for i,b in F.items():coef[i%3]+=b
    assert coef[0]-coef[2]==-3 and coef[1]==coef[2]
    assert all(s%6==3 for s in RAW_RESIDUE["11101100110011"])
    assert pow(10,3,7)==6 and pow(10,6,7)==1
    squares={i*i%7 for i in range(7)}
    assert pow(3,-1,7)==5 not in squares
    assert pow(10,1,9)==1

def main():
    order=bank()
    print(f"prime bank={len(order)}, common period={L}, odd width classes={len(ODD_CLASSES)}", flush=True)
    A,count=modular_A(order)
    print("A odd-mask counts and modular survivors:",count,A,flush=True)
    assert A==RAW_RESIDUE
    B,count2=modular_B(order)
    assert A==B and count==count2
    print("B independent exponent-power/bitset + Euler replay agrees",flush=True)
    even=finite_even_exponent()
    print("complete finite seeds after even-leading cutoff:",even,flush=True)
    print("independent rational Taylor denominator/first-term probes:",dyadic_checks(),flush=True)
    obstruct_third_class()
    del A["11101100110011"]
    print("remaining degree-13 odd-width classes after factor test:",A)
    h=sha256(repr((order, count, RAW_RESIDUE, even, A)).encode()).hexdigest()
    print("summary SHA256",h)
    print("PASS. This does not test arbitrary decimal 0/1 squares to a larger cutoff.")

if __name__=="__main__":
    main()
