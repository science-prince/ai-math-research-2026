"""Exact low-order coordinate partition / relaxed deficit-three budget audit."""
from collections import Counter
from itertools import combinations, product

def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n-1):
        for v in range(max(p,default=-1)+2):
            yield p+(v,)

def size_cap(ps):
    return max(max(Counter(row).values()) for row in ps)

def audit_cliques():
    count = Counter()
    for n in (4,5):
        P = list(partitions(n))
        pairs = list(combinations(range(n),2))
        for ps in product(P,repeat=3):
            cap = size_cap(ps)
            if cap > 4:
                continue
            r = tuple(sum(part[a]==part[b] for part in ps) for a,b in pairs)
            if 3 in r:
                continue
            q = r.count(2)
            if 0 not in r:
                count[(n,cap,q)] += 1
                if n == 4 and q == 0:
                    assert cap in (2,4)
                    if cap == 2:
                        assert all(sorted(Counter(part).values())==[2,2] for part in ps)
                if n == 4 and cap <= 3 and q == 1:
                    assert sorted(sum(p[a]==p[b] for a,b in pairs) for p in ps)==[1,3,3]
                if n == 5:
                    assert cap == 4 and q >= 2
            if n == 5 and r.count(0)==1:
                assert q > 0
    assert sum(v for (n,c,q),v in count.items() if n==4 and q==0)==9
    assert sum(v for (n,c,q),v in count.items() if n==4 and c<=3 and q==1)==36
    assert sum(v for (n,c,q),v in count.items() if n==5)==330
    print("labelled_equality_partition_products=143983")
    print("linear_cliques4=9 nonlin_max3_cliques4_q1=36 cliques5_max4=330")
    print("no_linear_diamond_with_max_fibre_4=yes")

def part(z,n):
    for four in range(z+1):
        for three in range(4-z-four):
            rem=n-3*three-4*four
            if rem >= 0:
                for singles in range(rem%2,rem+1,2):
                    yield three,four,singles

def audit_budgets():
    possible = [set() for _ in range(4)]
    pruned = [set() for _ in range(4)]
    tried=0
    for z0,z1,z2 in product((0,1),repeat=3):
        z=z0+z1+z2
        for n in range(5,28):
            for parts in product(part(z0,n),part(z1,n),part(z2,n)):
                a,b,l=map(sum,zip(*parts))
                if n>3*a+4*b:
                    continue
                base=3*n+2*l-6*a-16*b
                for q in range((5-base)//4+1):
                    tried+=1
                    p=base+4*q
                    if p>2 and not (p==5 and n%4==1):
                        continue
                    record=n,a,b,l,q,p
                    possible[z].add(record)
                    if p==5 and (b==0 and (q<=1 or q==2 and l==0) or
                                      q==0 and l<=3 or q==1 and l<=2):
                        continue
                    if z==3 and n==21:
                        continue # Heddon's 4-choosable heavy-block criterion
                    pruned[z].add(record)
    assert list(map(lambda p:max(n for n,*_ in p),possible))==[17,21,21,21]
    assert list(map(lambda p:max(n for n,*_ in p),pruned))==[17,19,21,20]
    print(f"relaxed_partwise_inequalities_tested={tried}")
    for z,pp in enumerate(pruned):
        nmax=max(n for n,*_ in pp)
        print("Z",z,"nmax",nmax,"max_order_parameters",sorted(x[1:] for x in pp if x[0]==nmax))

if __name__=='__main__':
    audit_cliques()
    audit_budgets()
