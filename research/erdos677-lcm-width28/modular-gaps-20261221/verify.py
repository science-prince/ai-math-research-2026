from math import prod, isqrt
ROWS = """
5 11:5,6
6 13:6,7
7 17:7,10 23:8,15
8 17:8,9 19:8,11
9 19:9,10 23:9,14
10 23:10,13 31:10,21
11 23:11,12 37:14,23
12 29:12,17 31:12,19 37:12,25
13 29:13,16 31:14,17 37:17,20
14 29:14,15 31:14,17 37:14,23
15 31:15,16 41:15,26
16 37:16,21 41:17,24 43:16,27
17 37:17,20 41:18,23 43:19,24 47:20,27
18 37:18,19 41:20,21 43:18,25
19 41:19,22 43:20,23 71:33,38 61:21,40
20 41:20,21 43:20,23 47:20,27
21 43:21,22 47:22,25 53:21,32
22 47:23,24 53:23,30 61:25,36 59:22,37
23 47:23,24 53:24,29 67:29,38 59:23,36
24 53:25,28 59:28,31 61:27,34 71:30,41
25 53:25,28 61:29,32 59:29,30 67:30,37 71:25,46
26 53:26,27 59:26,33 61:30,31 67:27,40
27 59:29,30 61:28,33 67:31,36 71:34,37
28 59:28,31 61:28,33 67:28,39 83:36,47
"""
def prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))
def bounds(k):
    out=[]
    for p in range(2,k):
        if not prime(p): continue
        xs = [p]
        while xs[-1]*p<k: xs.append(xs[-1]*p)
        es=[sum(max(0,sum((r+j)%t==0 for j in range(1,k+1))-1) for t in xs)
            for r in range(xs[-1])]
        out.append((p,max(es)-min(es)))
    return out
def pool(k):
    A={(1,1)}
    for p,h in bounds(k):
        A={(a*p**max(-e,0),b*p**max(e,0)) for a,b in A for e in range(-h,h+1)}
    return {(a,b) for a,b in A if b>a}
def rows():
    for line in ROWS.strip().splitlines():
        ks,*raw=line.split()
        yield int(ks),[(int(s),tuple(map(int,ds.split(',')))) for s,ds in (v.split(':') for v in raw)]
def verify():
    assert [k for k,r in rows()]==list(range(5,29))
    for k,R in rows():
        assert len({q for q,D in R})==len(R)
        A=pool(k); counts=[len(A)]
        for q,D in R:
            assert prime(q) and q>2*k and len(D)==len(set(D))
            assert all(k<=d<=q-k for d in D)
            B=[prod(range(i+1,i+k+1))%q for i in range(q)]
            equations=[(B[(n+d)%q],B[n]) for d in D for n in range(q)]
            A={(a,b) for a,b in A if any((a*x-b*y)%q==0 for x,y in equations)}
            counts.append(len(A))
        assert not A,(k,A)
        print(k,*counts,'CRT', prod(len(D) for q,D in R),prod(q for q,D in R))
if __name__=='__main__': verify()
