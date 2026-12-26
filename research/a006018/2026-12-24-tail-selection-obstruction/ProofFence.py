"""Exact seed-4 obstruction. No network. Run python3 -B (no -O)."""
from array import array
"""Construct and verify a two-sided greedy tail with the exact center-2 rows 0--11.
This is NOT the tail selected by the true center-2 finite prefix above row 11.
Run python3 -B ProofFence.py with assertions enabled.
"""
from math import isqrt

def divisors(n):
    out = {m for i in range(1, isqrt(n) + 1) if n % i == 0
           for m in (i, n//i)}
    return sorted(out)

def period(word):
    n = len(word)
    return next(t for t in divisors(n) if word[:-t] == word[t:])

def mask_certificate(seed, rows, B=96):
    # Input union exact for all columns via a prefix and a periodic tail.
    L, P, old = 0, 1, [0]
    full = (1<<B)-1
    rec = []
    for d in range(rows+1):
        s = full
        out, word, seen = [], array('h'), {}
        while True:
            i = len(word)
            # Never start a cycle at the one-time non-mex corner.
            if i>(seed if d==0 else 0) and i>=L and (i-L)%P==0:
                if s in seen:
                    A, Q = seen[s], i-seen[s]
                    break
                seen[s] = i
            w = old[i if i<L else L+(i-L)%P]
            u = ~(s|w)
            if not d or not i:
                idx=max(i,d)
                v=seed if idx==0 else (0 if idx==seed else idx)
                b=1<<(B+v-i)
            else:
                b=u&-u
            s |= b
            assert s&1
            s >>= 1
            out.append(w|b)
            word.append(b.bit_length()-1-B)
            assert i < 2_000_000,d
        p, T = period(word[A:A+Q]), period(out[A:A+Q])
        E = A
        while E and out[E-1] == out[E-1+T]:
            E-=1
        rec.append((A,Q,p,E,T))
        L,P,old = E,T,out[:E+T]
    return rec

def direct_certificate(seed, records):
    # Independent generator: true absolute output sets and literal mex;
    # neither bit offsets, cycle discovery, nor their cached states are reused.
    M = max(A+2*Q for A,Q,*_ in records) + 1
    C, column = [], [set() for _ in range(M)]
    L,P=0,1
    tails = []
    for d,(A,Q,p,E,T) in enumerate(records):
        assert A>=L and Q%P==0
        assert d!=0 or A>0
        U, w, S = set(), [], []
        frontier = 0
        before, after = None, None
        for i in range(M):
            if i in (A,A+Q):
                cut = i-A
                assert all(v in U for v in range(cut))
                z = frozenset(v-i for v in U if v>=cut)
                if i==A: before=z
                else: after=z
            y = frontier
            if not d or not i:
                idx=max(i,d)
                y=seed if idx==0 else (0 if idx==seed else idx)
            else:
                while y in U or y in column[i]:
                    y += 1
            U.add(y)
            column[i].add(y)
            w.append(y-i)
            S.append(frozenset(v-i for v in column[i]))
            while frontier in U:
                frontier += 1
        assert before==after and before is not None
        # Repeat after translation is exact for all future inputs because the
        # previous-row union is already certified (A>=L and Q a multiple of P).
        assert w[A:A+Q]==w[A+Q:A+2*Q]
        assert S[A:A+Q]==S[A+Q:A+2*Q]
        assert period(w[A:A+Q])==p and period(S[A:A+Q])==T
        assert all(S[i]==S[i+T] for i in range(E,A))
        L,P=E,T
        C.append(w)
        tails.append(S)
    return C,tails



from math import isqrt
from itertools import product
def pOf(w):
    return next(p for p in range(1,len(w)+1) if len(w)%p==0 and w[:-p]==w[p:])
def compress(w):
    return w[:pOf(w)]
def auto(upper,radius):
    P=len(upper);width=(1<<(radius+1))-2
    # Exact tail of every realization from a pending matching state.
    seenStates=set()
    got=set()
    for initial in range(1<<radius):
        s=initial
        seen={}
        w=[]
        while len(w)<100000:
            i=len(w)
            if i%P==0:
                if s in seen:
                    a=seen[s]
                    q=len(w)-a
                    w=w[a:]
                    new=w.copy()
                    for j,d in enumerate(w):
                        if d:
                            t=(j+d)%q
                            assert new[t]==0
                            new[t]=-d
                    assert all(d!=0 for d in new)
                    new=tuple(compress(new))
                    if new not in got:
                        got.add(new)
                        yield new
                    break
                if s in seenStates:break
                seen[s]=i
            if s&1:
                w.append(0)
                s>>=1
                continue
            avail=width & ~(s|upper[i%P])
            if not avail:break
            b=avail&-avail
            w.append(b.bit_length()-1)
            s=(s|b)>>1
        seenStates.update(seen)

def upd(upper,row):
    P=len(upper);Q=len(row)
    from math import lcm
    L=lcm(P,Q)
    return tuple(compress(tuple(upper[i%P]|(1<<row[i%Q]) if row[i%Q]>0 else upper[i%P] for i in range(L))))
def rangeOf(w):return max(map(abs,w))

def sat(h):
    return ((1<<(h+1))-2,)


def actual_target():
    from math import lcm
    records=mask_certificate(2,11)
    C,columns=direct_certificate(2,records)
    anchor=max(r[0] for r in records)
    Q=lcm(*[r[2] for r in records])
    A=(anchor+Q-1)//Q*Q
    words=[tuple(C[d][A:A+r[2]]) for d,r in enumerate(records)]
    U11=tuple(compress(tuple(sum(1<<word[i%len(word)] for word in words if word[i%len(word)]>0) for i in range(Q))))
    print("actual center2 phase",A,"row periods",[len(w) for w in words],"positive input",len(U11),flush=True)
    state=[0,0,0,0]
    for row12 in auto(U11,7):
      state[0]+=1
      U12=upd(U11,row12)
      for row13 in auto(U12,1+max(6,rangeOf(row12))):
        state[1]+=1
        U13=upd(U12,row13)
        for row14 in auto(U13,1+max(6,rangeOf(row12),rangeOf(row13))):
          state[2]+=1
          U14=upd(U13,row14)
          if U14==sat(7):continue
          for row15 in auto(U14,1+max(6,rangeOf(row12),rangeOf(row13),rangeOf(row14))):
            state[3]+=1
            if 16%len(row15):
              words+= [row12,row13,row14,row15]
              print("FOUND",state,[len(w) for w in words],flush=True)
              return words
    print("NO",state,flush=True)

def verify(words):
    from math import lcm
    count=0
    tested=0
    phase_periods=[]
    for i,w in enumerate(words):
        # This verifier uses no pending-endpoint transitions from generation.
        # It checks the original stable rank inequality on the literal offsets.
        R=max(map(abs,w))
        P=lcm(*map(len,words[:i+1]))
        phase_periods.append(P)
        assert len(w)==pOf(w)
        for x in range(P):
            dx=w[x%len(w)]
            assert w[(x+dx)%len(w)] == -dx
            blocked={v[x%len(v)] for v in words[:i]}
            assert len(blocked)==i and dx not in blocked
            for d in range(-R,dx):
                if d not in blocked:
                    assert d+w[(x+d)%len(w)]<0
                    tested+=1
            # d<-R is automatically exhausted because f(x+d)<=x+d+R<x.
            count+=1

    assert [len(w) for w in words[7:12]] == [8,8,10,60,60]
    P=lcm(*map(len,words[:7]))
    for x in range(P):
        assert {w[x%len(w)] for w in words[:7]}==set(range(-3,4))

    assert [len(w) for w in words[12:]] == [84,84,588,7056]
    b=next(x for x in range(len(words[14])) if words[14][x]==8)
    row15=words[15]
    d=next(x for x in range(len(row15)) if row15[x]!=row15[(x+16)%len(row15)])
    print("CERTIFIED",count,"row phases,",tested,"unblocked greedy comparisons,",phase_periods)
    print("row14 x",b,"offset",words[14][b],
          "row15 16-shift mismatch",d,row15[d],row15[d+16])

    actual=mask_certificate(2,15)
    _,U=direct_certificate(2,actual)
    assert actual[14][3:]==(134,1) and U[14][134]==set(range(-7,8))
    assert actual[15][2]==16
    print("Actual symmetric center-2 seed, independent absolute mex:")
    print("row14 closes radius 7 at column 134 and row15 least period is 16.")

if __name__ == '__main__':
    words=actual_target()
    assert words is not None
    verify(words)
