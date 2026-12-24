
"""Independent finite corroboration for Hennessey §9.3; run python3 -B Replay.py.
No source downloads or external libraries. The algebraic proof is separate."""
from math import lcm
from hashlib import sha256

def bit_step(s,inc,width):
    chosen=0
    mask=(1<<width)-1
    protected=(1<<inc)-1
    out=[]
    for x in s:
        y=x>>1
        if not x&1:
            eligible=mask & ~(chosen|y|protected)
            assert eligible
            j=eligible & -eligible
            chosen |= j
            y |= j
        out.append(y)
    return tuple(out)

def row_word(x,width):
    return tuple((x>>i)&1 for i in range(width))

def finite_step(s,inc):
    """Literal shift, then scan columns left to right with a list of used slots."""
    out=[]
    taken=set()
    for u in s:
        v=list(u[1:])+[0]
        if u[0]==0:
            j=next(j for j in range(inc,len(u)) if v[j]==0 and j not in taken)
            assert not v[j] and j not in taken
            v[j]=1
            taken.add(j)
        out.append(tuple(v))
    return tuple(out)

def scheduler_track(r,t,width,mate=False):
    """A direct perfect matching on the integer line, no state transitions."""
    out=[0]*width
    for x in range(t-r,t):
        positive=(x%(2*r)<r) != mate
        if positive:
            j=x+r-t
            assert j>=0 and j<r
            out[j]=1
    return tuple(out)

def fit_words(s,width):
    return tuple(row_word(x,width) for x in s)

def common_trace(r,inc,width):
    a=(0,(1<<r)-1,0)
    initial=a
    b=fit_words(a,width)
    visited=set()
    period=2*r*(r+1)
    for t in range(period):
        assert a not in visited
        visited.add(a)
        assert b == fit_words(a,width)
        assert b == tuple(scheduler_track(s,t,width,m) for s,m in
                              ((r,False),(r,True),(r+1,False)))
        a=bit_step(a,inc,width)
        b=finite_step(b,inc)
    assert a==initial and b==fit_words(initial,width)
    return period

def detect(initial, inc, width, limit):
    state=initial
    seen={}
    trace=[]
    while state not in seen:
        assert len(trace)<limit
        assert all(a < 1<<width for a in state)
        seen[state] = len(trace)
        trace.append(state)
        next_state=bit_step(state,inc,width)
        assert fit_words(next_state,width)==finite_step(fit_words(state,width),inc)
        state = next_state
    return seen[state],len(trace)-seen[state],trace

def source_figure():
    # Figure 14 (the PDF's printed page 29). Listed from top to bottom.
    # Transcribed as 11 printed columns, padded by zeros to the 16-column model.
    original=(15,0,120,31,42,5,50,1)
    expected=(7,16,188,15,85,2,57,0)
    before=original[::-1]
    assert bit_step(before,4,16)==expected[::-1]
    assert finite_step(fit_words(before,11),4)==fit_words(expected[::-1],11)
    assert bit_step(before,3,16)!=expected[::-1]
    # A content hash on the exact printed figures, least-significant-bit first.
    rows=fit_words(original,11)+fit_words(expected,11)
    return sha256(bytes(b for row in rows for b in row)).hexdigest()

def run():
    print("Figure14",source_figure(),"88 initial + 88 final bits")
    literal=geometry=0
    for n in range(1,37):
        r=n+1
        literal+=common_trace(r,n,2*n+3)
        geometry+=common_trace(n,n-1,2*n+3)
        m=8*n*(4*n+1)
        if n%3==1:
            assert m%(2*r*(r+1))!=0
    print("Exact periodic transitions, both algorithms and direct crossings:",
          literal,"literal,",geometry,"geometrically aligned")
    # Corroborate the independent, previously posted all-zero n=10 observation.
    b,p,trace=detect((0,0,0),10,23,1000)
    assert (b,p,trace[b])==(109,264,(1,2047,2042))
    assert 3280%p!=0
    b2,p2,tr2=detect((0,0,0),9,23,1000)
    assert p2==220 and 3280%p2!=0
    print("Prior all-zero D(3,10) report independently replayed:",
          b,p,trace[b],"; aligned",b2,p2,tr2[b2])
    # Any number of exact adjacent pairs, with widths r through r+q-1.
    for r in (2,4,8):
        q=4
        width=2*r+2*q
        seed=tuple(v for j in range(q) for v in (0,(1<<(r+j))-1))
        period=lcm(*(2*(r+j) for j in range(q)))
        state=seed
        for t in range(period):
            assert all(a!=seed for a in [state]) or t==0
            direct=tuple(scheduler_track(r+j,t,width,b)
                         for j in range(q) for b in (False,True))
            assert fit_words(state,width)==direct
            cols=[sum(m>>i&1 for m in state) for i in range(width)]
            assert cols==[sum(i<r+j for j in range(q)) for i in range(width)]
            state=bit_step(state,r-1,width)
        assert state==seed
        print("Aligned D(8, radius)",r,"least joint period",period)
if __name__=="__main__":
    run()
