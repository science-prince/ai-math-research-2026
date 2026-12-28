#!/usr/bin/env python3
"""Use actual shifted sets, no conversion from the pre-shift matcher."""
from hashlib import sha256

def positions(w):
    return {i for i in range(16) if (w>>i)&1}

def masks(state):
    return tuple(sum(1<<i for i in S) for S in state)

anchor = (7,28,32,25,2,127,121,7)
state = list(map(positions,anchor))
trace = []
overs = []
expected = [(7,28,32,25,62,67,134,253), (7,28,32,25,2,127,121,388),
            (7,28,32,25,62,67,134,25), (7,28,32,25,2,127,121,182),
            (7,28,32,25,62,67,134,112), anchor]
for t in range(720):
    assert {len(S)%2 for S in state} == {(t+1)%2}
    old, chosen = state, set()
    state = []
    for S in old:
        nxt = {j-1 for j in S if j>0}
        if 0 not in S:
            d=4
            while d in chosen or d in nxt:
                d+=1
            assert d<=8
            chosen.add(d)
            nxt.add(d)
        state.append(nxt)
    row = masks(state)
    assert all(w<512 for w in row)
    if t%120==119:
        assert row==expected[t//120]
    if 8 in chosen:
        overs.append(t)
    trace.extend(row)
assert masks(state)==anchor and overs[0]==7 and len(overs)==160
print("shift-first exact return 720, first excess step 7, excess steps:",len(overs))
print("phase8 last row mask",sum(1<<i for i in positions(trace[8*8-1])))
print("trace SHA256",sha256(b''.join(x.to_bytes(2,'little') for x in trace)).hexdigest())
