#!/usr/bin/env python3
"""Exact center-two slab replay and post-band renewal. No dependencies."""
import argparse, hashlib, struct, time, json

def boundary(i): return 2 if i==0 else 0 if i==2 else i

def plain(R,N):
    used=[{boundary(i)} for i in range(R)]
    ans=[]
    for j in range(1,N):
        block={boundary(j)}
        col=[boundary(j)]
        for i in range(1,R):
            v=0
            while v in block or v in used[i]:
                v+=1
            used[i].add(v); block.add(v); col.append(v)
        ans.append(col)
    return ans

def bitcolumns(R):
    # Before j, all unused v below max(0,j-R) are excluded by the
    # pigeonhole lemma v+i+1<j for each i<R. Keep exact used bits above.
    used=[1<<boundary(i) for i in range(R)]
    j=1
    while True:
        base=max(0,j-R)
        u=boundary(j)
        col=[u]
        block=1<<(u-base)
        for i in range(1,R):
            u=used[i] | block
            b=(u+1)&~u
            v=base+b.bit_length()-1
            used[i] |= b
            block |= b
            col.append(v)
        width=j-base
        # at j+1, pending endpoints >= j+1 from origins <j+1:
        yield j,col,tuple(u>>(width+1) for u in used)
        j+=1
        if j>R: used=[w>>1 for w in used]


def independent():
    R=145
    anchor=868704
    need=(868527,868703)
    pack=struct.Struct("<"+"H"*R)
    h=hashlib.sha256()
    for j,col,pending in bitcolumns(R):
        h.update(pack.pack(*(v-j+R for v in col)))
        if need[0]<=j<=need[1]:
            assert max(col[:119])<=j+59,(j,max(col[:119]))
        if j+1==anchor:
            state=list(pending[119:144])
            break
    expect=["882000010378505","77dffffefc87afa","1ffffa9841da9427","2440de7be256bd8","3dbbf77ff5931306","20000a6cecf9","3effd9537146da50","410906ac8eb925af","7ff6ffffffeea025","8000000000115fda","17ffda0000000001","1e80025ff01fffffe","80000000fe0e80ff","37fffffbffff17f00","10ffe40d5f3edf","7ffef405bfbb0c120","fffffbffdb4a87950","2424786af","ffa0065","1ffffffff82005bf9a","2776b08007d0004005","18894f7ff4fffffffa","5c4d0f7bef7fff","7fffa3b2fb84108000","89b00017ab868aaf13"]
    assert [format(w,"x") for w in state]==expect
    print("ANCHOR",R,anchor,h.hexdigest(),[format(v,"x") for v in state],flush=True)
    start=anchor
    for k,expected in [(15,(3987949,3988137)),(16,(3988138,3988338)),(17,(3988339,3988551))]:
        m=4*k
        run=0;bad=0
        ec=expected[1]
        for j in range(start,ec+1):
            seen=0
            isclean=True
            for r,w in enumerate(state):
                if w%2==0:
                    v=(w|seen)>>m
                    # Number of consecutive 1 bits from the first legal slot.
                    d=m+(v^(v+1)).bit_length()-1
                    assert d<=8*k-1+r
                    w |= 1<<d
                    seen |= 1<<d
                    if r<8 and d>m+3:
                        isclean=False
                state[r]=w//2
            if isclean: run+=1
            else: bad+=1;run=0
            if run==12*(k+1)-3:
                assert (j-run+1,j)==expected
                break
        else:
            raise AssertionError(("missing strip",k))
        print("INDEPENDENT",k,expected,bad,[format(w,"x") for w in state],flush=True)
        state=state[8:]
        start=ec+1

if __name__=="__main__": independent()
