#!/usr/bin/env python3
"""Replay strong nine-core certificates independently from their literal triangle triples."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

C11=list(combinations(range(11),2))
ID={edge:k for k,edge in enumerate(combinations(range(9),2))}
FULL=(1<<512)-1

def check_case(record):
    code=int(record["code"])
    packs=record["archive"]
    spent=[0]*512
    global_stats={"packs":0,"rectangles":0,"profiles":0,"two_cover_rejects":0}
    def old_beats(u,v):
        return ((code>>ID[(u,v)])&1) if u<v else not old_beats(v,u)
    def old_arc(u,v):
        return (u,v) if old_beats(u,v) else (v,u)

    for rec in packs:
        trip=[tuple(sorted(t)) for t in rec["p"]]
        assert len(trip)==15 and all(len(t)==len(set(t))==3 and 0<=t[0]<t[2]<=10 for t in trip)
        E=[(a,b) for t in trip for a,b in combinations(t,2)]
        assert len(set(E))==45
        left=set(C11)-set(E)
        assert len(left)==10 and sorted(sum(u in e for e in left) for u in range(11))==[0]+[2]*10
        double=[t[0] for t in trip if t[1:]==(9,10)]
        assert len(double)<=1
        p=double[0] if double else None
        singles=[[old_arc(a,b) for a,b,q in trip if q==k and b<9] for k in (9,10)]
        free=[sorted(u for u in range(9) if (u,k) in left) for k in (9,10)]
        U=[]
        for L,F in zip(singles,free):
            assert len(L)==(3 if double else 4)
            group=set(sum([list(t) for t in L],[]))
            assert len(group)==2*len(L)
            tail=set(F)|set(double)
            assert group.isdisjoint(tail) and group|tail==set(range(9))
            all_signs=[0]
            for src,dst in L:
                all_signs=[v|w for v in all_signs for w in (0,1<<dst,(1<<src)|(1<<dst))]
            assert len(all_signs)==3**len(L)
            U.append([(s,sum(1<<(s|b) for b in all_signs))
                      for s in range(512) if not (s&~sum(1<<u for u in tail))])
        for a,b,c in trip:
            if c<9:
                assert len({old_beats(a,b),old_beats(b,c),old_beats(c,a)})==2
        def exact_leave(z,w,d):
            def arrow(a,b):
                if b<9: return old_beats(a,b)
                if a==9 and b==10: return d
                return not ((z if b==9 else w)>>a&1)
            into=[[] for _ in range(11)]
            out=[[] for _ in range(11)]
            for a,b in left:
                if not arrow(a,b): a,b=b,a
                out[a].append(b)
                into[b].append(a)
            paths=[(1<<a)|(1<<v)|(1<<b)
                   for v in range(11) for a in into[v] for b in out[v]]
            if not paths: return False
            # Only these three vertices can be in a two-vertex transversal.
            for a in range(11):
                if not(paths[0]>>a&1): continue
                residual=(1<<11)-1
                for pth in paths:
                    if not(pth>>a&1):
                        residual&=pth
                if residual:
                    return False
            return True
        good=False
        a,b=rec["a"],rec["b"]
        assert 0<=a<=b<512 and (spent[a]>>b&1)==0
        R=0
        for x,X in U[0]:
            for y,Y in U[1]:
                if p is not None and (x^y)>>p&1: continue
                global_stats["profiles"]+=1
                if not exact_leave(x,y,0) or ((9,10) in left and not exact_leave(x,y,1)):
                    global_stats["two_cover_rejects"]+=1
                    continue
                R+=1
                good|=bool(X>>a&1 and Y>>b&1)
                W=X
                while W:
                    B=W&-W
                    spent[B.bit_length()-1]|=Y
                    W^=B
                W=Y
                while W:
                    B=W&-W
                    spent[B.bit_length()-1]|=X
                    W^=B
        # A selected seed is in its forward rectangle, not merely covered accidentally
        # by a prior geometry or a swapped root.
        assert good
        assert R==rec["rect"],(code,R,rec["rect"])
        global_stats["rectangles"]+=R
        global_stats["packs"]+=1
    assert all((spent[a]|((1<<a)-1))==FULL for a in range(512))
    assert len(packs)==record["cert"] and record["passed"]
    return dict(code=code, stratum=record["stratum"], index=record["index"],
                covered=131328, **global_stats)

def main():
    arg=argparse.ArgumentParser()
    arg.add_argument("trace",nargs="?",default="-")
    p=arg.parse_args()
    lines=sys.stdin if p.trace=="-" else Path(p.trace).open()
    seen=set()
    totals={"cores":0,"packs":0,"covered":0,"rectangles":0,"profiles":0,"two_cover_rejects":0}
    for line in lines:
        r=json.loads(line)
        if "archive" not in r: continue
        key=(r["stratum"],r["index"],r["code"])
        assert key not in seen
        seen.add(key)
        z=check_case(r)
        for k in totals:
            totals[k]+=z[k] if k!="cores" else 1
        print(json.dumps(z,sort_keys=True),flush=True)
    assert totals["cores"]>0
    print(json.dumps(totals,sort_keys=True),flush=True)
if __name__=="__main__": main()

