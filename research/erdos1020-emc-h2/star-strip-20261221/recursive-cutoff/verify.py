#!/usr/bin/env python3
"""Exact cutoffs for a sufficient Erdős1020 H2 star induction; no floats."""
import argparse
from math import comb, prod
from hashlib import sha256

def cutoff_row(s, max_rank):
    """Untrusted generator: binary search on the binomial ratio."""
    t = (5*s+4)//2
    row = []
    for l in range(2, max_rank):
        low = max(t, l*(s+1))
        w, c = l*(s+1), (2*l+1)*s+l
        def gate(y):
            return w*comb(y,l) <= c*comb(y-s,l)
        # If y-s-l+1 >= 4*l*s, the ratio is <= (1+1/(4*l))^l <= 4/3;
        # c/w >= (2*s+1)/(s+1) >= 3/2 (s>=1).
        hi = max(low, (4*l+1)*s + l)
        while low < hi:
            mid = (low+hi)//2
            if gate(mid):
                hi = mid
            else:
                low = mid+1
        row.append(low)
        t = low+s+1
    return row

def check_row(s, row):
    """Independent endpoint certificate: falling products, not comb nor search."""
    t = (5*s+4)//2
    for l,y in enumerate(row,2):
        floor = max(l*(s+1),t)
        assert y >= floor >= s+l
        left, right = l*(s+1), (2*s+1)*l+s
        def comparison(z):
            return left*prod(range(z-l+1,z+1)) <= right*prod(range(z-s-l+1,z-s+1))
        assert comparison(y), (s,l,y)
        assert y == floor or not comparison(y-1), (s,l,y)
        t = y+s+1

def count_table(rows, ranks=(5,16,32,64,128)):
    counts = {r: [0,0,0] for r in ranks if r>=5}
    for s,row in rows.items():
        for l,y in enumerate(row,2):
            r = l+1
            if r<5:
                continue
            t = y+s+1
            old = s+((1443+(1559+s)//s)*s*l+999)//1000
            top = s+(3*s*l-1)//2
            # Explicitly verify both strict official H2 bounds and old/new order.
            assert r*(s+1) < t <= old <= top, (r,s,t,old,top)
            assert 2*top < 2*s+3*s*l <= 2*(top+1)
            assert 1000*(old-1-s)<(1443+(1559+s)//s)*s*l<=1000*(old-s)
            for bound, n in counts.items():
                if r<=bound:
                    n[0] += old-t
                    n[1] += top-t+1
                    n[2] += top-r*(s+1)
    return counts

def main():
    p=argparse.ArgumentParser()
    output=p.add_mutually_exclusive_group()
    output.add_argument('--lean', action='store_true')
    output.add_argument('--csv', action='store_true')
    output.add_argument('--check-csv', metavar='FILE', help='check a supplied CSV without running the generator')
    p.add_argument('--smin',type=int,default=40)
    p.add_argument('--smax',type=int,default=299)
    p.add_argument('--rank',type=int,default=128)
    a=p.parse_args()
    assert 40<=a.smin<=a.smax<=299 and 3<=a.rank<=128
    if a.check_csv:
        with open(a.check_csv,encoding='ascii') as f:
            data=[list(map(int,line.split(','))) for line in f.read().splitlines()]
        assert [r[0] for r in data]==list(range(a.smin,a.smax+1))
        assert all(len(r)==a.rank-1 for r in data)
        rows={s:[t-s-1 for t in ts] for s,*ts in data}
    else:
        rows={s:cutoff_row(s,a.rank) for s in range(a.smin,a.smax+1)}
    for s,row in rows.items():
        check_row(s,row)
    if a.lean:
        print('namespace E1020.BucketExact')
        print('set_option maxHeartbeats 0')
        print('set_option maxRecDepth 32768')
        for s,row in rows.items():
            print(f'theorem row{s} : RowOK {s} 2 (baseN {s}) {row} := by decide')
            print(f'#print axioms row{s}')
        print('end E1020.BucketExact')
        return
    ranks=sorted({5,16,32,64,128,a.rank} & set(range(5,a.rank+1)))
    counts=count_table(rows,ranks)
    csv='\n'.join(f'{s},'+','.join(str(y+s+1) for y in row) for s,row in rows.items())+'\n'
    if a.csv:
        print(csv,end='')
        return
    print('r_max,extra,new_covered,all_H2')
    for r,(extra,covered,total) in counts.items():
        print(r,extra,covered,total,sep=',')
    print('csv: s then T_3...T_rank; sha256='+sha256(csv.encode()).hexdigest())
    for r,s in ((5,40),(5,299),(10,299),(16,40),(128,40),(128,299)):
        if s in rows and r<=a.rank:
            l=r-1
            t=rows[s][r-3]+s+1
            old=s+((1443+(1559+s)//s)*s*l+999)//1000
            top=s+(3*s*l-1)//2
            print(f'r={r}, k={s+1}: cutoff={t}, old={old}, top={top}, extra={old-t}')

if __name__=='__main__':
    main()
