"""Verify the continuous prefix of the four-worker dual sweep log."""
import json,hashlib,sys
records=[json.loads(s) for s in sys.stdin if s.strip()]
if not records: raise RuntimeError("empty log")
head,*queue=records
assert head==dict(begin=10**10+1,end=10**11+1,chunks=18,variants=2,max_workers=4,stop_s=1180)
expected=list(range(head['begin'],head['end'],5*10**9))
by={}; summary=None
for r in queue:
    if 'complete_pairs' in r:
        assert summary is None
        summary=r
        continue
    i,typ,status=r['i'],r['typ'],r['status']
    assert 0<=i<len(expected) and typ in ('DFS','BFS')
    assert (i,typ) not in by
    by[i,typ]=r
    assert status in ('ok','deadline','not_started','error')
    if status!='ok': continue
    lo,hi=expected[i],expected[i]+5*10**9
    assert [lo,hi]==[r['lo'],r['hi']]
    first=lo+(1-lo)%24
    n=(hi-first+23)//24
    assert [r['blocks'],r['totals'][0]]==[(n+10**6-1)//10**6,n]
    assert first%24==1 and lo<=first<lo+24 and hi<=first+24*n<hi+24
    _,p,f,u=r['totals']
    assert 0<=u<=f<=p<=n and u==0
    assert len(bytes.fromhex(r['digest']))==32
pairs=[]; manifest=[]
for i in range(len(expected)):
    a,b=(by.get((i,t),{}) for t in ('DFS','BFS'))
    if a.get('status')!='ok' or b.get('status')!='ok':continue
    for k in ('lo','hi','blocks','totals','digest'):assert a[k]==b[k]
    pairs.append(i)
    manifest.append([i,a['lo'],a['hi'],a['blocks'],*a['totals'],a['digest']])
n=0
while n in pairs:n+=1
rows=manifest[:n]
assert all(a[2]==b[1] for a,b in zip(rows,rows[1:]))
assert not rows or [rows[0][1],rows[-1][2]]==[head['begin'],expected[n-1]+5*10**9]
if summary:
    assert len(by)==len(expected)*2
    assert summary['complete_pairs']==pairs
    assert summary['prefix_end']==(rows[-1][2] if rows else head['begin'])
    assert summary['shard_total']==len(expected)
totals=[sum(r[j] for r in rows) for j in range(3,8)]
dig=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
print('launch metadata valid; final summary',bool(summary),'paired shard indices',pairs)
print('paired contiguous interval',head['begin'],rows[-1][2] if rows else head['begin'])
print('aggregate blocks, candidates, primes, after prefilter, unresolved',totals)
print('aggregate paired manifest SHA-256',dig)
