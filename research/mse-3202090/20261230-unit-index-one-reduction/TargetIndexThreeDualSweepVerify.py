"""Audit the targeted continuation against the frozen original DFS row.

Input is a JSON object with baseline and target log contents as strings.
"""
import hashlib,json,sys
packet=json.load(sys.stdin)
old=[json.loads(line) for line in packet['baseline'].splitlines() if line]
tar=[json.loads(line) for line in packet['target'].splitlines() if line]
spans=[[80000000001,85000000001],[85000000001,88448270254]]
assert tar[0]=={"target_spans":spans,"workers":3,"budget_s":240}
assert old[-1]['prefix_end']==spans[0][0]
reused=tar[1]['reused_DFS_from_previous_run']
prevs=[r for r in old if r.get('i')==14 and r.get('typ')=='DFS' and r.get('status')=='ok']
assert prevs==[reused]
rows={(0,'DFS'):reused}
for r in tar[2:-1]:
    k=(r['i'],r['typ'])
    assert k not in rows and r['status']=='ok'
    rows[k]=r
assert set(rows)=={(0,'DFS'),(0,'BFS'),(1,'DFS'),(1,'BFS')}
data=[]
for j,(lo,hi) in enumerate(spans):
    a,b=rows[j,'DFS'],rows[j,'BFS']
    for field in ('lo','hi','blocks','totals','digest'): assert a[field]==b[field]
    assert [lo,hi]==[a['lo'],a['hi']]
    o=lo+(1-lo)%24;n=(hi-o+23)//24
    assert lo<=o<lo+24 and o%24==1 and hi<=o+24*n<hi+24
    assert a['blocks']==(n+999999)//1000000
    assert a['totals'][0]==n and 0==a['totals'][3]<=a['totals'][2]<=a['totals'][1]<=n
    assert len(bytes.fromhex(a['digest']))==32
    data.append([j,lo,hi,a['blocks'],*a['totals'],a['digest']])
assert spans[0][1]==spans[1][0]
digest=hashlib.sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest()
a=tar[-1]
assert a['confirmed_pairs']==data and a['continuous_end']==spans[-1][1]
assert a['complete'] and a['manifest']==digest and a['elapsed']<240
print('paired half-open interval',spans[0][0],spans[-1][1])
print('totals: blocks, candidates, primes, after prefilter, residues',*[sum(x[i] for x in data) for i in range(3,8)])
print('manifest SHA-256',digest)
