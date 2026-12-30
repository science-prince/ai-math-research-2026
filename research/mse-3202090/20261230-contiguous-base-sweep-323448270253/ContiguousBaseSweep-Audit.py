"""Audit actual contiguous DFS+BFS coordinator logs, never counting unpaired blocks."""
import base64,gzip,hashlib,json,sys

LO=238448270254
W=5_000_000_000
EXPECTED={
 "DFS":"a3fb38f98bf08d5bf5a6232bbde669be6219047ec13932a011475105190e4f6e",
 "BFS":"23f15b4cf66aa69bd2d01888803922f839baf1cefde2eca3f5cf0fcc2df62e6a",
}
all_rows=[json.loads(ln) for ln in sys.stdin if ln.strip()]
assert all_rows and all_rows[0]["kind"]=="begin" and all_rows[-1]["kind"]=="end"
beg,end=all_rows[0],all_rows[-1]
assert (beg["lo"],beg["hi"],beg["shard_width"],beg["shards"])==(LO,LO+18*W,W,18)
assert beg["workers"]==4 and beg["hard_limit_s"]==1180
assert beg["source_sha256"]==EXPECTED
assert 0<=end["elapsed_s"]<=1180
launched=set()
engines,pairs={},{}
active=set()
phases=[]
last_time=0
for a in all_rows[1:]:
    kind=a["kind"]
    assert a.get("elapsed_s",last_time)>=last_time
    last_time=a.get("elapsed_s",last_time)
    if kind=="launch":
        i=a["i"]
        assert i==len(launched) and i not in launched
        assert (a["lo"],a["hi"])==(LO+i*W,LO+(i+1)*W)
        launched.add(i)
        for typ in EXPECTED:active.add((i,typ))
        assert len(active)<=4
    elif kind=="engine":
        i,typ=a["i"],a["engine"]
        assert (i,typ) in active and (i,typ) not in engines
        active.remove((i,typ))
        assert (a["lo"],a["hi"])==(LO+i*W,LO+(i+1)*W)
        raw=gzip.decompress(base64.b64decode(a["stdout_gz"]))
        error=gzip.decompress(base64.b64decode(a["stderr_gz"]))
        if a["exit"]!=0:
            engines[(i,typ)]=None
            continue
        assert not error and b"UNRESOLVED " not in raw
        z=json.loads(raw)
        assert (z["lo"],z["hi"],z["nBlocks"],z["digest"])==(a["lo"],a["hi"],a["nBlocks"],a["digest"])
        ts=z.get("totals",z.get("total"))
        assert ts==a["totals"] and ts[-1]==0 and 0<=ts[2]<=ts[1]<=ts[0]
        assert ts[0]==(a["hi"]-2)//24-(a["lo"]-2)//24
        if typ=="DFS":
            g=a["lo"]+(1-a["lo"])%24
            cnt=[0,0,0,0]
            rows=z["blocks"]
            assert len(rows)==z["nBlocks"]
            for k,r in enumerate(rows):
                b,n,prime,pre,op=r
                assert b==g and 0<n<=10**6
                assert k==len(rows)-1 or n==10**6
                assert 0<=op<=pre<=prime<=n and b+24*(n-1)<a["hi"]
                g+=24*n
                for h,v in enumerate(r[1:]):cnt[h]+=v
            assert 0<=g-a["hi"]<24 and cnt==ts
            assert hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()==z["digest"]
        engines[(i,typ)]=(a["lo"],a["hi"],a["nBlocks"],ts,a["digest"])
    elif kind=="pair":
        i=a["i"]
        assert i not in pairs
        evidence=(a["lo"],a["hi"],a["nBlocks"],a["totals"],a["digest"])
        assert engines[(i,"DFS")]==engines[(i,"BFS")]==evidence
        pairs[i]=evidence
        L=0
        while L in pairs:L+=1
        assert a["prefix_end_exclusive"]==LO+L*W
    elif kind in ("halt","exception","end"):
        phases.append(kind)
    else:
        raise AssertionError(kind)
L=0
while L in pairs:L+=1
assert end["matched"]==sorted(pairs) and end["prefix_end_exclusive"]==LO+L*W
assert end["launched"]==len(launched) and end["planned"]==18
assert end["reason"]!="planned-end" or len(pairs)==18
assert phases[-1]=="end"
totals=[sum(pairs[i][3][j] for i in range(L)) for j in range(4)]
manifest=json.dumps([pairs[i] for i in range(L)],separators=(',',':')).encode()
print(json.dumps({
 "kind":"verified-contiguous-prefix","lo":LO,"hi":LO+L*W,
 "through_inclusive":LO+L*W-1,"paired_prefix":L,"later_uncredited_pairs":sorted(i for i in pairs if i>=L),
 "total_blocks":sum(pairs[i][2] for i in range(L)),"totals":totals,
 "canonical_manifest_sha256":hashlib.sha256(manifest).hexdigest(),
 "stop_reason":end["reason"],"elapsed_s":end["elapsed_s"],
 "uncounted_launched_shards":sorted(i for i in launched if i>=L),"pending_engines_at_end":sorted(active)
},separators=(',',':')))
