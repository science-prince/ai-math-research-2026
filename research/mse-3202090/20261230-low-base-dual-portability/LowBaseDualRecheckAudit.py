"""Audit actual low-range dual replay and its relation to the historic interval."""
import hashlib,json,sys
a0,ra,rb,last=[json.loads(l) for l in sys.stdin if l.strip()]
lo,hi=25,1000000001
assert (a0["begin"],a0["end"],a0["workers"])==(lo,hi,2)
assert a0["hard_limit_s"]<=90 and last["elapsed_s"]<=90 and last["pair_match"] is True
assert (ra["engine"],rb["engine"])==("DFS","BFS")
assert ra["exit"]==rb["exit"]==0 and not ra["stderr"] and not rb["stderr"]
a,b=json.loads(ra["stdout"]),json.loads(rb["stdout"])
assert (a["lo"],a["hi"],a["nBlocks"],a["digest"],a["totals"])==(lo,hi,b["nBlocks"],b["digest"],b["total"])
assert (b["lo"],b["hi"])==(lo,hi)
rows=a["blocks"]
assert len(rows)==a["nBlocks"]==42
assert hashlib.sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()==a["digest"]
grid=lo+(1-lo)%24
assert grid==25
t=[0,0,0,0]
for j,(base,slots,primes,post,left) in enumerate(rows):
    assert base==grid and 0<slots<=10**6
    assert slots==10**6 or j+1==len(rows)
    assert 0==left<=post<=primes<=slots and base+24*(slots-1)<hi
    grid+=24*slots
    for k,x in enumerate((slots,primes,post,left)):t[k]+=x
assert 0<=grid-hi<24 and t==a["totals"] and t[0]==41666666
print(json.dumps({"lo":lo,"hi":hi,"nBlocks":len(rows),"totals":t,"digest":a["digest"],
                  "whole_historic_even_certificate":True,"new_coverage":0,"seconds":last["elapsed_s"]},
                 separators=(",",":")))
