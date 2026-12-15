from pathlib import Path
import re
assert __debug__
a,b=[Path(n+'.log').read_text() for n in ('rays','second_rays')]
def bins(t):
    return {int(q):int(n) for q,n in re.findall(r'^q=(\d+) : (\d+)$', t, re.M)}
aa,bb=bins(a),bins(b)
assert re.search(r'^limit=100000 buckets=2380 maxwidth=2770 pairs=1549396 triples=776505346 fallback=183865 maxq=239 unresolved=0$',a,re.M)
assert re.search(r'^PASS independent maxwidth=2770 pairs=1549396 triples=776505346 after47=17729222$',b,re.M)
assert {p:v for p,v in aa.items() if p>47}=={p:v for p,v in bb.items() if p<=101}
assert sum(aa.values())+183865==776505346
assert sum(bb.values())==17729222
assert sum(v for p,v in aa.items() if p<=47)+sum(bb.values())==776505346
assert sum(v for p,v in bb.items() if p>101)==183865
assert max(bb)==239
print("PASS all shared buckets, prime counts, both exclusion totals, and largest witness 239")
