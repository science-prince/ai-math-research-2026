"""Check exact relative packets for the last 12 clocks of selected widths."""
import hashlib
import json
import runpy
import sys
source=runpy.run_path(sys.argv[1],run_name='wider70_tail_packet_inputs')
band_step=source['band_step']
half_trace=source['half_trace']
in_head=source['inHead']
in_edge=source['inEdge']
base=None
whole=hashlib.sha256()
for h in (480,512,1024):
    e,f,r=set(),set(),set()
    snap=[]
    ver=hashlib.sha256()
    for n,born,live in half_trace(h):
        if not n:
            continue
        rel=lambda p:(p[0],p[1]-h)
        e,f,t=band_step(h,n-1,e,f)
        em={tuple(map(rel,x)) for x in born}
        want={a for a in em if in_edge(n,a)}
        r={a for a in r|em if in_edge(n,a)}
        fresh={tuple(map(rel,x)) for x in live if in_head(n,rel(x[0]))}
        assert e==r and f==fresh and t==want,(h,n)
        ver.update((json.dumps([n,sorted(t),sorted(f)],separators=(',',':'))+'\n').encode())
        j=2*h-n
        if j<=12:
            translate=lambda p:(2*h-p[0],h-p[1])
            packet=sorted((translate(p),translate(u)) for p,u in f)
            assert len(packet)==len(live),(h,n,'far head in terminal sampled interval')
            snap.append([j,packet])
    if base is None: base=snap
    assert snap==base,(h,'offset packet disagrees')
    row=json.dumps([h,ver.hexdigest(),snap],separators=(',',':'))
    whole.update((row+'\n').encode())
    print(row)
print('EXACT_ALL_CLOCKS',2*(480+512+1024),'PACKET_SHA256',whole.hexdigest())
