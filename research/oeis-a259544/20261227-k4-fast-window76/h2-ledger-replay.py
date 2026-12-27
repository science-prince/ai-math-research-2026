import sys,json,hashlib,re
packet=json.load(sys.stdin);core=packet['core']; lines=packet['log'].splitlines()
allpairs={(w,h) for w in range(69,77) for h in range(2,w-62)}
seen=set(); anchors=0; ledger=hashlib.sha256()
h=lambda s: hashlib.sha256(s.encode()).hexdigest()
assert h(core) in lines[0]
for i,l in enumerate(lines):
    if not l.startswith('PASS '): continue
    d=re.search(r'PASS w=(\d+) h=(\d+) anchors=(\d+) input_sha=([0-9a-f]{64}) output_sha=([0-9a-f]{64}) exit=0', l)
    assert d
    w,g,n=map(int,d.group(1,2,3))
    assert (w,g) not in seen and (w,g) in allpairs and n==min(g-1,w-g-31)
    seen.add((w,g)); anchors += n
    a=f'W{w}H{g}'
    text=core+'\nnamespace A259544H2NumericShardsV1\nset_option maxRecDepth 8192 in\nset_option maxHeartbeats 65000000 in\ntheorem '+a+' : A259544K4RowsFastV1.lowerBand '+str(w)+' '+str(g)+' = true := by decide +kernel\n#print axioms '+a+'\nend A259544H2NumericShardsV1\n'
    assert h(text)==d.group(4)
    ax="'A259544H2NumericShardsV1."+a+"' depends on axioms: [propext]"
    assert lines[i+1]=='  '+ax and h(ax+'\n')==d.group(5)
    ledger.update((l+'\n').encode())
assert seen==allpairs and anchors==344 and ledger.hexdigest() in lines[-1]
print('REPLAY_LEDGER_PASS',len(seen),anchors,ledger.hexdigest(),'full_log_sha',h(packet['log']))
