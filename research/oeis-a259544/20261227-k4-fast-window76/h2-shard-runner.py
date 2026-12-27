import hashlib, json, os, re, subprocess, sys, time
payload=json.load(sys.stdin)
core=payload['source']
lean='../toolchain/lean-4.33.1-linux/bin/lean'
start=time.monotonic()
deadline=start+1180.0
mem_limit=1950000
free_min=2097152
all_peak=0
free_floor=10**12
def val(path,key):
    try:
        with open(path,'r') as f:
            for row in f:
                if row.startswith(key+':'):
                    return int(row.split()[1])
    except (FileNotFoundError,ProcessLookupError,ValueError):
        return 0
    return 0
def hh(x): return hashlib.sha256(x).hexdigest()
def note(s): print(s,flush=True)
def coverage(accepted, lo, hi):
    pos=lo-1
    for w in range(lo,hi+1):
        if not all((w,h) in accepted for h in range(2,w-62)): break
        pos=w
    return pos
lo=int(payload['lo']); hi=int(payload['hi'])
rows=[(w,h) for w in range(lo,hi+1) for h in range(2,w-62)]
accepted=set()
ledger=hashlib.sha256()
note('BEGIN version=V1 utc='+time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())+' core_sha='+hh(core.encode())+' low='+str(lo)+' high='+str(hi)+' bands='+str(len(rows))+' total_limit=1180s resident_cap_kib=1950000 available_floor_kib=2097152')
for w,h in rows:
    t0=time.monotonic()
    if t0>=deadline or val('/proc/meminfo','MemAvailable')<free_min:
        note('STOP before next proof: global deadline or host-memory floor'); break
    a='W'+str(w)+'H'+str(h)
    blob=(core+'\nnamespace A259544H2NumericShardsV1\nset_option maxRecDepth 8192 in\nset_option maxHeartbeats 65000000 in\ntheorem '+a+' : A259544K4RowsFastV1.lowerBand '+str(w)+' '+str(h)+' = true := by decide +kernel\n#print axioms '+a+'\nend A259544H2NumericShardsV1\n').encode()
    sha=hh(blob)
    p=subprocess.Popen([lean,'-j1','-M1850','--stdin'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    first=True
    peak=0
    lowest=10**12
    stop=''
    while True:
        mem=val('/proc/'+str(p.pid)+'/status','VmRSS')
        avail=val('/proc/meminfo','MemAvailable')
        if mem>peak: peak=mem
        if avail<lowest: lowest=avail
        n=time.monotonic()
        reasons=(('resident_cap',mem>=mem_limit),('host_memory_floor',avail<free_min),
            ('band_timeout',n-t0>46.0),('global_timeout',n>=deadline))
        try:
            for why,c in reasons:
                if c: stop=why; p.terminate(); break
            data,_=p.communicate(input=blob if first and not stop else None,timeout=0.24)
            break
        except subprocess.TimeoutExpired:
            first=False
            if stop:
                p.kill()
                data,_=p.communicate()
                break
    txt=data.decode(errors='replace')
    target="'A259544H2NumericShardsV1."+a+"' depends on axioms: [propext]"
    exact=p.returncode==0 and not stop and target in txt.splitlines() and 'sorryAx' not in txt and 'error' not in txt.lower() and 'warning' not in txt.lower()
    ok='PASS' if exact else ('GUARD_'+stop if stop else 'FAIL')
    line=f'{ok} w={w} h={h} anchors={min(h-1,w-h-31)} input_sha={sha} output_sha={hh(data)} exit={p.returncode} rss_kib={peak} available_kib={lowest} wall={time.monotonic()-t0:.6f}s'
    note(line)
    if txt.strip(): note('  '+txt.replace('\n','\n  ').rstrip())
    ledger.update((line+'\n').encode())
    all_peak=max(all_peak,peak); free_floor=min(free_floor,lowest)
    if exact: accepted.add((w,h))
    elif stop in ('host_memory_floor','global_timeout','resident_cap'): break
    if (w,h+1) not in rows:
        note(f'WIDTH completed_check w={w} bands={sum((w,k) in accepted for k in range(2,w-62))}/{w-64} contiguous={coverage(accepted,lo,hi)}')
count=sum(min(h-1,w-h-31) for w,h in accepted)
note(f'END utc={time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())} pass={len(accepted)}/{len(rows)} anchors={count} contiguous={coverage(accepted,lo,hi)} maxrss_kib={all_peak} minavail_kib={free_floor} ledger_sha={ledger.hexdigest()} wall={time.monotonic()-start:.6f}s')
