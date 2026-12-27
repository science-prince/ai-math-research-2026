"""Read-only Lean 4.33.1 shard verification for seven point support.
 stdout per complete d batch plus machine-verifiable aggregate SHA.
 Use: python3 -I -B runner.py <core-contents> <generator-contents>.
 Linux only. No files created. Stop before any pressure or budget boundaries.
"""
import sys, subprocess, datetime, time, hashlib
core, generator_source=sys.argv[1:]
ns={'__name__':'strict_seven_generator'}
exec(compile(generator_source,'SevenGen','exec'),ns)
sep='/-- A strictly increasing enumeration'
assert core.count(sep)==1, 'wrong core identification'
defs=core.split(sep,1)[0]
assert 'def bandGraph' in defs and 'def batch' in defs
assert hashlib.sha256(core.encode()).hexdigest()=='390888bb6e102e86b78d569ecbad9c28f05e822db27ada25f7e06588c73d3003'
assert hashlib.sha256(generator_source.encode()).hexdigest()=='8a097d17920f0b90f7ef51192941fd847a904d4465ca6d4d44b51da7b8b8e44e'
lean=['lts-research-recovery/toolchain/lean-4.33.1-linux/bin/lean','-j1','-M2100','--stdin']
MAX_TIME=1800
MAX_RSS=2148438
MIN_AVAIL=2097152
def avail():
    with open('/proc/meminfo') as f:
        return next(int(l.split()[1]) for l in f if l.startswith('MemAvailable:'))
def rss(pid):
    try:
        with open(f'/proc/{pid}/status') as f:
            return next((int(v.split()[1]) for v in f if v.startswith('VmRSS:')),0)
    except FileNotFoundError:
        return 0
def terminate(proc):
    if proc.poll() is None:
        proc.terminate()
        try: proc.wait(timeout=2)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
def check(data, expect):
    global peak, minAvail
    t=time.monotonic()
    if avail()<MIN_AVAIL: return False,'MemAvailable_below_2_GiB','',0,0
    if t-t0>=MAX_TIME: return False,'wall_timeout_1800_s','',0,0
    p=subprocess.Popen(lean,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    p.stdin.write(data)
    p.stdin.close()
    sampled=0
    why=None
    while p.poll() is None:
        rr=rss(p.pid); mm=avail(); sampled=max(sampled,rr)
        peak=max(peak,rr); minAvail=min(minAvail,mm)
        if rr>MAX_RSS: why='rss_above_2.2_GB'
        elif mm<MIN_AVAIL: why='MemAvailable_below_2_GiB'
        elif time.monotonic()-t0>=MAX_TIME: why='wall_timeout_1800_s'
        elif time.monotonic()-t>=110: why='row_timeout_110_s'
        if why is not None:
            terminate(p); break
        time.sleep(0.12)
    log=p.stdout.read().decode(errors='replace'); p.stdout.close()
    ok=p.returncode==0 and why is None and log.rstrip()==expect
    return ok, why or f'Lean_exit_{p.returncode}',log,time.monotonic()-t,sampled
t0=time.monotonic(); peak=0; minAvail=avail(); passed=0; anchors=0
overall=hashlib.sha256(); failure=False
print('SEVEN_SHARDS_START utc='+datetime.datetime.now(datetime.timezone.utc).isoformat()
      +' defs_sha256='+hashlib.sha256(defs.encode()).hexdigest()+' shardcount=435 cores=1',flush=True)
for d in range(3,32):
    t=time.monotonic(); group=hashlib.sha256()
    for b in range(1,d-1):
        target=f'A259544SevenK4V1.row_{d}_{b}'
        data=(defs+ns['rows'](d,b,b)+f'\n#print axioms {target}\nend A259544SevenK4V1\n').encode()
        expected=f"'{target}' depends on axioms: [propext]"
        ok,why,log,elapsed,sz=check(data,expected)
        sh=hashlib.sha256(data).hexdigest()
        if not ok:
            print(f'SEVEN_SHARDS_BLOCK d={d} b={b} reason={why} elapsed={elapsed:.3f} rss_KiB={sz} sha={sh} exact_lean_log={log!r}',flush=True)
            failure=True
            break
        rec=f'{d} {b} {d-b-1} {sh} {expected}\n'.encode()
        overall.update(rec); group.update(rec)
        passed+=1; anchors+=d-b-1
    print(f'SEVEN_SHARDS_D d={d} partial={failure} passed_total={passed} anchors_total={anchors} elapsed_s={time.monotonic()-t:.3f} total_s={time.monotonic()-t0:.3f} peak_KiB={peak} min_available_KiB={minAvail} ledger={group.hexdigest()}',flush=True)
    if failure: break
print(f'SEVEN_SHARDS_END exact_pass={passed==435 and anchors==4495} passed_total={passed} anchors_total={anchors} elapsed_s={time.monotonic()-t0:.3f} peak_rss_KiB={peak} min_available_KiB={minAvail} ledger={overall.hexdigest()}',flush=True)
sys.exit(0 if passed==435 and anchors==4495 else 1)
