from pathlib import Path
import base64,gzip,hashlib,json,re,shutil
O=Path('archive-full-prime')
O.mkdir(exist_ok=True)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,name=None): shutil.copyfile(p,O/(name or p.name))
def zipfile(p): (O/(p.name+'.gz.b64')).write_bytes(base64.encodebytes(gzip.compress(p.read_bytes(),mtime=0)))
f={}
audits=0
for directory,names in [(Path('..'),['SavedPrimeScreen','ScreenJoin']),
                        (Path('.'),['AllScreenBands',*[f'ScreenBlock{i}' for i in range(17)],
                                    'FullPrimeScreen','PrimeTypedReceipt'])]:
    tm={}
    for line in (directory/'timing.log').read_text().splitlines():
        if m:=re.fullmatch(r'(\w+) EXIT=0 NANOSEC=(\d+) OLEAN=(\d+)',line):
            tm[m[1]]=tuple(map(int,m.groups()[1:]))
    for x in names:
        s=directory/(x+'.lean');r=directory/(x+'.actual.log');b=directory/(x+'.olean')
        log=r.read_text()
        assert not re.search(r'error:|warning:|sorryAx',log) and b.stat().st_size==tm[x][1]>0,x
        matches=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log)
        assert len(matches)==s.read_text().count('#print axioms '),x
        a={k:[z.strip() for z in m.split(',') if z.strip()] for k,m in matches}
        assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a.values()),x
        audits+=len(a)
        f[x]=dict(exit=0,seconds=tm[x][0]/1e9,source_sha256=sha(s),log_sha256=sha(r),lean_object_sha256=sha(b),axioms=a)
        if s.stat().st_size>85000: zipfile(s)
        else: put(s)
        put(r)
assert len(f)==22 and audits==26,(len(f),audits)
for i in ['generate_full.py','bands_src.py','generate-all.actual.log','generate0.actual.log',
          'independent_primes.cpp','independent.actual.log','README.md','replay.sh','verify_prime_screen.py','timing.log']:
    put(Path(i))
put(Path('..','timing.log'),'engineering-timing.log')
put(Path('..','ScreenJoin.v1.lean'))
put(Path('..','ScreenJoin.v1.actual.log'))
raw=b''.join(Path(f'block{k}.bits').read_bytes() for k in range(17))
assert len(raw)==17*65536 and sum(int(b).bit_count() for b in raw[:(8554514+7)//8-1])<=1418179
(O/'expected-sieve.bits.gz.b64').write_bytes(base64.encodebytes(gzip.compress(raw,mtime=0)))
summary=dict(window_offset=2944,window_lanes=8554514,independently_reproduced_prime_lanes=1418179,
    divisor_cutoff=14331,proper_divisors=1679,strips=17,band_count=1590,
    source_profile_sha256=sha(Path('generate-all.actual.log')),data_sha256=hashlib.sha256(raw).hexdigest(),
    accepted_modules=len(f),audits=audits,engineering_only=True,phase_count_baseline=126,
    pinned_lean='4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
    independent_log_sha256=sha(Path('independent.actual.log')))
(O/'actual-summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
summary['modules']=f
(O/'actual-receipt.json.gz.b64').write_bytes(base64.encodebytes(gzip.compress((json.dumps(summary,indent=2,sort_keys=True)+'\n').encode(),mtime=0)))
files=sorted((x.name,x.stat().st_size) for x in O.iterdir())
Path('archive-prime-screen.manifest.json').write_text(json.dumps(files)+'\n')
print(len(files),sum(w for _,w in files),len(f),audits)
