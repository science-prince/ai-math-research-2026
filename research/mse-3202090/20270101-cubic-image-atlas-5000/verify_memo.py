from pathlib import Path
import base64,gzip,hashlib,json,re,shutil
O=Path('archive-image-memo')
O.mkdir(exist_ok=True)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
f={}
audits=0
for directory,names in [(Path('.'),['ImageMemo','ImageMemoFixture0','ImageMemoReuse0','ImageMemoDirectControl0']),
                        (Path('universe'),[*(f'UniversalImage{i}' for i in range(24)),'ImageAtlas5000'])]:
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
        for p in (s,r): shutil.copyfile(p,O/p.name)
assert len(f)==29 and audits==790,(len(f),audits)
for i in ['make_universe.py','source-gen.actual.log','independent_images.cpp','independent_images.v1.cpp',
          'independent.actual.log','independent_v1.actual.log']:
    shutil.copyfile(Path('universe')/i,O/('atlas-'+i))
for i in ['bench-image-data.tsv','build_image_bench.py','source-gen.actual.log','README.md','verify_memo.py']:
    shutil.copyfile(i,O/i)
I=Path('universe/images.tsv')
(O/'images.tsv.gz.b64').write_bytes(base64.encodebytes(gzip.compress(I.read_bytes(),mtime=0)))
summary=dict(exact_images=667,independent_cubic_value_checks=1548131,mark_count=1032085,
    pinned_lean='4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6',independent_log_sha256=sha(Path('universe/independent.actual.log')),
    data_sha256=sha(I),accepted_modules=len(f),audits=audits,engineering_only=True,
    control=dict(initial=f['ImageMemoFixture0']['seconds'], reuse=f['ImageMemoReuse0']['seconds'], direct=f['ImageMemoDirectControl0']['seconds']))
(O/'actual-summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
summary['modules']=f
(O/'actual-receipt.json.gz.b64').write_bytes(base64.encodebytes(gzip.compress((json.dumps(summary,indent=2,sort_keys=True)+'\n').encode(),mtime=0)))
files=sorted((x.name,x.stat().st_size) for x in O.iterdir())
Path('archive-image.manifest.json').write_text(json.dumps(files)+'\n')
print(len(files),sum(w for _,w in files),len(f),audits)
