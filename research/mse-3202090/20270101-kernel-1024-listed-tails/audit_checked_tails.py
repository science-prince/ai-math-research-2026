#!/usr/bin/env python3
"""Read-only actual result receipt, and compare exact listed q/phase/tail data."""
from pathlib import Path
from collections import defaultdict
import argparse
import hashlib
import json
import re

p=argparse.ArgumentParser()
p.add_argument("cover_json",type=Path)
p.add_argument("independent_tsv",type=Path)
p.add_argument("--source",type=Path,default=Path("."))
p.add_argument("--objects",type=Path)
p.add_argument("--compact-original-timing",type=Path,required=True)
a=p.parse_args()
d=a.source
C=json.loads(a.cover_json.read_text())
assert C["D"]==2520 and not C["missing"]
R=sorted(C["covered"],key=lambda t:(t["j"],t["e"]))
seen=[(r["j"],r["q"],r["e"]) for r in R]
assert len(seen)==len(set(seen))==1024
assert all(q==25+24*j and 1920<=j<8557458 and 0<=e<2520 and e%6 in (2,4) for j,q,e in seen)
T=a.independent_tsv.read_text().splitlines()
assert T[0]=="j\tq\tphase2520" and list(map(lambda t:tuple(map(int,t.split())),T[1:]))==seen
assert len({x[1] for x in seen})==870

marks={}
for i in range(18):
    s=(d/f"TailMarks{i:02}.lean").read_text()
    for l,text in re.findall(r"^def m(\d+) : Marks := (.*)$",s,re.M):
        l=int(l)
        assert l not in marks
        if text.startswith(".listed "):
            ys=set(json.loads(text[8:]))
        else:
            assert text.startswith(".bits ")
            w=int(text[6:],16)
            ys={r for r in range(w.bit_length()) if w>>r&1}
        assert len(ys)>0 and all(y<l for y in ys)
        marks[l]=ys
ells=sorted(marks)
assert len(ells)==178 and sum(map(len,marks.values()))==1617
reconstructed=[]
for i in range(16):
    s=(d/f"TailPacket{i:02}.lean").read_text()
    rows=re.findall(r"⟨(\d+),(\d+),(\d+),#\[([^]]*)\]⟩",s,re.M)
    assert len(rows)==64
    for q,e,g,w in rows:
        qs,es,gs=map(int,(q,e,g))
        ws=[(ells[int(j)],int(h)) for j,h in re.findall(r"⟨(\d+),(\d+)⟩",w)]
        assert gs==len(ws)
        reconstructed.append((qs,es,gs,ws))
assert reconstructed==[(r["q"],r["e"],r["g"],list(map(tuple,r["ws"]))) for r in R]
b=defaultdict(set); n=0
for q,e,g,ws in reconstructed:
    for k,(l,h) in enumerate(ws):
        assert h%g==0 and pow(q,2520*h,l)==1
        for u in range(h//g):
            b[l].add((pow(q,e+2520*(k+g*u),l)-q)%l); n+=1
assert b==marks and n==2359 and sum(r["g"] for r in R)==1732
assert sum(len(v) for v in marks.values())==1617

time=(d/"timing.log").read_text()+a.compact_original_timing.read_text()
module_names=["CompactTail"]+[f"TailMarks{i:02}" for i in range(18)]+["TailMarksJoin"]+[
    f"TailPacket{i:02}" for i in range(16)]+["TailAll","TailReceipt"]
out=[]
for n in module_names:
    key="TailAllAssembledV2" if n=="TailAll" else n
    z=re.findall(rf"^{key} EXIT=0 NANOSEC=(\d+) OLEAN=(\d+)$",time,re.M)
    assert len(z)==1 and all(int(x)>0 for x in z[0])
    source=(d/(n+".lean")).read_bytes()
    raw=(d/(n+".actual.log")).read_bytes()
    names=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",raw.decode())
    expected=re.findall(r"^#print axioms (\S+)\s*$",source.decode(),re.M)
    assert len(expected)==len(names) and len(set(v[0] for v in names))==len(names)
    assert not re.search(r"\b(sorryAx|error:|warning:)\b",raw.decode())
    assert all(not (set(v[1].split(", ")) - {"propext","Classical.choice","Quot.sound",""}) for v in names)
    assert [v[0].split(".")[-1] for v in names]==[e.split(".")[-1] for e in expected]
    olean_sha=None
    if a.objects is not None:
        o=(a.objects/(n+".olean")).read_bytes()
        assert len(o)==int(z[0][1])
        olean_sha=hashlib.sha256(o).hexdigest()
    out.append(dict(module=n,exit_code=0,duration_s=int(z[0][0])/1e9,
        olean_bytes=int(z[0][1]),olean_sha256=olean_sha,
        source_sha256=hashlib.sha256(source).hexdigest(),stdout_sha256=hashlib.sha256(raw).hexdigest(),
        axioms=[dict(name=k,allowed=[i for i in t.split(", ") if i]) for k,t in names]))
assert len(out)==38
assert sum(len(x["axioms"]) for x in out)==207
print(json.dumps(dict(actual_modules=38,standard_only_audits=207,exact_residual_pairs=1024,
    distinct_q_lanes=870,branches=1732,lifts=2359,marks=1617,moduli=178,
    numeric_input_sha256=hashlib.sha256(a.independent_tsv.read_bytes()).hexdigest(),
    finite_contiguous_lanes_unchanged=1920,stock_checker=False,official_submission=False,rows=out),indent=2))

