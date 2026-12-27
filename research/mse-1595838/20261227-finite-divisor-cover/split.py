#!/usr/bin/env python3
"""Split only the independent native arithmetic preflight, not the official candidate."""
import hashlib, json, pathlib, re, sys
raw=pathlib.Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="4aba3a22e75faec294e860522f5d0213b580da1bd076afb537ca7c9750ef3944"
src=raw.decode("utf-8")
a=src.index("private def cutRow")
b=src.index("\nend WiderFibV6ArithmeticPreflight")
base,region=src[:a],src[a:b]
hits=list(re.finditer(r"(?m)^private def cutRow(\d+) : Row .*$",region))
parts=[]; curr=[]; size=0
for i,m in enumerate(hits):
    text=region[m.start():hits[i+1].start() if i+1<len(hits) else len(region)]
    num=int(m[1]); weight=text.count("block_sound (by decide +kernel)")
    if curr and (size+weight>160 or len(curr)==18):
        parts.append(curr); curr=[]; size=0
    curr.append((num,weight,text)); size+=weight
if curr: parts.append(curr)
assert len(parts)==8 and sum(map(len,parts))==110
assert sum(w for part in parts for _,w,_ in part)==1167
common=["WiderFiniteRankCover.cover_cases","WiderFiniteRankCover.exclude_sound","WiderFiniteRankCover.member_dvd"]
def render(k):
    part=parts[k]
    audits=common+["WiderFibV6ArithmeticPreflight.sample"+str(n) for n,_,_ in part]
    text=base+"".join(t for _,_,t in part)+"\nend WiderFibV6ArithmeticPreflight\n"+"\n".join("#print axioms "+a for a in audits)+"\n"
    buf=text.encode("utf-8")
    return buf,{"index":k,"rows":[n for n,_,_ in part],"receipts":sum(w for _,w,_ in part),"bytes":len(buf),
                "sha256":hashlib.sha256(buf).hexdigest(),"auditNames":audits}
if sys.argv[2]=="--list":
    print(json.dumps([render(k)[1] for k in range(len(parts))],indent=2))
else:
    out,meta=render(int(sys.argv[2]))
    sys.stdout.buffer.write(out)
