from pathlib import Path
import hashlib,json
from collections import Counter
R=Path("lts-research-recovery");Q=R/"20261226-deeper-v842-kernel-tapes";D=R/"20261226-deeper-v820-kernel-compact-trees"
src=(Q/"prepare-low-complexity-groups.py").read_text().split("\nplan=[]",1)[0]
env={};exec(compile(src,"lowest shared-chart source","exec"),env)
proofs=env["x"]["certificates"]
old=json.loads((Q/"V856-LOW-COMPLEXITY-PLAN.json").read_bytes())
excluded={27,*[d["group"]for d in old["modules"]]}
report=json.loads((Q/"V855-INDEPENDENT-SELECTED-MODES-012.json").read_bytes())
modes={}
for k,d in report.items():
 p=Q/(f"V855-MODE{k}-TAPES.txt" if k!="2" else "V858-MODE2-TAPES.txt")
 raw=p.read_bytes()
 assert hashlib.sha256(raw).hexdigest()==d["untrimmedSHA256"]
 trunc=raw if raw.endswith(b"\n") else raw[:raw.rfind(b"\n")+1]
 assert hashlib.sha256(trunc).hexdigest()==d["sha256"]
 texts={int(ln.split()[0]):ln.split()[-1]for ln in trunc.decode().splitlines()}
 for ident,n,nodes,cuts,edges,margin in d["byGroup"]:
  assert ident in texts and len(texts[ident])==n and margin>0
  modes.setdefault(ident,[]).append((edges,n,int(k),texts[ident]))
for ident,ss in modes.items():
 modes[ident]=min(ss,key=lambda z:z[:3])
picks=[g for g in proofs if g["id"] not in excluded and modes[g["id"]][1]<=1750]
picks.sort(key=lambda row:(-len(row["cells"])/(1+modes[row["id"]][1]/550),modes[row["id"]][1]))
pilot=next(q for q in picks if 1050<=modes[q["id"]][1]<=1400)
picks.remove(pilot);picks.insert(0,pilot)
o=[]
for g in picks:
 group=g["id"];edges,n,mode,t=modes[group]
 L=[ord(c)-65 for c in t]
 literal="(List.flatten ["+",".join(str(L[i:i+150])for i in range(0,n,150))+"]) []"
 for mod,s,keys in env["make_group"](g):
  mod=mod.replace("V856","V862")
  s=s.replace("V856","V862").replace("A023393LowSharedG","A023393LowChosenG")
  if not keys:
   s=s.replace("import V848TapeDominance","import V848TapeDominance\nimport V857AdaptiveListTapeV3")
   s1=s.index("  apply compactCheck_sound");e=s.index("  decide +kernel",s1)
   s=s[:s1]+f"  apply checkA_sound (matrixZ M) 1000000 0 8 [7,0,0,0,0,0,0] [6,5,4,3,2,1]\n    {literal}\n"+s[e:]
  p=D/(mod+".lean")
  if p.exists():assert p.read_text()==s,p
  else:p.write_text(s)
  o.append({"module":mod,"group":group,"leaves":keys,"mode":mode,"tapeChars":n,"signedEdges":edges,
    "bytes":p.stat().st_size,"sha256":hashlib.sha256(p.read_bytes()).hexdigest()})
cells=[tuple(k)for row in o for k in row["leaves"]]
assert len(cells)==len(set(cells))
out={"status":"source only until actual strict Lean","modules":o,"groups":len(picks),"leaves":len(cells),
     "bands":Counter(a for a,b in cells),"pilot":pilot["id"]}
p=Q/"V862-SELECTED-GROUPS-SOURCE-PLAN.json"
z=json.dumps(out,sort_keys=True,indent=2)+"\n"
if p.exists():assert p.read_text()==z,p
else:p.write_text(z)
print({k:v for k,v in out.items() if k!="modules"},"pilot",o[:2])

