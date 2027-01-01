import json,sys
from pathlib import Path
d=json.loads(Path(sys.argv[1]).read_text())
assert d["D"]==2520 and not d["missing"]
for a in d["covered"]:
 for b,(l,h) in enumerate(a["ws"]): print(a["j"],a["q"],a["e"],a["g"],b,l,h,sep="\t")
