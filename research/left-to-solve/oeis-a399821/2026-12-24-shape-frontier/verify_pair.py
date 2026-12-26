#!/usr/bin/env python3
import csv,json,subprocess,sys
from pathlib import Path

base=Path(__file__).resolve().parent
expected=list(csv.DictReader((base/"EXPECT.tsv").open(),delimiter="\t"))
def run(*argv):
    s=subprocess.check_output(argv,cwd=base,text=True)
    return [json.loads(x) for x in s.splitlines() if x.startswith("{")]

results=[run("node","census.js"),run(sys.executable,"-I","-B","replay.py")]
for tag,rows in zip(("Node","Python"),results):
    assert len(rows)==len(expected),(tag,len(rows))
    for r,e in zip(rows,expected):
        assert r.get("n",0)==int(e["n"])
        assert r.get("minimumSpan",r.get("min_span",0))==int(e["span_floor"])
        assert r["best"]==int(e["cardinality"])
        assert r.get("orient",r.get("count"))==int(e["oriented"])
        assert r["classes"]==int(e["reflection_classes"])
        assert {str(k):v for k,v in r["spans"].items()}==json.loads(e["span_counts"])
        assert r["sha256"]==e["sha256"]
print("10 matched results, including all normalized-word digests of the two exact n=8 searches")
