"""Validate separately replayed stripe outputs; no unchecked gap counts."""
from pathlib import Path
import argparse
import json
import re

P = argparse.ArgumentParser()
P.add_argument("logs", nargs="+", type=Path)
P.add_argument("--require", choices=["neither", "one", "two", "both"], default="neither")
a = P.parse_args()
sizes=[0, 39573, 45365, 5444, 15]
records={1:[],2:[]}
for p in a.logs:
    lines=p.read_text().splitlines()
    assert lines and lines[-1]=="ACTUAL_EXIT=0", p
    name=re.fullmatch(r"s([12])-(\d{5})-(\d{5})\.actual\.log",p.name)
    assert name,p
    s,start,stop=map(int,name.groups())
    metadata=json.loads(lines[0])
    summary=json.loads(lines[-2])
    assert metadata["canonical"]==191536 and metadata["strong"]==178133, p
    assert metadata["selfReversed"]==2661 and metadata["strongReversalByMinSemiDegree"]==sizes, p
    assert summary["kind"]=="slice" and summary["semidegree"]==s, p
    assert summary["range"]==[start,stop] and 0<=start<stop<=sizes[s], p
    assert summary["j"]==summary["good"]==stop-start and summary["failures"]==0,p
    assert summary["strata"][s]==[stop-start,stop-start,summary["cert"]],p
    assert all(v==[0,0,0] for i,v in enumerate(summary["strata"]) if i!=s),p
    assert re.fullmatch(r"[a-f0-9]{64}",summary["sha256"]),p
    for line in lines[1:-2]:
        x=json.loads(line)
        assert "checkpoint" in x and x["checkpoint"]==x["good"],p
    records[s].append((start,stop,summary))
out={}
for s,rs in records.items():
    bound=0
    tested=cert=loops=0
    seconds=0
    for start,stop,data in sorted(rs):
        assert start>=bound, f"overlapping ranges in stratum {s}"
        bound=stop
        tested+=data["good"]
        cert+=data["cert"]
        loops+=data["loops"]
        seconds+=data["seconds"]
    out[s]={"ranges":[[x,y] for x,y,_ in sorted(rs)],"verified":tested,
            "total":sizes[s],"complete":tested==sizes[s],"geometries":cert,
            "cycleVisits":loops,"verificationSeconds":round(seconds,3)}
for s in (1,2):
    if a.require=="both" or a.require==["","one","two"][s]:
        assert out[s]["complete"], f"incomplete required stratum {s}"
print(json.dumps({"strata":out,"targetRepresentatives":84938,
    "provesFullOrder12TogetherWithPriorNonstrong":out[1]["complete"] and out[2]["complete"]}))
