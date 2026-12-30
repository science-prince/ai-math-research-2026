"""Replay the exact composition of the separately-audited base intervals.

This is a boundary/metadata check, not a rerun of either local sieve.
"""
from re import fullmatch

rows = [
 (25,1000000001,6354932,0,"de5dd83ffa19892be522eeb244bc5e915a37eafd463b7ac289564f813c7fdbbc"),
 (1000000001,10000000001,50521668,0,"2e25b0dd16db6f70b71a657d1a1407f27de34479c6260cc73d30e659ad0898c6"),
 (10000000001,80000000001,358747245,0,"9fd3b9f5e87aea278135d218b0d72b8ca3d15873051bdfcf63a7d296dbef7ccd"),
 (80000000001,88448270254,41975750,0,"2a26bd0a2fe8f667fc0ac2433377db76a57ec5285910e28fa4fb63b7189554dd"),
 (88448270254,153448270254,318555632,0,"c5ab60f39c1138d5ab8c6582d68c23959ec010ea973c1864941fd8c48b8b04ef"),
 (153448270254,238448270254,408767976,0,"bf770356982cf4aa1e7e436db46e341e546af5e271c84348d45fd1948ac3036d"),
]
assert rows[0][0]==25 and rows[-1][1]==238448270254
assert 6000**3==216000000000<rows[-1][1]
assert [q for q in range(2,25) if q%24==1]==[]
assert all(rows[i-1][1]==rows[i][0] for i in range(1,len(rows)))
assert sum(r[2] for r in rows)==1184923203
assert all(lo<hi and p>0 and a==0 and fullmatch(r"[0-9a-f]{64}",h) for lo,hi,p,a,h in rows)
grid = 0
for lo,hi,p,a,h in rows:
    first=lo+(1-lo)%24
    slots=(hi-first+23)//24
    assert first%24==1 and first>=lo and first+24*(slots-1)<hi<=first+24*slots
    assert p<=slots
    grid+=slots
    print(lo,hi,slots,p,a,h)
assert grid==(rows[-1][1]-25+23)//24
print("continuous interval",25,rows[-1][1],"grid slots",grid,"prime bases",sum(r[2] for r in rows),"survivors",0)
print("upper theorem threshold",6000**3,"joined within verified interval")
