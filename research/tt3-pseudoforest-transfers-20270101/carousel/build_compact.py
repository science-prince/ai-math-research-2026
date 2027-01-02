"""Small exact positive certificate: a portfolio of cyclic distance partitions
and direct packings only where the portfolio cannot apply."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from verify_circulants import S_of, is_tt

def parse_exact(n):
    lines=Path(f'exact-cover-{n}.actual.log').read_text().splitlines()
    assert lines[-1]=='EXIT=0'
    return {int(z[2]):int(z[3]) for line in lines if (z:=line.split()) and z[0]=='ORBIT'},lines

def witness(n,S):
    h=n//2; options=[[] for _ in range(h)]
    # Ordinary sorted lengths are either a+b=c, or all three sum to n.
    for a,b,c in combinations(range(1,h+1),3):
        sa,sb,sc=(x in S for x in (a,b,c))
        good=a+b==c and not(sa==sb!=sc) or a+b+c==n and not(sa==sb==sc)
        if not good:continue
        mask=(1<<(a-1))+(1<<(b-1))+(1<<(c-1))
        for x in (a,b,c):options[x-1].append((mask,(a,b,c)))
    @lru_cache(None)
    def rec(R):
        if not R:return ()
        i=(R&-R).bit_length()-1
        for x,abc in options[i]:
            if x&R==x and (ans:=rec(R^x)) is not None:return (abc,)+ans
        return None
    return rec((1<<h)-1)

def valid(n,S,partition):
    for a,b,c in partition:
        sa,sb,sc=(x in S for x in (a,b,c))
        assert (a+b==c) != (a+b+c==n)
        if a+b==c and sa==sb!=sc:return False
        if a+b+c==n and sa==sb==sc:return False
    return True

atlas={}; direct={}
for n in (7,13,19,31,37):
    reps,lines=parse_exact(n)
    sign={z:S_of(n,z) for z in reps}
    records={z:witness(n,sign[z]) for z in reps}
    classes=set(z for z in records if records[z] is not None)
    pool=set(records[z] for z in classes)
    allt=len(classes); modes=[]
    while classes:
        # Evaluate the relatively small set of first-solution patterns.
        # Re-rank each pass to get a tiny self-contained cover portfolio.
        covered,part=max(((len(cur),p) for p in pool if (cur:=[z for z in classes if valid(n,sign[z],p)])),key=lambda x:(x[0],x[1]))
        takes=[z for z in sorted(classes) if valid(n,sign[z],part)]
        assert len(takes)==covered
        modes.append(part);classes.difference_update(takes);pool.remove(part)
    exceptions=sorted(z for z in records if records[z] is None)
    print(n,'reps',len(reps),'cyclic_complete',allt,'portfolio',len(modes),'uncovered',[(z,reps[z]) for z in exceptions])
    atlas[n]={'portfolios':modes,'exceptions':exceptions}
    direct[n]=[]
    for line in lines:
        z=line.split()
        if not z or z[0]!='OK':continue
        mask=int(z[2]);lv=list(map(int,z[3:6]))
        if lv!=[-1,-1,-1] or mask in exceptions:
            direct[n].append([mask,lv,list(map(int,z[9:]))])
Path('distance-portfolio.json').write_text(json.dumps(atlas,separators=(',',':'))+'\n')
Path('exceptional-packings.json').write_text(json.dumps(direct,separators=(',',':'))+'\n')
print('EXIT0 wrote compact positive witnesses, with exceptional cases explicit')
