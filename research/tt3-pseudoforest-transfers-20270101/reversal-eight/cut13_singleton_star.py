"""Generate exact cross-completion fixtures on canonical 5+8 and 6+7 cuts."""
import json
from itertools import combinations
from pathlib import Path


CASES=[
('two_high_three_triangles_chain',5,7,[(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(1,5),(1,6),(5,6)]),
('two_high_with_two_3_paths',5,7,[(0,1),(0,2),(1,2),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)]),
('three_triangle_windmill',5,7,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0),(0,5),(5,6),(6,0)]),
]

def search(a,b,be):
    ae=list(combinations(range(a),2))
    used=[0]*(a+1)
    RB=[]
    calls=0
    def colour_internal(todo,ans):
        nonlocal calls
        calls+=1
        if not todo:return ans[:]
        avail=[((1<<b)-1) & ~(used[i] | used[j]) for i,j in todo]
        h=min(range(len(todo)),key=lambda p:(avail[p].bit_count(),-sum((todo[p][0] in e)+(todo[p][1] in e) for e in todo)))
        i,j=todo[h]
        rem=todo[:h]+todo[h+1:]
        m=avail[h]
        while m:
            bit=m&-m
            m^=bit
            used[i]|=bit
            used[j]|=bit
            ans.append([i,j,bit.bit_length()-1])
            res=colour_internal(rem,ans)
            if res is not None:return res
            ans.pop()
            used[i]^=bit
            used[j]^=bit
        return None
    def use_B(k,maxcol=0):
        nonlocal calls
        calls+=1
        if k==len(be):
            found=colour_internal(ae,[])
            if found is None:return None
            return found,RB[:]
        i,j=be[k]
        mask=1<<i|1<<j
        for c in [*range(min(a,maxcol+1)),a]:
            if used[c]&mask:continue
            used[c]|=mask
            RB.append([i,j,c])
            found=use_B(k+1,(max(maxcol,c+1) if c<a else maxcol))
            if found:return found
            RB.pop()
            used[c]^=mask
        return None
    ans=use_B(0)
    return ans,calls

out={}
for name,a,b,L in CASES:
    original=L[:]
    ans,calls=search(a,b,L)
    if ans is None:
        for e in original:
            L=[x for x in original if x!=e]
            ans,nodes=search(a,b,L);calls+=nodes
            if ans is not None:break
    assert ans is not None, (name,calls)
    U,V=ans
    count=len(U)+len(V)
    print(name, 'cross_triangles',count,'nodes',calls)
    out[name]={"a":a,"b":b,"full_leaveB":original,"leaveB":L,"A_internal_with_apex_B":U,"B_leave_with_apex_A":V}
here=Path(__file__).resolve().parent
(here/"cut13-singleton-star-fixtures.json").write_text(json.dumps(out,indent=2)+"\n")
