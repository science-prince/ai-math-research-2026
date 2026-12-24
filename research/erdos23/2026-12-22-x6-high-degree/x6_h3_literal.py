from itertools import combinations
V=set(range(22)); A=set(range(5)); B=set(range(5,10))
H={19,20,21}; L=set(range(10,19)); M=A|B
rows=[A-{i} for i in range(1,5)]+[B-{i} for i in range(5,8)]+[{0,5,6,7}]*2
E=({(x,y) for x in A for y in B}-{(0,5),(0,6),(0,7)})
E|={(u,h) for u in L for h in H}|{(v,10+i) for i,S in enumerate(rows) for v in S}
N={i:set() for i in V}
for i,j in E:N[i].add(j);N[j].add(i)
assert len(E)==85 and [len(N[i]) for i in range(22)]==[8]*10+[7]*9+[9]*3
assert all(not N[i]&N[j] for i,j in E)
unsat=[(i,j) for i,j in combinations(range(22),2) if j not in N[i] and not N[i]&N[j]]
assert len(unsat)==7
Me=[(i,j) for i,j in E if i in M and j in M]
R=[sum(1<<i for i in N[l]&M) for l in sorted(L)]
def residual(m):
    all_m=sum(1 for i,j in Me if (m>>i&1)==(m>>j&1))
    all_l=sum(min((m&row).bit_count(),7-(m&row).bit_count()) for row in R)
    return all_m+all_l
values=[residual(m) for m in range(1024)]
assert min(values)==14 and values[30]==14
cut={i for i in M if 30>>i&1}
cut|={l for l in L if len(N[l]&cut)<len(N[l]-cut)}
assert sum((i in cut)==(j in cut) for i,j in E)==14
print('edge count:',len(E))
print('unsaturated pairs:',unsat)
print('largest neighbor-degree sum:',max(sum(len(N[j]) for j in N[i]) for i in V))
print('exact minimum loss:',min(values),'mask witnesses:',[i for i,x in enumerate(values) if x==min(values)])
