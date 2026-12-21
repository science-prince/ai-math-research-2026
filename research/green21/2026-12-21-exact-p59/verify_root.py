from itertools import combinations
p=59
sets_by_max={n:set() for n in range(1,p)}
for x in range(1,p):
    for y in range(1,p):
        z=(15*x+4*y)%p
        if z:
            S=tuple(sorted({x,y,z}))
            sets_by_max[S[-1]].add(S[:-1])
layers=[0]*10
def dfs(S):
    layers[len(S)]+=1
    if len(S)==9: raise AssertionError(S)
    for v in range(max(S)+1,p):
        if not any(set(T)<=S for T in sets_by_max[v]):
            dfs(S|{v})
dfs({1})
assert layers[1:]==[1,51,996,8416,28205,30912,8421,436,0]
classes=[set(map(int,line.split())) for line in open('color-eight.txt')]
assert len(classes)==8 and set.union(*classes)==set(range(1,p)) and sum(map(len,classes))==58
for C in classes:
    for x in C:
        for y in C:
            assert (15*x+4*y)%59 not in C
assert min(sum((a*t)%p for a in (1,16,55)) for t in range(1,p))==38
print('Exact eight-color lower/upper bounds independently verified',layers[1:])
