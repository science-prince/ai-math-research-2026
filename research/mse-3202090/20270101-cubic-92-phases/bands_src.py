def groups(rows,cap):
    sets=[]
    for d,r in sorted(rows,reverse=True):
        ok=[i for i,(P,_) in enumerate(sets) if P*d<=cap]
        if ok:
            i=max(ok,key=lambda i:sets[i][0]); P,S=sets[i]
            sets[i]=(P*d,S+[(d,r)])
        else: sets.append((d,[(d,r)]))
    return sorted(sets,key=lambda q:q[1][0])
def lean_groups(rows,cap):
    return '['+','.join('⟨'+str(p)+',['+','.join(f'⟨{d},{r}⟩' for d,r in xs)+']⟩' for p,xs in groups(rows,cap))+']'
