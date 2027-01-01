def tree_src(xs):
    assert xs and xs==sorted(set(xs)); out=[]
    def make(ys):
        first=ys[0]
        if len(ys)<=24:
            expr='.leaf '+str([y-first for y in ys])
        else:
            k=len(ys)//2
            a,b=make(ys[:k]),make(ys[k:])
            expr=f'.join {ys[k]-first} {a} {b}'
        name=f'chunk{len(out)}'
        out.append(f'def {name} : ShiftKeys := {expr}')
        return name
    name=make(xs)
    out.append(f'def coverKeys : ShiftKeys := .join {xs[0]} (.leaf []) {name}')
    return out
