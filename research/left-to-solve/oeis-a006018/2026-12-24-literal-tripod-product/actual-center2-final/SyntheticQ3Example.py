
"""Small exact q=3 compatibility counterexample, not an actual greedy prefix."""
p=14
H=7
F=(6,-6,-6,5,-6,6,-6,6,-5,6,6,-6,6,-6)
six=(7,-6,-6,5,-6,6,-7,-7,-5,6,6,-6,6,7)
seven=(6,-7,7,7,7,7,-6,-8,7,-7,-7,-7,-7,8)
def eval_word(w,x):
    return x+w[x%p]
def crossing(w,x):
    return sum(eval_word(w,y)>=x for y in range(x-max(w),x))
def checks():
    for w in (F,six,seven):
        assert all(eval_word(w,eval_word(w,x))==x for x in range(p))
    assert set(map(abs,F))=={5,6}
    for x in range(p):
        short={-H,H,F[x]}
        gx=six[x]
        assert gx in short
        assert all(eval_word(six,x+d)<x for d in short if d<gx)
        remaining=(short-{gx})|{-(H+1),H+1}
        fx=seven[x]
        assert fx in remaining
        assert all(eval_word(seven,x+d)<x for d in remaining if d<fx)
        # Check that all shorter candidates outside the allowed menu either
        # belonged to the prior colors or are automatically preempted by width.
        for d in range(-2*(H+1),fx):
            if d in remaining or d>=-(H+1):continue
            assert eval_word(seven,x+d)<x
    X={x for x,v in enumerate(six) if v==H}
    assert X=={0,13}
    assert not X & {(x+H)%p for x in X}
    T=lambda x:eval_word(F,x+H)
    assert T(0)==13 and T(13)==14
    Tw=lambda x: x-1 if x%p not in X else eval_word(F,x)-(H+1)
    L=lambda x:int(x%p==13)
    assert all(L(Tw(x))==L(x) for x in range(p))
    assert {(L(x),L(x+H+1)) for x in range(p)}=={(0,0),(0,1),(1,0)}
    assert (crossing(F,0),crossing(six,0),crossing(seven,0))==(3,4,2)
    assert any(v==H+1 for v in seven)
    print("q=3 synthetic residual: one sixth strand, natural crossing parity in both rows, seventh +8 at phase 13.")
if __name__=="__main__":
    checks()
