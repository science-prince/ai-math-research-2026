def verify(A,B,n):
    sums={a+b for a in A for b in B}
    assert len(sums)==n
    assert not any(2*y-x in sums and 3*y-2*x in sums for x in sums for y in sums if x<y)
    return tuple(y-x for x,y in zip(A,A[1:]))==tuple(y-x for x,y in zip(B,B[1:]))
assert verify([0,1,4,13,23],[0,1,4,13,23],15)
assert not verify([0,5,22,27,28],[0,5,27,28,50],16)
print('Exact AP4-free fixtures: support 15 with equal gaps, support 16 without.')
