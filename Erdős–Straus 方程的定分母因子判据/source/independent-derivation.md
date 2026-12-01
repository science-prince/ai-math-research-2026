# Independent derivation, recorded before Lean verdict

Selected target: `Erdos242.FixedDenominator.divisor_criterion`.
The source pool is Left to Solve's `find a proof`, parent `Erdos242.erdos_242`.
Two candidates were inspected: Sierpiński's 5/n problem (not selected) and
Erdős 242 (selected). Selection ended; no further problem will be attempted.

For natural numbers n>2, x≥1, n<4x, put A=4x−n and B=nx.
Both A and B are positive. Clearing denominators gives

    4/n = 1/x + 1/y + 1/z  iff  A*y*z = B*(y+z).

For any positive y,z satisfying this identity, Ay>B: otherwise
Ay*z≤Bz, whereas the right side is By+Bz>Bz. Likewise Az>B.
Thus d=Ay−B and e=Az−B are positive integers, and expansion gives

    d*e = (Ay−B)(Az−B) = B².

Since A>0, y<z is equivalent to d<e. Under de=B² this is equivalent
to d<B. Moreover A divides B+d and B+e, and x<y is equivalent to
Ax<B+d. This proves the forward implication with e=B²/d.

Conversely take a divisor d of B² with 0<d<B and both congruence
conditions. Set e=B²/d, y=(B+d)/A, z=(B+e)/A. Divisibility makes
these exact natural-number quotients. Since de=B² and d<B, e>B>d.
The inequality Ax<B+d gives x<y, and d<e gives y<z.
Expanding the factor identity and cancelling positive A recovers
Ayz=B(y+z), hence the original three-fraction identity.

This is a complete finite search for each fixed first denominator, not
a sufficient-only family or a finite experimental check. It does not
establish that some first denominator works for every n. The original
Erdős–Straus conjecture is not solved here. The factorization method is
classical; the contribution claimed is this independently authored exact
Lean interface with strict ordering and its machine-checked proof.

Prior-source exposure before drafting: the original problem module;
the local main proof for nonexceptional residues modulo 24; the initial
65 lines of the modulo-840 sufficient-family proof. Those residue
proofs are not copied or used by this proof.
