# A033188 exact global fixed-prime classification and composite-factor bridge

For any prime p>=5, q>p prime, write D=(p-1)#. An eligible q for a multiplier 1<=j<p is a **witness**, not a failure, when none of the 1<=s<=q-p solve s D j=p mod q (and the official witness separately needs q<p+D). Since D and j are units modulo q, let s be the unique positive residue [p/(D j)]_q. The corresponding i=q-s is the unique value in 1..q-1 satisfying q | p+i D j. Thus q witnesses at j exactly when i<p, equivalently when it divides at least one allowed positive progression term. This direction is important: excluding all such divisibilities proves q fails, not that it witnesses.

## Global fixed-prime rigidity, not just the next prime

**A given prime q>p is simultaneously a witness for every j in 1..p-1 if and only if q=p+2 and D=1 mod q**, aside from the independent eligibility upper cutoff q<p+D (automatically satisfied for the actual twin case). This classification actually only requires that D be a unit modulo q.

For q<2p the earlier first-successor inversion on [1,g], g=q-p, proves the result verbatim. No “next prime” assumption is used in the kernel. If q>=2p, let c=[-p/D]_q. Simultaneous witness for every j would mean the unique least positive residues x(j)=[c/j]_q all satisfy x(j)<=p-1 by the positive-term equivalence. Hence inversion multiplied by c maps the whole interval [1,p-1] onto itself. Apply the same proven doubling obstruction with g=p-1 even, g>=4 and 2g<q. This rules out the entire far range; no common q exists there. In particular any strategy trying to force one q near D to serve the whole row is impossible (though q can be a witness for individual multipliers).

## Exact equivalence with some positive AP term being composite

For p>=11 and true D, one has D>=p^2: base p=11 gives 2*3*5*7=210>=121, and if q is the next prime, Bertrand gives q<2p while D_q=pD_p>=p^3>=q^2. The weaker D>=(p-1)^2 is enough.

Fix 1<=j<p. If N=p+iD j is composite for some 1<=i<p, choose a prime divisor q<=sqrt N. No q<p can divide N, because each such prime divides D and cannot divide p. Nor can q=p, because p divides none of D,i,j. Moreover
  N<=p+(p-1)^2 D<=p+D^2<(p+D)^2,
so p<q<p+D. The positive-term bridge then makes q an eligible registered witness. Conversely, from any registered q recover 1<=i<p with q|p+i D j; and q<p+D<=p+i D j means q is a proper divisor of that term. Thus existence of an eligible witness is exactly equivalent to nonprimality of at least one term in this true primorial progression. This is a reformulation and certification bridge, not a proof a composite term always occurs.

As a search caveat, if q<D but D-q=r>0 and p+(p-1)^2 r<q, all positive progression term residues lie in (0,q), so such a q is never a witness for any j. This is why the tempting “prime near D” route using a short prime-gap theorem by itself would have the wrong sign.

## Validation boundary
The v2 Init source incorporates the archived v1 first-successor proof and adds fixed_q_witness_iff, far_no_uniform_prime, global_uniform_prime_iff, composite_small_prime, and composite_iff_registered_witness. The last uses D >= (p-1)^2 and literal imported primorial divisor/nondivisor properties as premises checked on paper for D=(p-1)#; Bertrand is used only in the paper argument for this inequality. Strict Lean 4.33.1 with -j1 --trust=0 -DwarningAsError=true, EXIT0 in 16 s, 15/15 standard-only axioms. No official stock validation and no all-p H2 asserted.
