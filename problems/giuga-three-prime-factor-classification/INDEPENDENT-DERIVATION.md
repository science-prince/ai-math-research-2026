# Independent derivation, recorded before reading existing Giuga proof bodies

Fix primes p < q < r and suppose p divides qr-1, q divides pr-1, and r divides pq-1.
Let S=pq+pr+qr-1. Each of p,q,r divides S. They are pairwise coprime, so pqr divides S.
Since S>0, pqr <= S.

If p>=3, then pqr>=3qr, whereas pq<=qr and pr<=qr imply S<3qr, a contradiction.
Thus p=2. If q>=4, then qr>=4r and q<r, while 2qr<=2q+2r+qr-1 implies qr<4r,
again a contradiction. Thus q=3. The bound becomes 6r<=6+5r-1, hence r<=5.
The only prime greater than 3 and at most 5 is 5. Conversely (2,3,5) satisfies all
three divisibilities, and its product is 30.

This is a classical elementary result independently formalized here, with no claim
of mathematical novelty. It classifies the local Giuga criterion in the
three-distinct-prime case. It is not the platform's 1000-digit theorem and does not
resolve the Agoh–Giuga conjecture. The imported platform characterizations contain
placeholders, so the standalone proof imports Mathlib and uses none of those results.
