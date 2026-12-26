# V833 dependency-cone recheck and V834 lowest radial cutoff

V833 shrinks the shared physical support without changing active declarations.
An actual Lean declaration-value/type transitive walk found 2210 and 2061
project constants for the exact local first and middle radial child proofs,
with no missing project theorem bodies. Lean reported 587 of 587 source
declaration ranges in the original support. A conservative lexical closure
over retained declarations and both standalone consumers protects syntactic
references, attributes, namespaces, and ambiguous names. Exactly 107 disjoint
plain declarations are omitted; 430 required V815 declarations (apart from
their generated nested proof/helper identifiers) are protected. Each kept
declaration's original source text is preserved.

The new geometry library itself passes strict Lean on the exact reduced
235128-byte file (old 284252; saves 49124 bytes or 17.28%). The same six
queried theorems have only standard axioms. Same guarded local compiler:
old 61.349840s, 2575764 KiB; new 53.158238s, 2464088 KiB. These are observed local
library values, not a claim about whole candidate stock RAM. Full compressed
single-file H1/H2 need their own original stock verifier.

V834 newly proves r(6)>3.235 from the first seven antipodal axes alone.
The third ordered radius exceeds 1.999 by an exact three-axis certificate.
Saturating at 3.235 preserves both signed inequalities when the radial
input is at most 3.235, via the explicit V^2-4 <= J*V condition.
Six saturated phases cannot fit; otherwise one relatively low phase plus
five saturated phases forces four gaps of at least 0.199990 and two of
at least 0.117000 projective turns, exceeding one turn. The exact lower-shell
adapter uses the original ordered real antipodal data and does not assume
anything about the seven exterior axes. Strict runtime 6.438866s;
2736280 KiB; three standard-only audits. The interval (3.235,3.500) and
the next lower band remain open. No new official submission.
