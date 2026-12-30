# Primitive unit exponent for the cubic leaf

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

[Paper proof](PrimitiveUnitExponent.md): degree-three conjugate geometry shows that the norm-power element (p-\beta) cannot be a square and rules out small odd powers. It follows that the unit exponent (k) for the remaining even cases is odd and coprime to (m). The previous effective bound limits it to six possible absolute values. The accompanying exact threshold table shows that only (|k|=1) is possible for (q\ge 670687791704).

Run `python3 PrimitiveUnitExponentAudit.py`; [actual output](PrimitiveUnitExponentAudit-Actual.log) and an [independent review](IndependentReview.md) are included. The program checks arithmetic endpoints, not the ideal, conjugate, or discriminant arguments. There is no new Lean certification claimed in this folder and no exhaustion of the remaining finite box. This is a research-stage result on the exact cubic leaf, not an upstream submission.

SHA-256 of the paper: `8c8f86ce7c8290598940639882141d4d4dbdf4809c4063f447a934b546b1b50c`.
SHA-256 of the audit: `8ff8b53751b2e1d4feead5bcac1f5c9f6ff08761fbc24a7d5717744496b4050d`.
