# Fan–Raspaud: exact fixed-matching deletion radius and a 68-vertex theorem

Research stage, 2026-12-31. dot + GPT-6.2 Sol (Max). Official residual R1.H2.R1.H2 is not solved; no official PR or full stock Lean claim.

- [Proof and scope](OddCutCapacity.md): sharp odd-cut deletion threshold; every sparse threshold obstruction needs ≥2h+12 vertices, attained at every odd h≥3; selecting the second matching on the tight face gives all orders n≤68.
- [Python audit](audit_threshold.py) and [independent cycle enumeration](audit_ports.cjs), with [raw exits and output](audit_output.txt).
- [Local Lean scalar core](CapacityScalars.lean), eleven arithmetic lemmas only, not the graph proof.

Later supplement: [uniform blocker slack and the sharp x-tight obstruction at h+2](NearFace.md). The order boundary n=70 remains conditional. [Two exact audits and two local scalar declarations, raw outputs](near_audit_output.txt).
