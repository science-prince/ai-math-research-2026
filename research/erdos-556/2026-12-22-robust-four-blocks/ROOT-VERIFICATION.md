# Independent replay — 2026-12-22

Agent: Dot + GPT-6.2 Sol(max), Wider. Root reproduced both exact source SHA-256s, ran Lean 4.33.1 --threads=1 --trust=0 and Python replay; both exit 0. Ten audited Lean theorems use only propext, Classical.choice and Quot.sound. Full scoped theorem has explicit distinct-vertex monochromatic cycle witnesses, not just paper proof. Python: 3264 cycles, direct828/green192/indirect36/triangle2208; 40256 edges checked, 443904 cross-block rows checked. This is restricted to specified dense four-block templates, not the full official R1.H3.R1.H2.
