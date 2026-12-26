# Independent full-grid replay

The executed Python count run verified n=0 through n=8 with the full odd survivor wheel of modulus 510510, and the strongest span-constrained count run was repeated from the final source in `replay.py`. Exact digest agreement by normalized words is summarized in `EXPECT.tsv`. The 6,800 reference gap-splitting fixtures passed. Verified count-run excerpt for n=8:

```json
{"n":8,"mode":"count","floor":391,"cuts":500,"elapsed":23.5941,"nodes":278382,"hits":554,"best":391,"count":554,"classes":277,"spans":{"2948":346,"2952":208},"sha256":"534439d06b6164b6acca04edadc7b864dbfcb8b5a8506c5761b7ba42cbd281a4"}
```

Final separate span-constrained run with exit 0:

```json
{"n": 8, "mode": "count", "floor": 382, "min_count": 1, "min_span": 2954, "cuts": 500, "elapsed": 66.7537, "nodes": 992338, "hits": 18, "best": 382, "count": 18, "classes": 9, "spans": {"2958": 18}, "sha256": "85deb37a4fadff76a1617414a2243de873521d89193eda19f5a37748ed885072"}
```

Ordinary reproductions: `python3 -I -B replay.py` (both modes) or `python3 -I -B replay.py 8 count 382 1 2954` (span-constrained only). Pinned strict Lean kernel receipts are separate and do not prove exhaustive replay.