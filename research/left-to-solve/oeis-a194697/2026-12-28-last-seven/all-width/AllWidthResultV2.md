# Exact finite all-width termination census, A194697

The three-leaf reduction's finite oblique-room recurrence is meaningful for
any positive width h, although its H1 quantifies only h=2^k. A literal
unordered-edge and directed-live-roster Finset replay and an independent
midpoint-based replay share an identical complete set transcript for widths
1 through 160, recording 25,760 step outputs after the initial walls.

Both end with an empty live roster at time t=2h for all 160 widths. The exact
full-set digest is
`6565db24fbced8a12443e4afee7e19cff7edd786e53f81156b04d724d88b3f35`.
For each width the transcript is initial undirected walls and, at each step,
the sorted undirected edge births and sorted directed (freshTip, its unique
parent) pairs, one compact JSON row plus LF. The combined SHA-256 hashes the
per-width hexadecimal SHA-256 strings plus LF in increasing width order.
The literal timing/count digest is
`2c5a0ff5b61fb1d72a8a6f4efdccd983f0627dde5b1a40b996bbadde939a6a6e`.

For 7<=h<=160, let (a,b)=(2h-x,2h-y) be the offsets of a live tip from
(2h,2h). The *last nonempty* clock/template is exactly:

| h mod 4 | t | sorted (a,b) |
|---|---:|---|
| 0 | 2h-5 | (4,5), (5,4) |
| 1 | 2h-4 | (7,9), (9,7) |
| 2 | 2h-5 | (4,5), (5,4), (10,11), (11,10) |
| 3 | 2h-4 | (7,9), (9,7) |

Experiments certify only the stated finite range, not uniform termination.
This may be the simpler parity-based route to H1. Its outstanding step is
an a priori description of all live heads before the tail. It is not
justified to extrapolate by arguing that fewer blockers means fewer heads;
removing a blocker can change a collision into a lasting singleton.

Sources:
- AllWidthReplayV2.py (3157 B, SHA-256
  977f4e6740b4a34c011eb240c7f20b9dee23e18bf56ffac1ff8f1e698a89e598).
- AllWidthMidpointV1.js (1797 B, SHA-256
  d85a0139bf6b6dce365ad0c98e7596bf3bcefc149caba99f39f329c8f9bdcc16).
  The adapter consumes the unchanged prior ObliqueCompareV1.js engine.

Commands:
`python3 AllWidthReplayV2.py --min 1 --max 160` and
`node AllWidthMidpointV1.js ObliqueCompareV1.js`. Both exited 0.
