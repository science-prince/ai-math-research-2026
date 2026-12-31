# Pure-Int fourth moment for the alternative 750 route

The [paper argument](FourthMomentYoung750.md) obtains the old
750³ cutoff with a simpler polynomial estimate; 675³ remains
the stronger paper result and 840³ the current formal cutoff.
This archive's new Lean theorem proves the arbitrary affine
centered fourth moment and the exact full rectangular sum in
pure Init. It does not yet apply the inequality to the real
same-minor bounds or certify new q grid slots.

Actual checked `CubicFourthMoment.exact_rect_fourth` is the
division-free identity for every R,S,m, with no injectivity or
numerical assumptions:

    15 Σ_(r,w) (m·center_R(r)+center_S(w))⁴
      = R S [m⁴(R²−1)(3R²−7)
             +10m²(R²−1)(S²−1)+(S²−1)(3S²−7)].

The univariate theorem checks an arbitrary translation A and
step B. Two independent literal integer regressions accompany it.

Released Lean 4.33.1,
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, stdin only:

```sh
timeout --signal=TERM --kill-after=1s 23s lean --threads=1 --stdin < CubicFourthMoment.lean
```

The corrected source actually exited **0** in **4.141981902 s**.
Nine audits: seven standard-only and two axiom-free. Six
are the new moment/fixture entries; three recheck dependencies.
There is one unused-simp argument warning, retained in the raw log,
and no sorryAx. Input 5,636 bytes, SHA-256
`e74f7a9a2e88c1498ffc1675b5dae129270cc8a9d6d48ae4a34a1e621744cd41`;
raw log 1,120 bytes, SHA-256
`043dffb14256ed44f9c95c5ec67dcf252c526d4f1979c70478cbfed5ebb0e819`.

The first run actually exited 1 in 4.728053338 s. Unfolding
quartic after quadratic had left a newly introduced quadratic
term opaque. The sole repair is swapping those two unfold names
in the fourth recurrence proof; all inputs and conclusions are
unchanged. The exact failed source and its full 15,428-byte
output, including recovery sorryAx, are retained separately.

No cloud compute, official stock checker, official PR, or new
finite scan was run.
