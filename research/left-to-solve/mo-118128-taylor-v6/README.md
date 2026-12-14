# MO 118128: a conditional Taylor and integer-matrix bridge

This is partial research for internal #59. It does not prove the registered statement about GenContFract.HasPeriod or constitute a stock OMA run or upstream filing.

The local Lean model proves a finite Taylor remainder estimate for the Lambert/Padé approximants. It then combines an integer interpolation relation, invariant-subspace extraction, and eventual denominator obstruction into a conditional integrality theorem. In this model, the denominator of 2/r is 1 once the actual prefix and shared approximation-center conditions have been established.

The transfer from the actual regular continued fraction of exp(r) to the local prefix conditions, and the case of an all-constant period, are not formally checked here. The package separates written supporting arguments from checked Lean theorems.

- [33 source modules, derivations and verification script](MO118128-Taylor-v6.zip)
- [Fresh-directory strict Lean 4.33.1 rebuild](Taylor-v6-recheck.txt)

Run `python3 verify.py` in the unpacked folder with Lean 4.33.1. Rebuild passed for all 33 modules. This is not a separate leanchecker replay, standard Mathlib integration, or an official validation.
