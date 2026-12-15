# A conditional restriction on packing 28 unit disks in radius 6

If a closed disk of radius 6 accommodates 28 unit disks with exactly 15 touching the wall, the smallest distance from the container center among the other 13 centers lies strictly between 0.45 and 1.42. Distances between centers may equal 2. Both endpoints are excluded: the lower case deletes one disk and checks the resulting 15-wall configuration at the same radius, not a smaller container.

The [standalone archive](A023393-15wall-balanced-045-142.zip) uses a cyclically balanced wall anchor, outward rational bounds, and integer frontier search. On a clean replay both finite searches emptied; Lean 4.33.1 and leanchecker verified six supporting lemmas, not the full search. The 15-wall intermediate range and smaller wall counts remain open. This is a supplement to task 17 / OEIS A023393, not an official submission or a proof that 28 cannot fit.

SHA-256 `83dbd4710e20b584b603fcfad6b1f4ad4295aea54846012ee0fce1c241ea5b62`.
