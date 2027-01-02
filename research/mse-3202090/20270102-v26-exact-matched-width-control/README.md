# V26 matched absolute-interval width control

The two local Lean checks cover the identical absolute half-open grid interval [6,553,600, 7,864,320) and all 120 exponent phases. The same 7,786 retained position lists were reconstructed exactly from their original numeric data prior to each local check. Both diagnostic modules use identical imports, the same witness logic, same 2 Lean threads and same independent 245 s cap. The wide layout necessarily changes positional bit counts and the bit-enumeration bound as well as the number of windows. These are alternative internal subject-matter data layouts for one proposed proof, not external partitions or a checker limit change.

- five 262,144-wide: EXIT0, 209.540 s wall, user CPU 185.810s, sampled peak 4,535,216 KiB, standard typed receipt.
- four 327,680-wide: EXIT0, 163.632 s wall, user CPU 146.252s, sampled peak 5,528,928 KiB, standard typed receipt.

Four-wide wall delta +21.91% relative to five-narrow (positive is a reduction). This is not a full-source runtime estimate. The stand-alone typed diagnostic uses shared imported local data; production prefix, final guard, and the original 1,800 s checker are outside its scope. The lossless single-file wide draft (1,793,723 bytes; SHA-256 932b106de8d767475850a67e9196cfd3d0fe174de924ee38513cd2c0ae62658d) is included to identify the exact numeric input, not certification that it passes the complete verifier. No new stock attempt, upstream submission, or whole-MSE claim in this archive.
