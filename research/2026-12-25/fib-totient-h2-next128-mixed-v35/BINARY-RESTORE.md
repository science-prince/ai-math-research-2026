# Restoring the route data

The 27,004-byte route map is archived as text, `h2-route-4501-31504-v1.bin.b64`, to preserve its exact binary bytes through text-only GitHub delivery. Before running the original SHA256 manifest, decode it:

```
base64 -d h2-route-4501-31504-v1.bin.b64 > h2-route-4501-31504-v1.bin
sha256sum -c H2-NEXT128-MIXED-v35-VERIFIED.sha256
```

Raw expected SHA-256: `276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4`. Route data is not an assertion of full Lean coverage. The accompanying V33/V35 proofs cover the first 160 comparisons only.
