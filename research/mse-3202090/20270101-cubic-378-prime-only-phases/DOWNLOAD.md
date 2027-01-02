# Download archived exact evidence

The 22 `.part-*` blobs provide the exact historical local sources, logs, data and replay scripts. From this directory, concatenate them in lexical order, check the archive digest, and extract:

```sh
cat evidence-378.tar.gz.part-* > evidence-378.tar.gz
printf '%s  %s\n' 09aca7b6389d8e3a3b81a29cf75672cd9f338149bfeb22e11ac5c3cb4668ce4f evidence-378.tar.gz | sha256sum -c -
tar -xzf evidence-378.tar.gz
```

The 717-entry manifest records each source and raw log SHA-256. This partial formal result is not a final proof or the original stock-checker verdict.
