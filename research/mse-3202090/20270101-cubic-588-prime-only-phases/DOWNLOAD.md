# Exact reproducibility archive

The 11 consecutive `part-*` blobs contain the exact historical sources, data, logs and replay script. In this directory:

```sh
cat evidence-588.tar.gz.part-* > evidence-588.tar.gz
printf '%s  %s\n' 63ca184e54f12f4fa4ab936300e1c653b43dfbbedc3b381c327410c67fd8f75b evidence-588.tar.gz | sha256sum -c -
tar -xzf evidence-588.tar.gz
```

The manifest indexes 743 replay evidence files. This is a partial local Lean checkpoint, not official stock acceptance.
