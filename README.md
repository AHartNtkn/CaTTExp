# Horiz3 query 2 certificate

This branch holds only data. It shares no history with `main` and should not be merged into it.

The certificate is a shared-term table for Horiz3 query 2, with 779,079 entries. It is checked in plain CaTT (Finster and Mimram's side condition). `tools/dag_cert.py` on `main` generated it.

| File (compressed with `xz`) | Contents | Unpacked size |
| --- | --- | --- |
| `DagHoriz3Q2Data.agda.xz` | The term table and typing claims | 82 MB |
| `DagHoriz3Q2QTable.agda.xz` | The query, encoded independently of the answer | 100 KB |
| `DagHoriz3Q2Check.agda.xz` | The Agda module that checks the certificate. The Rocq port does not need it. | 1 KB |

`SHA256SUMS` lists the checksums of the unpacked files.

## Use with the Rocq port

Run this from `rocq/` in a checkout of `port/rocq`. It puts the files where `rocq/README.md` expects them, so `regenerate_horiz3.py` is not needed.

```sh
git fetch origin data/horiz3-certificate
mkdir -p .verification/horiz3
git -C .. archive FETCH_HEAD | tar -x -C .verification/horiz3
(cd .verification/horiz3 && xz -d *.xz && sha256sum -c SHA256SUMS)
```

Then convert and check it with the compiled checker. This needed 5.7 GB of memory in our run.

```sh
python3 dag_query.py --scheduled \
  --query-table .verification/horiz3/DagHoriz3Q2QTable.agda \
  .verification/horiz3/DagHoriz3Q2Data.agda > .verification/horiz3.txt
ulimit -s unlimited
./cattexp-reference --catt .verification/horiz3.txt
```
