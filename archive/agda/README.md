# The Agda development (archived 2026-12-23)

This is the project's first formalization. It is kept as a record, and nothing is added to it. The formalization is in Rocq, in [`rocq/`](../../rocq/README.md). What happened to each part is in [notes/archive/port-scope.md](../../notes/archive/port-scope.md).

It formalizes earlier forms of the kernel, with marks and with rules that were removed later. A statement here is evidence about today's rules only where a note says so. The notes that describe the encoding are in `notes/archive/` (`archive/integrated-kernel.md`, `archive/operation-heads.md`, `archive/agda-gray-findings.md` and others).

**Last commit with the code in `src/`:** 34ea26c5 on `main`. The code last changed in 98da361b. On 2026-12-23 `Core.agda` type-checked in full from that code, with Agda 2.7.0.1 and no interface files to start from (exit 0). `Checks.agda` and the rest of `Everything.agda` were last measured on 2026-12-16 and were not checked again to the end before the move.

## Building

Agda 2.7.0.1, with no standard library. The library file is `cattexp.agda-lib`, with `--safe`. All commands start from here:

```
cd archive/agda/src
LC_ALL=C.UTF-8 agda +RTS -M6G -RTS Core.agda          # what the spec cited, and its imports
LC_ALL=C.UTF-8 agda +RTS -M12G -RTS Checks.agda       # the slow examples that the spec cited
LC_ALL=C.UTF-8 agda +RTS -M13G -RTS Everything.agda   # Core + Checks + Archive (the rest)
```

Measured cold on 2026-12-16: Core about 15 minutes, Checks about 23 minutes (peak about 12.7 GB), and the rest of `Everything.agda` about 2 hours 25 minutes. `CaTTExp/Generated/All.agda` is separate and also slow.

The runners in `tools/agda-run/` use this code at its new place. The native checker's exports to it (`checker/dag-check.sh`, the old `checker/cross-check.sh` and `checker/agda/`) were removed on 2026-12-28, since they covered only the older kernel. They are at commit `0b53d34a4`. The scripts that kept the split into Core, Checks and Archive in order are at commit `5c6f2afb7` (`tools/`).
