# Theorem 3 in the checker: where it stands (paused 2026-12-31)

Not on main. This branch holds unfinished work on S200 of `notes/open-issues.md`. The plan is §7 of
`notes/inert-maps-and-directed-attachments.md`; `plan-theorem3.md` here is the working log, and its last entries win.

**On main and checked by both checkers:** steps 1 and 3 (vignettes 267 to 269 and 272 to 277).

**On this branch, checked by kcheck only (no cross-check):**

- `vignettes/zz-281.ktt`: arrows `mu0 : const 0 -> id` and `nu1 : id -> const 1` of the free arrow D, with
  `munu`, their composite is the constant arrow 0 -> 1, and their values at the ends. It uses vignettes 170 and 173.
- Vignette 272 with `gd` rebuilt from `nu1`, and 273 unchanged in content. 272 imports `zz-281.ktt`, so that file has
  to get its number first. `zz-282.ktt` is the part that was put into 272, by itself.
- 33 or more names of vignettes 245 to 277 clashed with vignettes 137 to 173 once both are imported. They now end in
  their vignette number (`gen/ren2.json`: old name to new name).

**Does not check now:** `vignettes/zz-278.ktt` (old points moved along 0 -> d, and `deg0`: a point of Two whose image in D is 0 is
0). It had 0 failures before the renaming. It still has the old names, so 12 items fail with `kE takes 4 explicit
arguments`. Run `gen/gen278.py` again (`own.py` now applies `ren2.json`), with `mnn` replaced by `mu0` and `oaM` by `mu00`.
`zz-279.ktt` was an attempt that used interchange. Interchange of two arrows of maps is only a directed cell, so it cannot work. Use `munu`.

**Next steps:**

1. The map GG : D x B -> K of 278, then the map K -> C, equals the projection followed by i (transport along a composite,
   `TRc` of vignette 248, with `munu`).
2. The arrow from an old point to its image in K, which goes to an identity in C.
3. The data for `rel` (vignette 266) by cases on the degree (274 to 277), then the assembly with `relc`, `deg0` and `oldp`.
4. Theorem 7 (2-cells), the general step, and that the extension is unique.

No rule of the checker was found wrong or missing. The generators write to `checker/vignettes/zz-NUM.ktt` and have absolute paths.
