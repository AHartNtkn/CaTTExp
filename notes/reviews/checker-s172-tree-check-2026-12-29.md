# Review: S172, a coherence over a context with entries the type does not use (PR 4482)

Reviewer: the review thread, 2026-12-29. Head 207635e97 of `claude/project-thread-kalpec`.

**Verdict: it holds.** I found nothing that `kcheck` accepts and the sheet refuses, and nothing that `kcheck` and the Rocq table judge differently. Both claims the author asked me to try to break survive 33 probe coherences of my own, and vignette 124 agrees with the table item by item. All 121 numbered vignettes pass on the head.

## What changed

- `check_slot_cell_head` (`slotcell.rs`) now checks the whole context first: linear, one tree, no cycle, no free object, and a globular pasting context at each vertex (`vertex_ps`). Only then does it leave out the vertices that no cell from s to u uses.
- `check_slot_head` no longer asks that the ends use every variable. `slot_tree_img` takes the one map from the inputs of the type to its output that the tree gives, which may be a part of the tree.

The sheet (`spec/kernel-summary.md`, lines 74 and 123) asks for Δ ⊢ps and for SC: exactly one cell, or one map (X⃗ ▸ Z), between the values of the ends. It does not ask that the ends use every entry. So the loosening in (2) brings `kcheck` to the sheet. The S172 example (an extra map k beside e, e′ with nothing on it) is now refused for the right reason: the context is not a pasting context.

## Claim (1): a vertex the composite does not use is left out

Two vertices f : (A ▸ B) with a : f → f₂, and g : (B, C ▸ D) with b : g → g₂.

| Type | kcheck | Right by SC? |
|---|---|---|
| mcomp(g; f) → mcomp(g₂; f) (only b, last gap; vertex f left out with its cell) | accepted | yes: one cell, b whiskered by f |
| mcomp(g; f) →[1] mcomp(g; f₂) (only a) | accepted | yes |
| the same only-b or only-a cell in another gap | refused (the shapes stand in another gap) | yes |
| mcomp(g; f) → mcomp(g₂; f₂), in any gap (both cells) | refused | yes: there is no single cell, the two orders differ by a Gray square |
| mcomp(g₂; f) → mcomp(g; f₂) | refused | yes |
| e, e′ : x → y with n in gap 0, k, k′ : y → z with m in the last gap: comp(e, k) →[0] comp(e′, k) | accepted | yes |
| the same, comp(e, k) → comp(e, k′) | accepted | yes |
| the same, comp(e, k) →[0] comp(e′, k′) | refused | yes |
| n and m both in gap 0, comp(e, k) →[0] comp(e′, k′) | refused: "more than one cell, e.g. {k′⊗n, m⊗e} and {k⊗…}" | yes, interchange |

A vertex is left out only when s and u have the same node there. When they differ, the shapes have to stand together in the word. And mixed gaps are refused unless only one vertex moves.

## Claim (2): the type may name a part of the tree

The tree f : (A, B ▸ C), g : (C, D ▸ E), h : (E, F ▸ G).

| Type | kcheck | Right by SC? |
|---|---|---|
| (C, D, F ▸ G), (A, B, D ▸ E), (A, B, D, F ▸ G) | accepted | yes: a subtree each |
| (E ▸ E), (C ▸ C), (A ▸ A) | accepted | yes: identities |
| (A, B, F ▸ G), (C, F ▸ G), (C, D ▸ G), (A, B, D, F ▸ E), an input twice | refused | yes: no map |
| mcomp(h; g, 1_F) → p1(f, g, h), and mcomp(h; p3, 1_F) → h with p3 the identity on E | accepted | yes: equal values |
| mcomp(h; g, 1_F) → mcomp(h; 1_E, 1_F) | refused | yes: different values |
| f : (A ▸ A) alone, type (A ▸ A) | refused | yes: id and f are two maps |
| f : (A ▸ B), g : (B ▸ A), type (A ▸ A) | refused | yes: a cycle |
| a forest of two trees, the type in one | refused ("not one tree") | stricter than SC. Allowed, since ⊢ps asks for one tree |

## Rocq

`cross-check.sh` on my two probe files and vignette 124: 95 items accepted by both, 44 refused by both, 0 known differences, 0 without an answer and 0 with another verdict.

## Notes, no blockers

- The README now says the side condition is the sheet's. It could add that a forest is refused although SC alone would allow it. That is the ⊢ps half, and the sheet asks for it.
- S174 (found today in the review of PR 4477) applies here too: the cross-check sees `coh` heads and `check` items, never a `let`. Vignette 124 is all `coh`, so it is fully covered.
