# Check of PR 3568: item 3 of the checker rebuild (cells in every gap)

*2026-12-23, by "Review the checker's new features". This reads head 03b8ccec against sheet §§2 and 8. Vignettes 55–56 were read by hand, the whole numbered corpus was run, and four adversarial heads were added.*

## Verdict: pass

### The interchanger's direction in `ich1` is right

The sheet fixes the direction across an object (§2):
- source: (f◁β);(α▷g′), the right factor first;
- target: (α▷g);(f′◁β), the left factor first.

Over a tree the shapes are tensored in the order of the word (§8). So for any tree the interchanger runs from right-shape-first to left-shape-first.

- **ich1.** The word is D, ⟦h⟧, ⟦f⟧, A, B, so ⟦h⟧ is the left shape. The source has a (f's shape, the right one) first, then b. The target has b first, then a. ✓
- **ichp (vignette 55).** ⟦f⟧ stands left of ⟦h⟧. The source has b (h's shape, the right one) first, then a. ✓

So the two run in opposite directions, as they should. In each case the reversed head is refused (`ich1_rev`, `ichp_rev`).

### Placing the shapes in the word

The rule: each shape goes after the subwords of its vertex's first g_v inputs, and the total cell's gap is the number of objects before the shapes. Checked against each vignette:

| Head | Word | Gap |
|---|---|---|
| inner1 | x, ⟦f⟧, z | 1 |
| wl1 | D, A, ⟦f⟧, B | 2 |
| hw1 | D, ⟦h⟧, A, B | 1 |
| ich1 | D, ⟦h⟧, ⟦f⟧, A, B | 1 |

All four match ✓. `mcomp`'s gap shift agrees with the rule (the two checks against inner1 and wl1).

### Refusals that the sheet requires

| Sheet requirement | Head |
|---|---|
| Shapes must stand together | `apart`, `apart2` |
| One gap per vertex | `twogaps` |
| The type's gap must match the word | `wronggap` |
| No composite across gaps | "vcomp across gaps" |
| No gap past the inputs | "no gap 3" |

### Identities and |c|

These exist in every gap (§8 Gaps). `->[n]` on an n-ary map is `->` ✓.

### Added heads

- A unary map's gap 0 is the oplax side, distinct from the lax one. A gap-0 cell is refused where `->` is expected, and the reverse is refused too.
- Reversing a gap-1 cell is refused.

All numbered vignettes pass.

## Left for item 4

Corollas, and evl, evr and mpair, as instances of BREP.
