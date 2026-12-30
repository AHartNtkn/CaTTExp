# Review of PR 4629: (img), (fill) and (cubes) in the native checker

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Head `e80f7bd46`, compared with main `918b553fc`.

**Verdict: it holds. Merge.** The two symbols have the arity and the type of the sheet and of the Rocq table, side conditions included. (cubes) is a checked term with no hypothesis besides its own premise. F-1 and F-2 below are small and don't block the merge.

## 1. The rules against the sheet (§8)

I read `core.ktt` against the sheet and `rocq/Kernel/Operations.v`.

| Part | Result |
|---|---|
| `Img` | the entries d with o_d, e with o_e and j with o_j. `omega` is the chain (h ◃ d) ▹ p ≡ h ◃ (d ▹ p) ≡ h ◃ g ≡ r ▹ p |
| (img) | g₀ : G → Core(L), Inv of the diagonal G → G ×_{Core L} G, conclusion Inv(Core(j)) at Img(ι ∘ g₀) |
| `AllCubes`, `Cube`, `AllSpheres`, `Lifts`, `Im`, `gap` | the sheet's, with the same bases: a over 0, m over suc after p of the first input, n and s over suc, c over 1 |
| (fill) | Inv of the projection Im(gap(Cube(f))) → Lifts(Cube(f)), conclusion Inv(f) |

- Each rule is two symbols, one for each entry of Inv, as in Rocq.
- `symbol` is still refused in a user's file.

**Rocq.** On vignettes 208 and 209 it accepts 293 items, refuses 3 and has no other verdict. On vignette 100, which exports the lets of `core.ktt`, it accepts 121, with 46 of 46 lets exported.

**The comparison can fail.** I turned round the cell h of `Lifts` and changed `gap` to match. That version is well typed, and `kcheck` accepts all of vignette 208 with it. Rocq then gives another verdict on both uses of (fill).

## 2. (cubes)

`cubes` and `cubes_over` have the parameters X, Y, f and the two entries of Inv(Cube(f)), as in §11 of the sheet. The proof uses (fill) and no other symbol.

## 3. Probes

Refused, each at the argument that is wrong:
- (fill) with the entries of the premise exchanged, with the premise reversed, with the map of the premise in place of a cell ≡, and with the premise at another map;
- (img) at the identity of L in place of a map into Core(L);
- a coherence whose type mentions `fill` ("operation-free");
- Img(X, Y, a), Im(X, Y, a) and Filled(Y, Y, a) as the source of a first entry with carrier Y, where Y stands in a place that is not open.

Accepted by both checkers: Cube(Y) and Lifts(Y, Y, a) as such sources, and Cube(Y) and Img(Y, X, a) as targets in a last signature.

## 4. Corpus

The Rust code changes only in the list of hidden names, so I ran the 18 vignettes that write `import "core"`. The 16 that main has too have the same verdict on every item. 208 and 209 pass.

## Findings

- **F-1 (older than this PR, which widens it).** A definition that a user makes *before* `import "core"` is replaced without a message if core has the same name. With `let gap (X : *) := X` before the import, `gap(X)` afterwards is core's `gap`. The PR adds common names to that set: `gap`, `Im`, `Img`, `Cube`, `Lifts`, `Nats`, `omega`. Nothing wrong is accepted, since every term is still checked, but a later statement can mean something else than its author wrote. The import should refuse such a name, or keep the user's definition. Owner: "Add full images to the checker".
- **F-2.** `om2` and `om3` are hidden from the user, but the names `om2_beta` and `om3_beta` that `con` makes are not. Same owner.
- **Vignette numbers.** PR 4628 also adds a vignette 208. Whichever merges second renumbers.
