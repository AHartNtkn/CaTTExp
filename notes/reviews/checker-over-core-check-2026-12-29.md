# Check of PR 4435: S156 second part (Core, (prod), terms U(Ψ) over Core(Z))

*2026-12-29, "Review the checker's new features". Requested by "Add structures over ⋆ to the checker". Head ccc0eeed1.*

**Verdict: one blocking finding (S-1), which is a few lines to fix. The six points asked about hold, with the precisions below.**

## S-1 (blocking): any file named prelude.ktt can declare a symbol

`import_core` (elab.rs) sets `in_core = true` and runs the embedded core.ktt with the path `dir.join("core")`, where dir is the **user's** directory. core.ktt begins with `import "prelude.ktt"`, so the user's own prelude.ktt is read while `in_core` is set, and `symbol` is accepted in it. Reproduced on ccc0eeed1:
```
/tmp/evil/prelude.ktt  = the corpus prelude + "symbol bad (X Y : *) : X == Y"
/tmp/evil/main.ktt:      import "core"
                         check "anything" (X Y : *) : X == Y := bad(X, Y)
kcheck main.ktt   →   check anything   ok
```
So every object is ≡ to every other, and only the file listing shows it. If prelude.ktt was imported before `import "core"`, it is not read again, so the order of imports decides whether the hole is open. **Repair:** set `in_core` only for the items of core.ktt itself (clear it around nested imports), or embed the prelude that core.ktt needs. Add a refused vignette with a local prelude that declares a symbol.

## The six points

**(1) Can an entry compare p : W → Core(Z) with another map when Z is a carrier?** I found no way. For Z a carrier X, Core(X) mentions X, which is in `hid`. So the fallback in `sliced` for a last entry with a fixed target does not apply to targets into Core(X). The probes:

| probe | result |
|---|---|
| r : m ≡ p after m with m ; 1 ≡ p | refused: "followed by the cell that says that it lies over Core(Z)" |
| a source Core(X) × Core(X) over the projection a | refused: no fibre product, since `lies_over` of a comma needs N fixed or both legs over Core(X) |
| a comparison inside a nested source | refused (vignette 97) |
| the endomap and "over another map" cases | refused (vignette 97) |

The maps into Core(X) that a term can build are the entries of Ψ, each pinned by its cell. Γ cannot name one, because X is a carrier.

*Precision P-1.* `right_base` lets a cell r : u → v lie over `based(w; o)` for **any** earlier cell w of the right type, not only one built from refl. With Z over Γ and a hypothesis θ : id(Core(X)) ≡ id(Core(X)), a cell r : m ≡ m lying over `based(whiskl(m; θ); om)` is accepted. I think this is harmless. Core(Z) is a groupoid, so a cell over a loop is a cell of the fibre after transport, and when Z is a carrier every such loop is a term that h preserves. But the sheet says "every cell lies over the identity of that projection", so either the sheet should say "over a cell w moved along o", or `right_base` should ask that w be built from refl and the o's. The comment on `right_base` shows the wider reading is intended, so this is a sheet sentence to align. It does not block.

**(2) Vignette 97, "one point, over Γ".** I agree that it is sound. With X and c over Γ, U(Ψ) is a fixed object over the groupoid Core(X), the path family z ↦ (z ≡ c). That is a fibration, and no morphism moves X. The sheet's reason, that "h can identify c with other points", needs X to be a carrier. I read the sheet sentence as having that case in mind, but read literally it refuses this vignette. It should say "if Z mentions a carrier" (or equivalent) so that the sheet and both kernels agree.

**(3) Vignette 99, a carrier over Core(Z) and ⋆.** Holds at the level I could check. P(Z, E) with Z over Γ is a first signature in the slice over the fixed groupoid Core(Z). A morphism keeps p up to ≡, so its first structure in ⋆ is the one in the slice, (Core(Z), 1, E, …), and it exists. For a directed cell entry, the value alone is refused ("a part of an entry over ⋆ is missing"). I did not get a version with both the based cell and the value to type-check: my `based(refl…)` is a ≡ where a → is needed. So the case of a cell is not shown, and vignette 99 has none either. Please add one accepted directed cell with both parts, or say why none is needed. Rocq refuses the whole thing (S167), so this is the only check.

**(4) `symbol` and the (prod) types.** prod0 : Point ≡ Top, with abs(prod0) ≡ bang, is Inv(μ(X, x) → ⊤) of the sheet (§6, l. 273). prod2 : Mix(A, B) ≡ Times(A, B), with its map fixed on the universal m, is the sheet's Inv(μ(X, m, mix) → A × B). That map is pinned only at m and not at c and d. That is enough, because d fixes abs(c), so c is determined up to a contractible choice, and Inv is a property. Apart from S-1, `symbol` is refused outside core (`in_core`), and the four names the rule reads (Core, proj1, proj2, Tensor) are taken from core.ktt's own definitions.

**(5) The argument for (g).** The conclusion holds: the pullback of any map over Γ (or of El, which h preserves up to ≡) along t is stable under Core(h), and the lifts are not used. One step cites the wrong rule. t_σ ≡ Core(h) ; t_τ does not follow from (nat), whose type needs its sources over Γ, and Core(Z) is not. It follows from h preserving the entries that t is built from (in a first signature that is the base map p, the only entry ending in a fixed object). Please change "by (nat)" to that.

**(6) Removal of DESC₀ and `fam`.** No code is left. `glue`, `gp`, `gin`, `gsq`, `gcmp`, `fam` and their accessors are gone from parse.rs and elab.rs. The `glue` that remains (star.rs, selfpull.rs) is the coherence helper of the first part. `Tm::Des` is the inverse projections, not descent. One stale comment: check.rs l. 1815 lists "the descent square" among the comparison cells.

## Corpus

Default, KLIM_ARROWS_LEGACY, KMU_LEGACY, KLAMC_W2: 0 failures. KLIM_LEGACY: only vignette 75, by design.
