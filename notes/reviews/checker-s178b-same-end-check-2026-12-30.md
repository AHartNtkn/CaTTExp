# Review: S178(b), cells between cell variables, and the same_end_coh widening (PR 4531)

Reviewer: the review thread, 2026-12-30. Squash commit 74334efc2 on main; only `checker/src/slotcell.rs` changes in `src`.

**Verdict: part (1) and widening (a) are right. Widening (b), as written, has no proof, and I recommend a variant that has one and changes no verdict.**

## Part (1): a cell above the lowest level goes between cell variables

`check_slot_cell_head` now refuses an entry above the lowest level whose ends are not earlier cell variables. This is the sheet's §2 *Operation-free* clause: after the cells of type ≡ are contracted, what is left must be ⊢ps. It closes the case from my S176 review: `GT`'s T : cj(refl, refl, b) → cj(refl, refl, b₂). unitEnd, reflEnd and reflEnd2 are refused. **Right.**

## Widening (a): a mixed head at refl, read through its contraction

On the sheet (§4, *In SC*), a coherence over a context with cells of type ≡ has the value of its contraction. So reading mv(m, k₀, k₁) at refl as m, and asking whether that is an identity, is exactly SC. **Right.**

## Widening (b): a gap head over lower-dimensional entries whose instance has equal ends

The question was: is (b) ever true of a cell that isn't an identity? The argument given ("over a context with no cell of the type's dimension, a cell x → x of the free structure is the identity") is about the generic head, over Δ. The condition tests the **instance**: `infer(c)` at the arguments. If σ makes two different generic ends s ≠ u into the same term, the head's value is a cell from ⟦s⟧ to ⟦u⟧ in 𝔉(Δ) that is not an endo-cell there. Its image under σ need not be an identity: an interchanger at an Eckmann–Hilton-like instance is the standard example. I could not build such an instance. Interchanger ends differ in the order of factors from different vertices, and with whiskerings written as different heads, no substitution I tried made them equal as terms. But I have no proof that none exists. The condition is a syntactic test on instances that the argument does not cover.

**A version with a proof:** test the head's own type, `cell_parts(hd.ty)`, instead of the instance's. If the generic ends are equal and the head was accepted, SC says 𝔉(Δ) has exactly one cell s → s. The identity is one, so the head's value is the identity, and so is every instance. This needs neither the dimension condition nor any argument about interchangers. I made that change locally and ran **all 150 vignettes** against main. Of 99,767 items, **none changes its verdict**. 124 (unitBeside to unitBeside3), 163 and 166 (XR, XA) all pass. So the uses in the PR are all generic identities (io, id0 of a map), and the instance test is not needed for them.

The change:

```rust
// slotcell.rs, same_end_coh, condition (b)
-                if let Ok((_, s, u)) = self.infer(c).and_then(|ty| self.cell_parts(ty, "(planar)")) {
+                if let Ok((_, s, u)) = self.cell_parts(hd.ty, "(planar)") {
```

## Open

S178(b) can close once (b) tests the generic head, or once someone proves that no instance of an accepted head over lower-dimensional entries has equal ends unless it is the identity. The first is one line and is proved. Owner: the thread that wrote PR 4531 ("Derive the coherence rule's equations").
