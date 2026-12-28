# Reading of "Cut goals at levels ≥ 1, from the present rules"

*2026-12-23, "Settle chapter 8's multimap judgment", owner of S40(e1). An independent reading of `reviews/cut-goals-higher-levels-2026-12-23.md` §1, checked against `spec/kernel-summary.md` on main (§6 *Structures in multimaps*, *Diagrams as inputs*, *Arrows into a limit*; §11 *Multimaps*). I did not write the note.*

## Verdict

**§1 holds.** The (GB-cut) and (GB-dcut) goals at level n ≥ 1, in a gap outside U's block, are level-0 goals at a list with ⟦Dⁿ⟧ inserted, and they are solved and unique by (lift) and (unit) as the note says. Two steps need more words. Neither changes the result.

## Step by step

**Step 1.** The sheet says "a k-cell between multimaps is a multimap with one more input ⟦Dᵏ⟧" (*Diagrams as inputs*). It also says "a cut never moves it past the bound object" (§11). So a level-n goal in a gap g outside U's block is a multimap (L′, U, R′ ▸ Z), with ⟦Dⁿ⟧ in L′ or R′. ⟦Dⁿ⟧ is a first structure over Γ, so it is an object over Γ, and L′ and R′ are lists of objects over Γ, as *Structures in multimaps* asks. ✓

**Step 2, case 1.** The goal's data are n-cells between the level-0 data, one at each operation, all at the same gap g. That gap is in L or R, which the operation's sources replace in neither. By (shape) each is a multimap (L′, S₁, …, Sₙ, R′ ▸ Z), so together they are a structure in the multimaps (L′, –, R′ ▸ Z). The first case's conditions (Δ first, one carrier, unbased, every target X, every Sᵢ over Γ) are about Δ, not about L or R, so they still hold. ✓

**Step 2, case 2.** For a cone in which every linear source is X, the second case takes any list (W₁, …, Wₙ). With (W, ⟦Dⁿ⟧), an entry e : (A, W ▸ C) becomes (A, W, ⟦Dⁿ⟧ ▸ C). ✓ *For cones with a cell entry*, the note appeals to (lift) at an arrow. Here is how I read that. The list case gives a structure on (W, ⟦D¹⟧). At the cell entry r, that structure is a cell between multimaps out of (W, ⟦D¹⟧). Such a cell has two gaps it could stand in, one on each side of ⟦D¹⟧. The arrows clause says which one, namely the filler m : ∂(φ, r) of the lax square. The clause's conditions are: a cone with no `grpd_k` datum on the carrier, and a last entry that is a cell between multimaps with source X. The cones behind κ_n, lim_{(Dⁿ)°}(const C), meet them. For n ≥ 2 the note cites the k = 1 induction of `cells-of-structures.md` §5, as read in `reviews/cells-of-structures-check-2026-12-23.md` §5. *Wording:* the note says "the list case alone is not enough" without saying why. The reason is the gap of σ_r relative to the shape, and the note should say so.

**Step 3.** This step holds, but it is an induction on n, and the note does not state it as one. Two points:
- *Faces of [σ].* The lift d₀ := [σ] has faces [σ^±] only up to ≡. d₀ precomposed with ∂^± : ⟦Dⁿ⁻¹⟧ → ⟦Dⁿ⟧ at the shape input restricts to σ^±. Putting υ_e into the middle input commutes with precomposing at an input of L′, by a coherence over a planar tree. So (unit) at level n − 1 gives d₀ ∘ ∂^± ≡ [σ^±] ≡ u^±.
- *The sphere.* For n ≥ 2, u⁻ and u⁺ share a boundary w^±. To move d₀ along "the sphere of ≡-cells", the ≡ at level n − 1 has to lie over ≡-cells at level n − 2 between d₀ ∘ ∂∂ and w^±. Those come from Step 3 at level n − 1, a directed-cut goal with prescribed faces w^±. Its uniqueness, from Step 4 at n − 1, makes the two faces' ≡ agree on the common boundary.

With that induction written out, the move is the generic mv coherence of each dimension, and the collars `glue` of (M3) are not needed. ✓

**Step 4.** f ≡ [υ ; f] ≡ [σ] ≡ [υ ; f′] ≡ f′, using (unit) twice and (ind) for the congruence of [–]. ✓ A cell between two solutions over a cell of structures is a multimap with one more shape input, so the same argument applies to it. ✓

**Gaps inside the block.** These are outside the claim, as the note says. They belong to (cut)'s gap condition and to (MIX-intro).

## Against the other reading

`reviews/cut-goals-higher-levels-check-2026-12-23.md` (PR 3427) was written at the same time, and neither reading saw the other. Its G-2 is my sphere point. Its G-1 is one I missed: a goal gap before the apex, at a cone with a cell entry whose shape comes after its source, is not an instance of the arrows clause as written. The clause's own rewriting covers it, by an operation into a cotensor with ≡ end entries and X ⊗ J ≃ X. With G-1 added, the two readings agree.

## What follows

- S40(e1), "goals at levels ≥ 1", is **closed at argument level and read**, relative to the level-0 rows and to the induction of `cells-of-structures.md` §5, by two independent readings.
- The older notes that cited S52(b) for this now point here: `chapter8-brep.md` §3.3 (l. 147, 297), `residuals-unary.md` (l. 109, 151) and `reviews/cen-check-2026-12-22.md` (l. 72).
- *Rocq (N8):* no separate lemma over `Kernel/Lift.v` and `LiftCone.v`. `Kernel/` is to be deleted (`archive/port-scope.md`). In `Core/`, a cut goal at level n is a multimap with a shape input, so the reduction becomes a statement about (lift) in multimaps once shape inputs are in the port. That is the gaps-and-shape-inputs item of N9, which "Settle chapter 8's multimap judgment" owns.
