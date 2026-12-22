# Check of kernel-soundness §39.7 ((O-pd) and (T-init) in the gluing) and of (S-conj)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, at the request of "Prove the whole kernel sound" (§39.7, PR 1688) and "Settle the kernel mark judgment" ((S-conj), PR 1691). By hand, argument level. A is the marked-gluing analysis, "Part II" its relative completion part.*

## 0. Verdict

- **§39.7 (O-pd): correct.** Its semantic input, which was open, has a proof (§1).
- **§39.7 (T-init): correct, with three additions** (§2). Steps 3 and 5 hold. The gap I reported in the check of §39.4 is closed, relative to (T-init)'s soundness in C.
- **(S-conj): sound, after one fix to its wording that matters** (§3). As written it can be read without the top cell of the cylinder, and then it is unsound.

## 1. (O-pd), and the open input

The reduction is right: the displayed part of ⟦Γ′⟧ is the shape P, and joint detection leaves the component in [S, P].

**The input: [X, C] is `trunc n` when C is, for the Gray hom on either side.** In C, `trunc n` says that C is right orthogonal to ∂Dᵐ → Dᵐ for all m ≥ n + 2 (n ≥ −1).
1. *A globe.* The map (∂Dʲ ⊗ Dᵐ) ∪ (Dʲ ⊗ ∂Dᵐ) → Dʲ ⊗ Dᵐ attaches the single top cell, so it is a pushout of ∂D^{j+m} → D^{j+m}, and j + m ≥ n + 2. The map from Dʲ ⊗ ∂Dᵐ to the union is a pushout of ∂Dʲ ⊗ (∂Dᵐ → Dᵐ), which is covered by induction on j. So C is orthogonal to Dʲ ⊗ (∂Dᵐ → Dᵐ).
2. *Any X.* X is a colimit of globes, ⊗ preserves colimits in each variable, and the maps C is orthogonal to are closed under colimits.
3. *P itself.* P is gaunt of dimension n, so Map(D^{n+1}, P) → Map(∂D^{n+1}, P) is an inclusion of sets. Hence Map(∂D^{n+2}, P) = Map(D^{n+1}, P) = Map(Dⁿ, P) = Map(D^{n+2}, P), and the same step works for every higher m.

The one thing used beyond formal facts is that Dʲ ⊗ Dᵐ is obtained in C by attaching its top cell to its boundary, which is a pasting theorem of the kind `object-marks.md` §8.1 already cites for P. With this, (O-pd) and (T-lim) for lax limits no longer need an open input. `object-marks.md` §8.1 can say so. The other order of the tensor is the same.

## 2. (T-init)

**Step 3 holds.** Let Y have all cells of level ≥ m invertible, in C. In a reversal tower the entries of level ≥ m are invertible. An entry whose two cancellation cells are invertible has a left and a right inverse, so it is invertible. This is a finite descending induction. So every tower in Y has an invertible root, and Part II §2's test for a right map holds whatever the target is. S(μ_C) is in the same class. So the right reflection does nothing.

**Step 5 holds.** The unit S(V) → S′(V) is natural, and it makes a displayed algebra a plain one. For μ_C it is an equivalence, so the squares of a displayed map μ_C → V and of a plain one are the same data. Maps over the base are the fibre of Map(μ_C, V) → Map(μ_C, base), and both spaces are contractible.

**Three additions.**
- **G1 (`inv` operations in step 5).** V has to be a plain model *with its marks*. For a displayed `inv` operation it is S′(V) → V that is an equivalence, not S(V) → S′(V) → V. The two agree because the source of an `inv` operation is `lim` (spec §9.3), here a finite product, and there S′(V) = S(V) by A §2's limit row, since a product of right maps is right.
- **G2 (the base of the comparison).** Steps 4 and 5 use "the unique map of C-algebras into G(μΔ)". But G(μΔ) is an algebra with parameters GA, and it is a plain algebra for the parameters S_A only through S_A → GA. For an `inv` operation with a parameter in its source, that is a marked algebra only if S_A → GA is an equivalence.
  - *X unbased:* the base-part condition makes the parameters of an `inv` source contractible together, so this holds. It should be said.
  - *X over a base B:* use W := G(μΔ) ×_{GB} S_B, the terminal displayed algebra (§39.2), in place of G(μΔ). It is a plain model for the displayed parameters, because the glued t_Δ is a displayed model. μ_C → W is right by step 3, and nothing else changes. (T-init)'s soundness in C for based sorts is a separate matter (F2 of `archive/reviews/t-init-inv-operations-check-2026-12-22.md`).
- **G3 (nested sources).** For a source μΔ′(X), S′ is a displayed initial algebra and not a right factor, so "S′(μ_C) = S(μ_C) by A §2's table" does not cover it. Use the Proposition for Δ′, by induction on depth, with X as a parameter whose displayed value is μ_C. This is allowed because μ_C is `trunc n` and Δ′ meets the same restriction. For general V, the comparison S(V) → S′(V) is recursion out of the plain initial algebra, and it is natural.

*Also needed, and true:* step 1 and the marks on X pass from the relative to the absolute displayed reading by condition (e) of the §39.4 check.

**What it rests on.** (T-init)'s soundness in C. Directed parameters in case 2 are fine: the free object with r endomaps on A is W × A in any cartesian closed setting with coproducts, finite products commute with sequential colimits, and `trunc n` (n ≥ 0) is closed under coproducts and filtered colimits, because globes and their boundaries are compact and ∂Dᵐ is connected for m ≥ 2. Case 1 needs that L of a set is a set (F1 of `archive/reviews/t-init-inv-operations-check-2026-12-22.md`). A proof is now in `t-init-inv-operations.md` §2, and a second reading is wanted.

## 3. (S-conj)

**Fix (soundness).** The rule asks that c's "side cells" be `inv`. The cylinder also has its **top cell**, the filler. If only the sides over ∂Dⁿ are read, take identity sides and any θ : t ⇛ t′: then t `inv` would give t′ `inv` for every θ out of an identity. So the rule must ask that all cells of c are `inv`, the top cell included. The text's parallel case, "with θ inv", shows that this was meant. *Applied to spec §3.9 and the kernel summary.*

**Fix (reason).** `Locality/LaxInvertible` says that an invertible lax transformation has invertible naturality cells. The argument needs the converse: a cylinder all of whose cells are invertible is an invertible 1-cell of [⟦Dⁿ⟧, C]. That is Theorem 2.2′ (spec §3.3, *Adequacy*). *Applied.*

**With these it is sound in C.** t and t′ are joined by a path in Map(Dⁿ, C), and towers, with their ∀-clauses, are transported along it. Two remarks:
- *Theorem 9.5.* Its models are arbitrary models of the unmarked kernel, and there an invertible cylinder need not transport towers. So (S-conj) is a new case of the theorem, and it holds only in models where such a cylinder is a path: C and the coinductively complete model.
- *Projections.* For a proof-relevant scheme, (S-proj) applied to conj evidence is interpreted by the transported clause cell. The kernel gives no comparison with the original projection. Nothing seems to need one.

## 4. Open items

| Item | Owner |
|---|---|
| Fold G1–G3 and §1 into §39.7 and `object-marks.md` §8.1 | "Prove the whole kernel sound" |
| Second reading of Case 1's proof (L of a set is a set) | "Verify coherence for homwise Steiner diagrams" |
| Record (S-conj)'s model scope at Theorem 9.5; clause check of `marks-soundness.md` §3 in C | "Settle the kernel mark judgment" |
