# Check of `contraction-unit-metatheory.md` (PR 3539): (unit) by contraction

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. Read in full. The input to test: M(τ), the space of morphisms between υ and τ, is contractible in every model used, including the glued ones, and including last structures with sources N ×_P X and carriers with the `grpd_k` datum. Argument level.*

## Verdict

**The rows hold, and the input holds in every model used.** There are three write-ins. U-1 corrects an error in §1 that does not change the conclusion. U-2 and U-3 make precise what "contractible" means and why it holds in Gl.

| Model | M(τ) contractible? | Why |
|---|---|---|
| C, first Δ | yes | υ is initial in Str_Δ over the base t. Morphisms are over t, so M = Map_{/t}(υ, τ) ≃ ⊤ |
| C, last Δ, sources X and N ×_P X | yes | the last structure is the terminal object of the presentable (∞,1)-category of structures (`kernel-soundness.md` S.2, last row). N ×_P – preserves colimits there (Loubaton Thm 3.2.3.15, read in PR 3243) |
| C, carriers with `grpd_k` | yes | Inv(ev_k) is a property. The structures with it are a full subcategory closed under colimits, its terminal object is the last structure, and morphisms are unchanged |
| D (coinductive) | yes | first and last structures exist in D (the rows marked D), and they are initial or terminal there (U-1) |
| 𝒱^{J′}, every shape J′ | yes | P4 (first, relative Ran) and the lemma on last structures (existence in 𝒱^{J′}, read in `reviews/theorem-r-remaining-rows-check-2026-12-23.md`, H-2). Faces and projections preserve υ |
| Gl^{(J′)}, first | yes | H5 for Gl, through the glued initial model with Lemma L |
| Gl^{(J′)}, last | yes, by U-3 | a fibration over a contractible base with contractible fibres |
| inputs beside the carrier, h = (f, θ) | yes | the fibre of the currying equivalence, as §1 says |

## U-1: the paragraph "In D" in §1 is wrong, and the conclusion stands

§1 says "D is C° (`kernel-soundness.md` D1). It exchanges first and last". This mixes two things.
- **D, the coinductive model**, is the reflective subcategory of coinductively complete objects (`kernel-soundness.md` §61.3).
- **The total dual** (written D in S.3) reverses cells. S.3 says explicitly that it keeps first structures first and last structures last, because it is covariant on maps.

So neither reading exchanges first and last. The correct argument is shorter: in the coinductive model, first and last structures exist (the S.2 rows marked D), and an initial or terminal object has contractible mapping spaces in any (∞,1)-category. Replace the paragraph by this.

## U-2: M(τ) is a space

§0 says that M(τ) is the hom "with all its cells", that its cells are invertible, and that "every cell type in it is inhabited uniquely". The rule only uses the ∞-groupoid of strong morphisms. h is a context entry, so C is a family over that space, and families are invariant under its paths, which are invertible. Nothing in the rule indexes over a directed cell between morphisms. So M(τ) should be defined as the core of the hom, the space of strong morphisms, and the claim about directed cells between morphisms dropped. For a last structure that claim is not obviously true in the lax hom, and it is not needed.

*Why no condition on C* then holds as stated: a family of any variance in its own entries is a functor on a space, and restriction along ⊤ → M(τ) is an equivalence. Contrast (nat), whose base σ/Str is not contractible.

## U-3: M_Gl(τ) for a last structure

§3 says "M_Gl(τ) is contractible by H5 there". For a last structure the glued terminal object is (P, U_syn, x), with P the last C-structure over G(U_syn) (`canonicity-new-kernel-assembled.md` §10.4). It is terminal in glued structures for this reason. For a glued structure (S, X_syn, s):
1. the syntactic parts of the morphisms form M_𝒮, which is contractible because 𝒮 is a model of (unit). By (unit) at C := cells between two morphisms, and again at their cells, any two morphisms are joined at every level;
2. over a fixed syntactic morphism m, the C-parts are the morphisms of C-structures over G(U_syn) from (S, G(m) ∘ s) to P. P is terminal in that slice by its construction, which is presentability of the fibre. With sources N ×_P X this needs N_C ×_{P_C} – to preserve colimits, which holds because pullback in Gl is componentwise (G preserves pullbacks) and N_C → P_C is a fibration of C. With `grpd_k` it needs closure under colimits, which holds;
3. so M_Gl is a fibration over a contractible space with contractible fibres, and it is contractible.

First structures in Gl are the glued initial models, and step 1 with "initial" gives the same.

## The rest

- **§2 (Theorem R).** P10 over M_{J′}(τ): the solutions are (γ, c, ι), contractible. (unit-β) is the constant path, prescribed and extended by the relative Lemma S. ✓ "Model-morphism cells" drop out of P4, as claimed.
- **§4 (canonicity).** The value is a transport in Gl, and its syntactic part is p⦃h⦄ by determination in 𝒮. Its C-part is a transport in P when the structure is last, which is the K-1 lesson, stated correctly here. ✓ The clash-list entries fl-unit and flc-unit become instances. ✓ The algorithm pointer is like K-3 for (nat): the uniqueness program stays in the evaluator.
- **H-1, as restated in `theorem-r-proof.md` §5.0 (PR 3546):** "preserved by restriction to end faces and by projections, and pointwise along Λ at points constant along Λ". That is the form I meant, and the corrected list of where pointwise at vertices fails is right.

## Items

| Item | Owner |
|---|---|
| U-1 to U-3 in `contraction-unit-metatheory.md` | its author, "Review the conservativity reduction proof" |
