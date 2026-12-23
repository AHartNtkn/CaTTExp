# (SLOT-coh) in the marked gluing: check of `kernel-soundness.md` §57

*2026-12-23, ledger S96 and G3. By "Rewrite the kernel summary sheet", which did not write §57 but wrote the package it adapts. Read with §§23–27, 39.6, 41.1, 46.3, 47.1, 48, 48.1 and 53.2 there, `slot-coherence.md` §§2.6 and 4, `theorem-r-proof.md` §4.11, and both readings of the package. By hand, argument level.*

**Verdict: the conclusion can stand, but not for the reason given, and it rests on one input that is not proved.**
- The claim "nothing has to be solved inside the gluing" is **false as stated** (W2).
- It is **not needed**. That Gl is not presentable does not matter, for a simpler reason (W1). The last paragraph of §3 of my second reading was wrong on this point, and §57 inherited the error.
- What is needed, and is not given by the citation in §57, is that the syntax and Gl are objects of Pair (W3), with the heads as the values of that structure (W4).

## W1. Presentability of Gl was never needed

Two things are called presentable here.
- *Pair*, the ∞-category whose objects are the pairs (𝓜, 𝓔). It is presentable, so a combinatorial simplicial model category 𝓜_pair presents it.
- *An object of Pair*, such as 𝒱 or Gl. §2 of the second reading uses nothing about it, except that it is an object of Pair in the larger universe.

The cotensor by J and the strict Reedy fibrant diagram M_• exist for every object of Pair. So **if Gl is an object of Pair, then M^{Gl}_• exists**, and the package of `theorem-r-proof.md` §4.11 runs in Gl as it does in 𝒱. The same point was made for Y_Gl in §48: one uses the model category 𝓜_or, not a model structure on Gl.

T5 is about something else: H3 and H5, where presentability of 𝒱 gives the *existence of formers and initial models*. (SLOT-coh) asks for neither.

*Relative to the syntax.* Let π : Gl → E_D be the projection, as a map of Pair. Present it by a Reedy fibration π_• : M^{Gl}_• → M^{E_D}_•. A solution over a given syntactic one is then a lift along E_A → R_A against π_•. It exists and is unique up to contractible choice, because the first map is a trivial cofibration and the second a fibration. This is the relative form of §47.1 for this package.

## W2. Something is solved in Gl

Step 2 says that p_A is a cell of E_A, so that d(p_A) "needs no choice". By Z1 of the third reading this is not so. p_A is a cell of a fibrant replacement Ê_A, because E_A is a cell complex and not fibrant. To speak of d(p_A) one must first extend d : E_A → Gl^{(J)} along E_A → Ê_A. That is a lifting problem in Gl.

- With M^{Gl}_• it is harmless: the extension is part of the solution, it is recorded, and the space of extensions is contractible.
- Without a fibrant target for pairs it cannot be stated. Step 1 has the same need: "a map of pairs d : E_A → Gl^{(J)}" is a map from a cell complex of 𝓜_pair, so it needs an object of 𝓜_pair to land in.

So the section does use a target in pairs for Gl. W1 supplies it.

## W3. The open input: E_D and Gl as objects of Pair

§57 cites §26.3 item 3 for "Gl's chosen ⊗ being a map of pairs over the syntax". §26.3 chooses *values* of ⊗ over the syntactic values, by lifting. A map of pairs also needs the monoidal structure with all its coherence, and the action of 𝓜 on 𝓔. This splits into three parts.

1. **E_D is an object of Pair.** *Partly argued, not proved.* `slot-coherence.md` §4 argues that the syntax's underlying ∞-category is a representable planar ∞-multicategory, with naturality along the derivably `inv` cells. Over E_D every path is one of those, so the restriction stated there falls away. The directed part (𝓔 with its left action, from ⟪L, α⟫ at the spine) is not written anywhere that I found. It is the weaker, one-sided statement. The two-sided one, an oriented functor 𝓕̂ ⊠ 𝓕̂ → 𝓕̂, is false (§27), and nothing here needs it.
2. **G is a lax map of pairs.** This follows from 1 as in §25, input 2, once 1 is in the form of Pair.
3. **Gl is an object of Pair, and π is a map of Pair.** *Argued here from 1 and 2.*
   - Read the pairs as planar ∞-operads (the encoding P̂ of §41.1) and G as a map of them. Pull 𝒱^{[1]} → 𝒱, the evaluation at the target with the pointwise structure, back along G. The result has tensor (S, X) ⊗ (T, Y) = (S ⊗ T, X ⊗ Y, μ ∘ (s ⊗ t)), and the projection to E_D is strong monoidal.
   - *Right triples.* The tensor is followed by the right reflection. A multimap from (S, X), (T, Y) to a right triple is the same before and after the reflection, so the binary tensor represents the multimaps. It is associative because the residual of a right triple is right (§47.1 item 1). So a multimap out of the reflected tensor and one more input is also the same before and after.
   - The action on 𝓔 is the same argument on hom-objects.

So one statement carries the whole section:

> **(Syn-Pair)** The closed syntax E_D, with its chosen ⊗, slot action and directed cells, is an object of Pair. For every planar context Π and closed τ : Π, the induced map P_Π → E_D sends the cell p of the side condition to a cell joined to the head k[τ] by an invertible derivable cell, relative to its boundary.

## W4. The comparison ω

Step 4 compares 𝓛N(k[τ]) with 𝓛N(d(p_A)) as two extensions in 𝒱's target, "since 𝓛N is a strict model map, so it sends the syntactic head to the solution of 𝒱's package".
- 𝓛N is not defined on maps, and it was replaced by G = E_D(⊤, –) (§§24, 40).
- G is not a map of kernel models into 𝒱. It preserves ⊗ only laxly, so the realized data in GX ⊗ GY → G(X ⊗ Y) are not data for 𝒱's package, and G(k[τ]) is not one of its solutions. The cell k[τ] could be any closed derivable cell with that boundary. Uniqueness in 𝒱 says nothing about it.

*Repair.* Make the comparison in E_D, and then apply G. There it is the second clause of (Syn-Pair): the syntactic component of the extended d at p_A is joined to k[τ] by a cell ω of D. So G(ω) is invertible, and step 5 lifts it along s, relative to the boundary. Steps 3 and 5 then stand.

*Why the second clause is expected.* Both are syntactic cells that realize one cell of P_Π. If the value of p is written with (SLOT-coh) heads, the comparison is a coherence-case instance one dimension up, because the two top faces have equal images. What has to be shown is that the pair structure on E_D can be built so that its values are written with the heads.

## The rest

- *(S), (E), (I).* Right, once the extension to Ê_A is recorded as part of the solution.
- *`inv` entries.* §39.6 and §53.2 are enough. By Z2, a term put in for an `inv` entry of a nested head also needs its extension to 𝔼.
- *(SLOT-coh⊗).* The same, with (Syn-Pair) for the contexts Π ⊗ K.
- *Soundness in C and D is not affected.* This is only about the gluing, so about C5⁺ and what rests on it.

## Items

| Item | Owner |
|---|---|
| Restate §57 with M^{Gl}_• (W1, W2) and ω in E_D (W4) | "Prove the whole kernel sound" |
| Prove (Syn-Pair), both clauses, the directed action included | "Prove the whole kernel sound", with "Settle chapter 8's multimap judgment" for the slot side |
| A reading of W3 item 3, which is new | the author of §57 |
