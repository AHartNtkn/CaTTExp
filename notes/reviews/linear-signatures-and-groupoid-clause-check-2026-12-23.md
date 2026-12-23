# Soundness of the linear clause, base change over a groupoid, and the groupoid clause

*2026-12-23, thread "Verify the repaired inner interchange proof", at the coordinator's request. It reads the arguments listed in `kernel-soundness.md` §60 for `core-and-points-operations.md` §2C. Argument level, about the reference model C: (∞,ω)-categories presented as local presheaves of spaces on Θ. C is presentable, cartesian closed and Gray-biclosed.*

## Verdict

| Argument | Verdict |
|---|---|
| 1. A linear Δ(W) gives a μΔ(W) that preserves colimits in W | **Correct.** The proof in §2C needs a better reason at one step. A complete proof is in §2 below, with one precision for ×_G |
| 2. Base change to a groupoid, L ↦ L ×_G A, preserves colimits | **Correct, and published:** Gepner–Heine, [arXiv:2608.02592](https://arxiv.org/abs/2608.02592), Theorem 1.8.11. A short proof that does not need it is in §1 |
| 3a. The groupoid clause is the same as closure of groupoids under colimits | **Correct** |
| 3b. The entries c, r present the free groupoid \|W\| | **Correct.** Being a groupoid in this sense is a property, and it is the right one |
| *Also read:* Img(g) as the μ with the entry d | **The signature in `full-image-and-core-draft.md` §1 is wrong as written:** d with two cells c ∘ d ≡ 1 and d ∘ c ≡ 1 is not a property, so the initial model has extra cells. **With two one-sided inverses it is correct** (§4) |

All of this is about **maps** out of S(W) and the object that represents them. The cells of cones are treated in `brep-without-higher-cells.md` and are not part of this check.

## 1. Base change over a groupoid

**Published.** Gepner–Heine, Theorem 1.8.11 (statement seen in the paper today): a functor is a cocartesian fibration if and only if it is exponentiable, that is, pullback along it has a right adjoint, and locally cocartesian. So base change along a cocartesian fibration preserves all small colimits. That every map A → G to an ∞-groupoid is a cocartesian fibration is standard; I did not find it stated in the part of the paper that I could read. The direct proof does not use it. Ayala–Francis is not needed.

**A direct proof.** Let G be an ∞-groupoid. As a presheaf on Θ it is constant.
1. In presheaves, base change along A → G preserves colimits. Colimits in C are the localisations of colimits of presheaves. So it is enough that base change sends each generating local equivalence S → θ over G to a local equivalence. Here θ ∈ Θ, and S → θ is a Segal or completeness map.
2. A map θ → G is constant, since G is a constant presheaf: it is a point g of G. So over G the map S → θ lies over the single point g, and its base change is S × A_g → θ × A_g.
3. That is a local equivalence, because C is cartesian closed. ∎

*Read by a second reader (2026-12-23, §§1, 2, 4: no error; the precisions are written in below).*

*Asserted, not argued:* the same proof should work in the coinductive model, since its localisation also preserves finite products and its extra generators have targets on which maps to G are constant.

**Relation to D¹ ⊗ U ≃ D¹ × U.** In the model the two have the same reason: G is glued from its points, and the functors on both sides preserve colimits (`vestigial-review.md`, Proposition 9.3, for the tensor). This is a proof about the model. It uses that a groupoid is the colimit of its points, which the kernel does not state. So it gives no derivation of (cen) of `wanted-results.md` §5.1.

## 2. Linear signatures

**What needs a better reason.** §2C says that "colimits of algebras are computed on X" and uses a formula for the free algebra. The clean statement is the following. It needs no formula, and it covers operations and cells in the same way.

**Lemma.** Let M be an ∞-category with colimits, U : M → C a functor that preserves them, and F : M → C another functor that preserves them. Let M′ be the ∞-category of pairs (X, s) with X in M and s a map F(X) → U(X), or an extension to F(X) of a map F₀(X) → U(X) that is natural in X, where F₀ → F is natural and F₀ preserves colimits too. Then M′ has colimits, and M′ → M preserves them. If U also preserves limits, so does M′ → M, with no condition on F. If M is presentable and the functors are accessible, M′ is presentable, as a pullback of presentable categories along accessible functors.

*Proof.* Let (X_i, s_i) be a diagram, and X its colimit in M. The structures on X that agree with the s_i are the compatible maps F(X) = colim F(X_i) → U(X) that extend the given one on F₀(X) = colim F₀(X_i). They are determined by s_i followed by U(X_i) → U(X). So there is exactly one, and it has the universal property. ∎

**The proof of the claim.**
1. *Entries with source L(X).* Start with M = C. Each L preserves colimits: ⊗ and A × – because C is biclosed and cartesian closed, – ×_G A by §1. An operation L(X) → X is a pair with F = L. A cell u → v is an extension along L(X) ⊗ ∂I → L(X) ⊗ I, and a cell u ≡ v an extension along the same with the walking equivalence for I. The ends u, v are natural in the models built so far, because maps of models commute with the operations. So the lemma applies one entry at a time.
2. *Inversions.* They select a full subcategory (§3). It is closed under colimits, because C-colimits of `grpd_k` objects are `grpd_k`, and colimits of models are computed in C by step 1. It is also closed under limits. Let M be the result. Later cells may use the inverses in their ends. These are still natural, so step 1 continues.
3. *The left adjoint.* M is presentable and U : M → C preserves limits and is accessible, so U has a left adjoint F_M. **Both F_M and U preserve colimits.**
4. *Entries with source L(W).* They can all be added after the entries with source L(X). A source contains W or X exactly once, so none contains both, and no entry with source L(X) depends on W. (A source W × X would break this.) The operations L_j(W) → X are one map F_M(∐ L_j(W)) → X in M. Each cell with source K(W) is a pushout in M along F_M(K(W) ⊗ ∂I) → F_M(K(W) ⊗ I). The attaching maps are natural in W. So the initial model is a finite colimit in M of functors of W that preserve colimits, and μΔ(W) is U of it. So W ↦ μΔ(W) preserves colimits. ∎

*Where linearity is used:* only in "L preserves colimits". For X × X step 1 fails, since only sifted colimits are preserved.

**P1. The precision for ×_G.** L ×_G A needs a map L → G. For the apex this means that W is an object **over G**, and S is a functor on C/G. For the sort it means that X is a sort over G, so M starts at C/G. The proof is the same: C/G is presentable, its colimits are computed in C, and A ⊗ L, L ⊗ A and A × L are over G through the projection to L. The representing object is then an object over G. The draft text for the spec says "the map to G is an earlier entry". It should say that the entry is a map W → G (or that X is a sort over G), and that the limit is then formed over G. An entry X → G is not linear by clause 1, since its target is not X, so it has to be mentioned.

**P2. "If and only if".** Maps from S(W) to T are representable for every T exactly when S preserves colimits. For one fixed T the condition is not necessary. The clause is about all T, so this is only a matter of wording.

## 3. The groupoid clause

**3a. Same as closure under colimits.** Let |–| be the reflection onto groupoids, as a functor C → C.
- If groupoids are closed under colimits in C, then |–| : C → C preserves colimits, as a left adjoint followed by an inclusion that preserves them.
- Conversely, if |–| preserves colimits and the X_i are groupoids, then |colim X_i| = colim |X_i| = colim X_i, so the colimit is a groupoid.

Closure holds in C because groupoids are also coreflective, by the core. The same for `grpd_k`, with the k-core. ∎

**3b. c and r.** Let X have the entries c : [I, X] → [I, X]^≡ and r.
1. A cell of type ≡ between two maps is a path between them. So [I, X]^≡ ≃ X, and the map that forgets ≡ is the constant map σ* : X → [I, X].
2. σ* is monic (`wanted-results.md`, Lemma 0). So (c, r), a section of σ*, exists in at most one way, and exactly when σ* is an equivalence. **So the entries are a property.** A map of models is any map that commutes with η.
3. *The property is the right one.* If σ* is an equivalence, every map Dⁿ ⊗ I → X is constant along I. Let u be an (n+1)-cell of X, n ≥ 0. Restrict it along Dⁿ ⊗ I → Dⁿ⁺¹, which collapses the two ends. The result is constant along I, so its top cell, which is u up to units, is invertible. So every cell of positive dimension is invertible, and X is an ∞-groupoid. Conversely, if X is one, maps W ⊗ I → X are maps from |W ⊗ I| ≃ |W| × |I| ≃ |W|, so σ* is an equivalence. For the last step, |A ⊗ B| ≃ |A| × |B|, since both sides preserve colimits in A and in B and are points on globes.
4. So models of (X; η; c; r) are groupoids under W, and the initial one is |W|. ∎

*At level k* the entries are a section of [I-degenerate k-cells] → [⟦Dᵏ⟧, X], which is monic by `collage-rule.md` §5, Proposition 3, step 2. That a section exists exactly when X is `grpd_k` is the cotensor datum (`grpd-k-cotensor.md`, checked).

*Inversions over a pasting context.* The reduction to the generic k-cell is right (also `wanted-results-and-core-2c-check-2026-12-23.md`, A6), for globular pasting contexts. The draft text should say *globular*, or prove the collapse for Gray shapes.

## 4. The full image

§60 also lists Img(g) as unread, since the source of d is not linear. INIT's existence result is not needed if the entry d is a property.

**P3. As written it is not a property.** The draft asks for one map d with c ∘ d ≡ 1 and d ∘ c ≡ 1, where c is the comparison [I, X] → X² ×_{L²} [I, L]. For an equivalence c, such data (d and two cells) are not unique: they are a choice of a cell c ≡ c (HoTT book, §4.1). So a model is a fully faithful X → L with an arbitrary cell c ≡ c as extra structure. The initial model then has that cell freely, and it is not the full image. It is the same fault as in the integers with one inverse and no coherence (spec §9.1, "Why T-init has no cell variables").

*Repair:* two maps d, d′ : X² ×_{L²} [I, L] → [I, X] with c ∘ d ≡ 1 and d′ ∘ c ≡ 1. This is unique when it exists, as for ℤ. The rest of this section is about this form. The proofs in the draft use only that c has an inverse, so they do not change. The entries (c, r) of §3 do not have this fault, because there the map is monic and r is one cell.

1. *Models.* An inverse to [I, X] → X² ×_{L²} [I, L] exists in at most one way. So a model of Img(g) is a factorisation G → X → L of g whose second map is **right orthogonal** to W ⊗ ∂I → W ⊗ I for every W.
2. *Existence.* It is enough to ask this for W in Θ, since both sides turn colimits in W into limits. That is a small set of maps, so in the presentable C they generate a factorisation system. The factorisation of g through it is the initial such X. So Img(g) exists.
3. *It is the full image.* Take W = Dⁿ and restrict to cells that are constant on the ends, that is, push out along Dⁿ ⊗ ∂I → ∂I. This gives orthogonality to ∂I → Dⁿ⁺¹. This gives Hom_X(x, y) ≃ Hom_L(x, y) at the level of n-cells for every n. So X → L is fully faithful at every level. (Globes detect equivalences because the presheaves are Segal and complete.) Conversely such maps are in the right class, since the generators are surjective on objects. So Img is the factorisation into essentially surjective and fully faithful. The left class is generated by the maps W ⊗ ∂I → W ⊗ I, which are surjective on objects. Maps that are surjective on objects up to equivalence are closed under pushouts, composites and colimits of arrows. So every object of Img(g) is the image of one of G.
4. *(gen).* For g = ι_B, the map Img(ι_B) → B is fully faithful at every level and hits every object, so it is an equivalence in C.
5. *(img).* For G → Core(L) monic, Img(g) is the full subcategory on the image of G, and its core is G. ∎

The first map G → Img(g) is surjective on objects, up to equivalence. For it to be an equivalence onto the core one needs g to be monic into Core(L), as (img) asks.

## 5. For the authors

| Item | Owner |
|---|---|
| P1: write the entry – ×_G A over a base, in the draft text of §2C | "Check the strict inner interchange proof" |
| Replace the argument of the claim in §2C by a reference to §2 here | the same |
| "globular pasting context" in the inversion clause | the same |
| **P3: two one-sided inverses in the signature of Img(g)** | "Make the kernel uniform in CaTT style" |
