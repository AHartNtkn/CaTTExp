# Closed structure via pasting types: PL1, units, dualities, Mimram's higher criteria, Gray tensor, PL-ω

> **Current state (2026-12-22):** the kernel's rules are the Gray biclosed rules of F.7.4, with one sort of objects, gap marks and the row (×-out). Current statement: `spec/08-closed-structure.md`; decisions in `design-decisions.md` §3, §10. Parts D, E and F.7 are the source of those rules and of the dualities. The other parts are in [archive/closed-structure.md](archive/closed-structure.md). The summary table covers all of them.

*2026-11-18. Ledger items D7–D12 (`open-issues.md`). Builds on `archive/conjectures/planar-pasting-types.md` (PL1, PL-ω), `internal-hom.md` §5–§6, `pseudo-vs-gray.md` R5 and §3. Machine checks: `scripts/pl1_check.py`, `scripts/duality_check.py`, `archive/agda/src/CaTTExp/GrayDuality.agda`.*

## Summary

| Item | Result | Status |
|---|---|---|
| **D9** PL1 | **Proved.** In the free unit-free biclosed monoidal category, a balanced sequent has at most one morphism (Part A, Theorem A). The proof is a direct sequent-calculus argument: two factorization lemmas plus connectivity. The "faithfulness lemma" the literature route needed is no longer an input; it becomes a corollary (Corollary A3), as does the non-symmetric Kelly–Mac Lane theorem (equal linking ⇒ equal morphism). Steps 2–3 of `archive/conjectures/planar-pasting-types.md` §2 are written out in full, for the theory with ⊗ (Theorem A4, with the generalization Lemma A5 proved by a sign invariant on unification). | closed |
| **D10** Units | **Balanced is not enough** once a unit is present: the triple-dual endomorphism is a second morphism of a balanced, provable sequent (Part B.1). **A contractible class that does work**: sequents that normalize, under the canonical unit isomorphisms and invertible rules, to a unit-free pasting sequent or to ⊢ I (Theorem B). Completeness of the resulting theory UL_I is proved in outline (B.3). **B.4:** Theorem A extends to empty antecedents, which enlarges the contractible class, and fullness reduces to one lemma about closed terms. | contractibility proved; fullness proved (Theorem B6); faithfulness proved (Theorem B8, D10b closed): the term model of UL_I\* is the free biclosed monoidal multicategory with unit |
| **D8** Dualities under L | **Classified.** A duality D_K on Steiner complexes commutes with ⊗ (canonically) iff K ∈ {∅, all}, and reverses it iff K ∈ {odd, even}. Every other duality turns ⊗ into a *twisted* tensor. For two-tier L: the ambient dualities D_J that are symmetries are exactly J ∈ {∅, {2,3,…}, odd, {1,2,4,6,…}}. Those that swap lax and oplax are J ∈ {{1}, all, even, {3,5,7,…}}. Every other J sends L to a mixed-orientation theory L_ε. The orientation-parameterised kernel is the family L_ε, on which the whole duality group acts transitively, and freely up to the global sign (Part D). Agda: the sign lemma and the classification. | closed (kernel family designed; implementing it is part of E1's checker) |
| **D12** Mimram's higher criterion | The tool (commit `69bb11a`) has **two** higher criteria, read off the source: a *reversible* one, for (∞,1), which contracts higher hypotheses that have a free endpoint; and a *directed*, globular one (Part C). Re-check of `internal-hom.md` §5.7 against the PDF: four corrections. Soundness of the directed criterion in dimension 2 over graphs follows from Fiore–Saville. **New (C.4, sketch):** the free cartesian closed (∞,1)-category on a set or graph has discrete mapping spaces (normalization by gluing, as in Uemura's ∞-type-theory coherence), hence the reversible criterion is sound. The directed (∞,ω) case is posed as a conjecture (`archive/conjectures/cartesian-closed-higher-coherence.md` Q3). | Rev sound (sketch); Dir beyond dim 2 out to researcher |
| **D7** Gray tensor of arbitrary objects | **Partly unblocked.** B ⊗ ⟦Θ⟧ for *arbitrary* B and representable Θ (and ⟦Θ⟧ ⊗ C) can be given by a colimit-free representability rule over the existing lax hom (lhom), sound by Campion's biclosedness. Lax cylinders B ⊗ D¹ of arbitrary objects follow. The universal property is stated precisely, including higher cells (through the pseudo cotensor). A naive rule asserting the bijection on *all* cells is unsound, with an explicit counterexample at B = C = D¹. Both factors arbitrary still needs [C, –]_lax for arbitrary C, which needs either object-indexed limits (F5) or PL-ω. | **done 2026-11-20**: both factors arbitrary via the biclosed rules of F.7.4 (from the verified r3 answer); E.2 is derived from them. Open: Lemma GB-ext check (D7c), Agda (D7d) |
| **D11** PL-ω | **First test passed by a candidate.** Mimram's directed criterion produces the interchanger in *both* directions, so it fails the test. The candidate "Gray criterion" adds an inversion-set condition on the event order. It produces the lax naturality cell of evaluation and never its inverse (Part F). The ω-version is conjectured to be the higher Bruhat orders, recorded in `archive/conjectures/planar-pasting-types.md` §4. | candidate passes test; general definition and ω-version open |

---

# Part A. PL1: coherence for unit-free biclosed monoidal categories (D9)

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): no kernel rule uses the unit-free, unit and cartesian pasting types; chapter 8 uses the rules of F.7.4.*

---

# Part B. Units (D10)

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): no kernel rule uses the unit-free, unit and cartesian pasting types; chapter 8 uses the rules of F.7.4.*

---

# Part C. Mimram's higher criteria, and the re-check of `internal-hom.md` §5.7 (D12)

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): no kernel rule uses the unit-free, unit and cartesian pasting types; chapter 8 uses the rules of F.7.4.*

---

# Part D. Dualities under L (D8)

## D.1 Dualities and the Gray tensor of Steiner complexes

For K ⊆ {1, 2, …}, the duality D_K reverses cells whose dimension is in K. On a Steiner complex it is
- ∂ ↦ ε∂ on n-dimensional generators, with ε(n) = −1 iff n ∈ K;
- a reversed n-cell swaps its (n−1)-dimensional source and target entries in the table.

So D_K ν(X) ≅ ν(X^ε).

The Gray tensor is ∂(x⊗y) = ∂x⊗y + (−1)^|x| x⊗∂y. Isomorphisms of Steiner complexes preserve bases with sign +1. So the only candidate isomorphisms that respect the generator correspondence (which is what a term-level duality needs) are:
- id: x⊗y ↦ x⊗y;
- sw: x⊗y ↦ y⊗x.

Comparing the coefficients of ∂x⊗y and x⊗∂y for |x| = p, |y| = q:

```
id : D_K(X⊗Y) ≅ D_K X ⊗ D_K Y   iff   ε(p+q) = ε(p)  (p ≥ 1, q ≥ 0)   and   ε(p+q) = ε(q)  (q ≥ 1)
sw : D_K(X⊗Y) ≅ D_K Y ⊗ D_K X   iff   ε(p+q) = (−1)^q ε(p)  (p ≥ 1, q ≥ 0)   and   (−1)^p ε(p+q) = ε(q)  (q ≥ 1)
```

**Proposition D1.** The id condition holds iff ε is constant on dimensions ≥ 1, i.e. K ∈ {∅, all}. The sw condition holds iff ε alternates, i.e. K ∈ {odd, even}.

So:

```
(X⊗Y)^op   ≅ Y^op ⊗ X^op        (odd duality; Chanavat)
(X⊗Y)^co   ≅ Y^co ⊗ X^co        (even duality)       ← the [recall] of internal-hom.md §5.6, now proved
(X⊗Y)^coop ≅ X^coop ⊗ Y^coop    (total duality keeps the order)
```

Every other D_K turns ⊗ into the **twisted tensor**

```
X ⊗_ε Y := D_ε(D_ε X ⊗ D_ε Y),   ∂(x⊗y) = ε(p+q)[ε(p) ∂x⊗y + (−1)^p ε(q) x⊗∂y].
```

The twisted tensor is neither ⊗ nor ⊗^rev. For example, take K = {2} on D¹⊗D³. The 3-generator α⊗s₂ gets the boundary orientation of ⊗^rev, not of ⊗. The 4-generator α⊗c₃ gets the orientation of ⊗, not of ⊗^rev. So no single factor order matches.
- *Checked:*
  - Agda: `GrayDuality.agda`, `IdC↔Const` and `SwapC↔Alt`.
  - Python: `scripts/duality_check.py`, all K ⊆ {1..6} on globes Dᵖ⊗D^q with p, q ≤ 3. The output is exactly {∅, all} and {odd, even}.

## D.2 Which ambient dualities preserve two-tier L

In two-tier L, a wedge ΣΘ₁ ∨ … ∨ ΣΘₙ has hom-shape U = Θ₁ ⊗ … ⊗ Θₙ (execution order, `pseudo-vs-gray.md` §3.1). An ambient duality D_J acts by:
- **on homs,** the shifted duality K = J − 1 = {j − 1 : j ∈ J, j ≥ 2};
- **if 1 ∈ J,** it also reverses the wedge, so the factor order reverses.

Hence D_J maps derivable L-judgments to derivable L-judgments (with the canonical variable correspondence) iff
- 1 ∉ J and id holds for K, or
- 1 ∈ J and sw holds for K.

It maps them to the factor-reversed (oplax) theory iff
- 1 ∉ J and sw holds for K, or
- 1 ∈ J and id holds for K.

**Theorem D2.** Agda (`symmetry-classification`, `to-oplax-classification`) checks the sign arithmetic. The reduction from D_J to the pair (K = J − 1, order reversal iff 1 ∈ J) is the argument just given; in the Agda it is the definition of `Symmetry` and `ToOplax`.

| J | effect on two-tier L |
|---|---|
| ∅, {2,3,4,…}, {1,3,5,…} (odd), {1,2,4,6,…} | **symmetry** (lax ↦ lax) |
| {1}, all, {2,4,6,…} (even), {3,5,7,…} | **lax ↦ oplax** |
| any other J (e.g. {3}, Agda `J₃-not-symmetry`, `J₃-not-oplax`) | **neither**: lands in a mixed theory L_ε |

So 4 of CaTT's 2^ℕ opposites survive as symmetries. Restricted to dimension ≤ 3 (the Gray-category level), this says reversing 1-cells alone swaps lax/oplax, while op (1- and 3-cells) is a symmetry.

## D.3 The orientation-parameterised kernel

Define **L_ε** as two-tier L with supports computed in ν(Θ₁ ⊗_ε … ⊗_ε Θₙ), for ε : {1,2,…} → {±1}.
- L_ε = L iff ε is constant; L_ε = L^rev iff ε alternates.
- Then D_J : L_ε → L_{J·ε} on homs (with the 1 ∈ J reversal), and D_K(X ⊗_ε Y) = D_K X ⊗_{Kε} D_K Y, a one-line computation.
- So the duality group acts on the family freely up to the global sign.

**Practical form.**
1. The kernel implements L_ε. It costs one sign per dimension in the Leibniz formula, and loop-freeness is preserved because duals of Steiner complexes are Steiner.
2. A lemma proved once in L_ε is available in L_{J·ε} for every J by the opposites meta-operation, with no reproof.
3. To use it back in L you need L_{J·ε} = L, which forces J into the symmetry row of D2.

**Worked example.** Prove the lax naturality cell (the operation-case interchanger of `pseudo-vs-gray.md` §3.4) once.
- D_{1}: gives the oplax naturality cell, the same derivation read in L^rev.
- D_{1,3,5,…}: gives a cell of L again; the naturality cell for the opposite transformation.
- D_{3}: gives a cell of L_ε with ε flipping hom-dimension 2. That theory has lax 1-dimensional interchange and oplax interchange between hom-1-cells and hom-3-cells. It is a mixed theory that L does not contain.

Soundness of L_ε is inherited: its models are the D_J-duals of Gray-enriched categories, i.e. categories enriched in ⊗_ε.

**Under uniform L** the analysis is redone in §D.4: the prediction above (every shift J − k must pass the two-tier test) is correct, and it leaves only J = ∅.

## D.4 Dualities of the uniform core V + S (D8, uniform part)

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): it is about uniform L, which the kernel does not use (it is two-tier).*

## D.5 Dualities, ⊗ and the biclosed rules (F.7.4)

*Agda: `archive/agda/src/CaTTExp/Gray/Biclosed/Mirror.agda` (no postulates).*

The biclosed rules involve two dualities, and they must be kept apart.
- **External:** D_J acting on the ambient, as in §D.2–D.4.
- **Internal:** the duality (–)^K acting on objects, X ↦ X^K, a functor of Cat_ω.

Proposition D1 is about the internal one: (X ⊗ Y)^K ≅ X^K ⊗ Y^K iff K ∈ {∅, all}, and ≅ Y^K ⊗ X^K iff K ∈ {odd, even}. D1 is a statement about Gray tensors of Steiner complexes, so it does not depend on the core.

**External dualities with 1 ∈ J do not act on multimaps.** A multimap (X₁, …, Xₙ ▸ Z) is an ambient 1-cell from a tensor of inputs to one output. Reversing it gives a 1-cell from one object to a tensor, which is not a judgment of the system for n ≠ 1. So D_J with 1 ∈ J, including the total duality of Theorem D4(2), sends the biclosed fragment to a "co-closed" system, with left adjoints to ⊗ in place of residuals. That system is not part of the kernel. Only the pure fragment with n = 1 (L itself) carries over.

**Internal dualities: the mirror.** For alternating K, every piece of the biclosed system has a mirror image:
- a multimap X₁ ⊗ … ⊗ Xₙ → Z gives (Xₙ^K, …, X₁^K ▸ Z^K);
- the lax hom A\C goes to the oplax hom C^K/A^K, and C/A goes to A^K\C^K;
- the corollas m, e^ℓ and e^r go to m with swapped arguments, e^r and e^ℓ;
- p_{Δ,Θ} goes to p_{Θ^K, Δ^K}, using D1 for the Gray tensor of contexts;
- a time slot at gap g of an n-ary type goes to gap n − g, so a lax slot (after the data) becomes an oplax slot (before it), matching Cat_ω's (X ⊗ Dᵏ)^K ≅ (Dᵏ)^K ⊗ X^K;
- ⟦Dᵏ⟧^K ≅ ⟦Dᵏ⟧, with source and target swapped iff k ∈ K.

**Proposition D6 (mirror of the rows).** The mirror is an involution on formulas, multimap types and rows. For every row ρ:
- H(ρ*) = H(ρ)* and B(ρ*) = B(ρ)*;
- r_{ρ*}(x*) = r_ρ(x)* for every term x;
- the rows read off M* are exactly the mirrors of the rows read off M. So the candidate templates of the decision procedure (Lemma GB-dec) are mirror-closed.

The pair, probe and unit rows go to rows of the same kind at the mirrored slot, and the left evaluation row goes to the right one and back.
- *Agda:* `mirFm-invol`, `mirM-invol`, `mirRow-invol`, `H-mir`, `B-mir`, `rmap-mir`, `rowsOf-mir`, `rowsOf-mir⁻`.

**What the mirror does to the rest of a template** (paper only):
1. **Directed cuts.** A directed goal d at slot ⟦Dᵏ⟧ inherits its direction from the hypothesis b. In the mirror, b's and d's directions both swap iff k ∈ K. So the mirror of a (GB-dcut) instance is a (GB-dcut) instance, with u⁻ and u⁺ exchanged iff k ∈ K. "No reverse cell" (§8.3 orientation) is preserved.
2. **Collars.** The invertible collars a^± and the comparison cells reverse with their slots. So the mirror of a generic context is a template context only after replacing each reversed collar by its inverse. Inverses of invertible cells are available (chapter 3's `inv` mark), so admissibility is preserved, but not literally on the nose. The Agda therefore stops at the rows.
3. **Probe restrictions.** A restriction along ⟦σ⟧ for an L-substitution σ : Θ′ → Θ mirrors to the restriction along ⟦σ⟧^K = ⟦D_K σ⟧. That is a kernel restriction iff D_K σ is admissible in the core, which holds for all σ iff D_K is a symmetry of the core.

**Consequence.**

| Core | Internal dualities that are symmetries of L + biclosed rules |
|---|---|
| two-tier L | ∅ and the mirror for K = odd (op is a two-tier symmetry, D2). K = even maps to the oplax two-tier core. K = all keeps ⊗'s order but is lax ↦ oplax on the probes. Every other K twists ⊗ (D1) and has no action. |
| uniform L, any setting | **∅ only.** The mirror for K = odd lands in the biclosed system over D_odd(V + S), and for K = even over D_even(V + S), which are mixed cores (§D.4.2). K = all (order-preserving, all slots reversed) lands over the oplax core with mirror(S). |

So in the uniform core the biclosed layer is mirror-symmetric on its own (Proposition D6), but the coupling through the probe restrictions breaks the symmetry. The symmetry-breaking comes entirely from L's side condition, not from ⊗ or the residuals.

**Worked example.** Over two-tier L, the right curry of a lax transformation α : (B, ⟦D¹⟧ ▸ C) is a map B → C/⟦D¹⟧. Its op-mirror is the left curry ⟦D¹⟧^op ⊗ B^op → C^op, an oplax transformation of opposites with the same derivation. Over uniform L the same mirror is still valid on the rows. But if B's diagram involves an interchanger along a 1-cell inside a probe, for example a restriction along the χ₁ of §D.4.2 inside ⟦Θ⟧, then the mirrored restriction is along the reversed interchanger, which uniform L rejects.

---

# Part E. Gray tensor of arbitrary objects (D7)

## E.1 Target universal property, including higher cells

Campion: (Cat_ω, ⊗) is biclosed, Map(B ⊗ C, D) ≃ Map(B, Fun^lax(C, D)) as **mapping spaces**. On mapping ω-categories it fails (GHL Rem. 2.20; `archive/conjectures/planar-pasting-types.md` §4).

The correct all-levels statement routes higher cells through the **pseudo cotensor** [⟦Dᵏ⟧, D] of `internal-hom.md` §5.4:

```
k-cells of Fun(B ⊗ C, D)  =  maps B ⊗ C → [⟦Dᵏ⟧, D]  ≃  maps B → [C, [⟦Dᵏ⟧, D]]_lax .
```

Only the space-level bijection is asserted. Higher cells come from instantiating D := [⟦Dᵏ⟧, D].

**The naive rule is unsound.** A rule asserting the bijection on cells of all dimensions would identify:
- 2-cells of Fun(B, [C, D]_lax): maps (B × D¹) ⊗ C → D, whose C–time mixed cells may be non-invertible;
- 2-cells of Fun(B ⊗ C, D): maps (B ⊗ C) × D¹ → D, whose C–time mixed cells are inverted. By Theorem (P), X × D¹ is X ⊗ D¹ with the mixed cells inverted.

At B = C = D¹ these are two different localizations of the cube D¹⊗D¹⊗D¹. The first inverts only the B–time faces; the second also the C–time faces. Asserting the bijection forces the lax C–time naturality cells to be invertible.

## E.2 Colimit-free rule for one representable factor

For arbitrary B and representable Θ, [⟦Θ⟧, D]_lax exists for every D, by rule (lhom) of `internal-hom.md` §5.1. So B ⊗ ⟦Θ⟧ can be given as a **representing object**:

```
(⊗Θ-form)  Γ ⊢ B : ⋆  ⟹  Γ ⊢ B ⊗ Θ : ⋆
(⊗Θ-unit)  Γ ⊢ u_B : B → [Θ, B ⊗ Θ]
(⊗Θ-fill)  Γ ⊢ h : B → [Θ, D]  ⟹  Γ ⊢ h♯ : B ⊗ Θ → D,   Γ ⊨ ε_h : [Θ, h♯] ∘ u_B ≅ h
(⊗Θ-uni)   Γ ⊢ g : B ⊗ Θ → D,  Γ ⊨ θ : [Θ, g] ∘ u_B ≅ h  ⟹  Γ ⊨ g ≅ h♯  (with the coherence cell over ε_h, θ)
```

All cells are invertible (written with ⊨). There are no definitional equations, and fillers are unique up to a contractible space. This is CaTT_lim's `uni` pattern, but only at the level of maps into an arbitrary D, per E.1. The higher-cell universal property is the instance D := [⟦Dᵏ⟧, D].

- **Soundness:** Campion's biclosedness, applied with the representable factor.
- **Consistency:** for B = ⟦Δ⟧, B ⊗ Θ and the Gray context ⟦Δ ⊗ Θ⟧ represent the same functor, so they are equivalent. The comparison is *derivable* (E.4, Prop. E2); no extra rule is needed.
- **Mirror:** ⟦Θ⟧ ⊗ C via the oplax hom, which is derivable by `internal-hom.md` §5.6.

**Status 2026-11-20.** This rule is now derived from the biclosed rules of F.7.4, with B ⊗ Θ the formula B ⊗ ⟦Θ⟧ (F.7.4 item 5). It is kept here as the representable case and as the source of E.4.

*Correction 2026-11-21 (ledger S13, `design-decisions.md` §4).* F.7.4 derives this rule with Θ a probe ⟦Θ⟧. Read with Θ a free object (as written above, through (lhom) of `internal-hom.md` §5.1), it is derived only under the proposed rule GB-shape. The consistency clause (B = ⟦Δ⟧) likewise holds within the probe sort.

**Payoff.** Lax transformations between arbitrary functors are maps B ⊗ D¹ → C. That is a cleaner presentation than the fibre definition LaxTr(F, G) of §5.2, and it composes by (⊗Θ-fill).

## E.4 Derived structure of the B ⊗ Θ rule (D7, adjacent)

*Added 2026-11-18.* Everything below is derived from (⊗Θ-form, unit, fill, uni) and the lhom rules of `internal-hom.md` §5.1. All cells are invertible and no definitional equation is added.

**Auxiliary maps.**
- [Θ, F] := Λ(F ∘ id♭) : [Θ, C] → [Θ, D], for F : C → D.
- [τ, C] := Λ(id♭ ∘ (Δ ⊗ τ)) : [Θ, C] → [Θ′, C], for τ : Θ′ → Θ (§5.1).
- From nat-C, β and η: [Θ, G ∘ F] ≅ [Θ, G] ∘ [Θ, F], [Θ, id] ≅ id, and [Θ, F] ∘ Λφ ≅ Λ(F ∘ φ).

**Prop. E1 (functoriality).**
- For F : B → B′, put F ⊗ Θ := (u_{B′} ∘ F)♯ : B ⊗ Θ → B′ ⊗ Θ.
- For τ : Θ′ → Θ, put B ⊗ τ := ([τ, B ⊗ Θ] ∘ u_B)♯ : B ⊗ Θ′ → B ⊗ Θ.
- These preserve composites and identities up to invertible cells, and the two variables interchange: (F ⊗ Θ) ∘ (B ⊗ τ) ≅ (B′ ⊗ τ) ∘ (F ⊗ Θ′).

*Proof.* Each pair of sides g, g′ has [Θ, g] ∘ u ≅ [Θ, g′] ∘ u, by ε, the auxiliary isomorphisms and naturality of u. Then (⊗Θ-uni), applied twice, gives g ≅ (…)♯ ≅ g′. ∎

**Prop. E2 (comparison with Gray contexts).** For B = ⟦Δ⟧, the maps

```
c := (u_B)♭ : ⟦Δ ⊗ Θ⟧ → ⟦Δ⟧ ⊗ Θ      (u_B read as a substitution Δ ⊳ [Θ, ⟦Δ⟧ ⊗ Θ])
d := (Λ id_{Δ⊗Θ})♯ : ⟦Δ⟧ ⊗ Θ → ⟦Δ ⊗ Θ⟧
```

are inverse equivalences.

*Proof.*
- **d ∘ c ≅ id.** We have Λ(d ∘ c) ≅ [Θ, d] ∘ Λ(c) by nat-C. Then [Θ, d] ∘ Λ(c) ≅ [Θ, d] ∘ u_B by η, and [Θ, d] ∘ u_B ≅ Λ id by ε. Applying ♭ and β gives d ∘ c ≅ id.
- **c ∘ d ≅ id.** We have [Θ, c ∘ d] ∘ u_B ≅ [Θ, c] ∘ Λ id. Then [Θ, c] ∘ Λ id ≅ Λ(c) by nat-C, and Λ(c) ≅ u_B by η. Also [Θ, id] ∘ u_B ≅ u_B. So (⊗Θ-uni) identifies both c ∘ d and id with (u_B)♯. ∎

**Prop. E3 (unit).** B ⊗ D⁰ ≃ B, because [D⁰, D] ≃ D by the D⁰ check of §5.1, and representing objects are unique up to equivalence.

**Lax transformations and their algebra.** Let a lax transformation from F to G : B → C be a map α : B ⊗ D¹ → C with cells α ∘ (B ⊗ 0) ≅ F and α ∘ (B ⊗ 1) ≅ G (via E3).
- *Agreement with §5.2.* By (fill) and (uni), these are equivalent, as a space, to maps B → [D¹, C] over (F, G), i.e. to points of LaxTr(F, G).
- *Whiskering.* Postwhiskering by H : C → C′ is H ∘ α. Prewhiskering by K : B′ → B is α ∘ (K ⊗ D¹).
- *Vertical composition.*
  1. [D¹ ∨ D¹, C] ≃ [D¹, C] ×_C [D¹, C], because cotensors turn the wedge (G3) into a pullback (§5.1). So a composable pair (α, β), together with its matching cell, is a map B → [D¹ ∨ D¹, C].
  2. Fill it to B ⊗ (D¹ ∨ D¹) → C.
  3. Precompose with B ⊗ κ, where κ : D¹ → D¹ ∨ D¹ is the composition coherence.

  Unit and associativity hold up to invertible cells, by E1 and the corresponding coherences in Θ.
- *Modifications.* These are maps B ⊗ D² → C. The same construction gives their vertical and horizontal composites through B ⊗ Θ for the relevant pasting shapes Θ.
- *This is the "Payoff" of E.2, made explicit.* The bicategory-level algebra of lax transformations between arbitrary functors comes from substitutions of representables, transported along B ⊗ –.

**What remains of the adjacent item.**
- Implementing (⊗Θ) in the type-checker belongs to whichever thread implements lhom (§5.1).
- On paper, the remaining question is the higher-cell version of E1–E3 at D := [⟦Dᵏ⟧, D]. It is formal once the pseudo cotensor of §5.4 is available, and that is the E.1 reading.

## E.3 What still blocks both factors arbitrary

B ⊗ C with C arbitrary needs [C, –]_lax for arbitrary C as an object. Two routes:
- an end over C's cells, [C, D]_lax ≃ lim_{⟦Θ⟧→C} [Θ, D], which is an object-indexed limit (F5) and connects to C9 (density);
- the PL-ω route (Part F): give ⊗ and [–, –]_lax together as type formers whose structure maps are coherences over Gray pasting types.

The colimit route of `internal-hom.md` §6 (B12) remains a third option. **Status:** partly done. The remainder is blocked on F5, or on D11's general criterion. The adjacent derived structure is done (E.4).

**Checked 2026-11-20.** Neither non-PL-ω route is proved for arbitrary objects. F5 supplies object-indexed colimits, not the limit the end formula needs, and the density step it would rest on (F5b) still lacks a realisation rule, with the universal shape family (F5c) only drafted. The colimit route has no proof that the colimit over cells of B and C has the Gray tensor's universal property. So the step that currently needs PL-ω is forming [C, –]_lax for arbitrary C as an object, with evaluation and currying as coherences; the researcher prompt `conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md` stays in the outbox for it.

**Update 2026-11-20 (later).** The prompt is answered (`conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md`, verified). Response 2 gives the PL-ω route in reading (II). The type formers are ⊗, \ and /. The distinguished coherences are pairing, the left and right evaluations, and, at decidable generic sequents, currying c with its comparison ε. The free data model is initial over the lax-grid model. So [C, –]_lax = C\– (and –/C for the oplax side) exists for arbitrary C, and B ⊗ C for two arbitrary factors follows. **Status: done (2026-11-20).** The templates are written into the kernel in **F.7.4**, and E.2/E.4 and (lhom) are derived from them (F.7.4 item 5). What remains is the in-house Lemma GB-ext (D7c, independent check requested) and the Agda module (D7d).

---

# Part F. PL-ω: a candidate criterion that passes the first test (D11)

## F.1 The test, made precise

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): these are the steps towards the pasting-type criterion; the rules in use are those of F.7.4.*

## F.2 Mimram's Dir fails it

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): these are the steps towards the pasting-type criterion; the rules in use are those of F.7.4.*

## F.3 Candidate: the Gray criterion

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): these are the steps towards the pasting-type criterion; the rules in use are those of F.7.4.*

## F.4 What is open

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): these are the steps towards the pasting-type criterion; the rules in use are those of F.7.4.*

## F.5 Internal progress on D11 (outbox Question 1, monoidal fragment)

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): these are the steps towards the pasting-type criterion; the rules in use are those of F.7.4.*

## F.6 Internal notes toward round 3 (D11, closed part)

*Archived 2026-12-22 in [archive/closed-structure.md](archive/closed-structure.md): these are the steps towards the pasting-type criterion; the rules in use are those of F.7.4.*

## F.7 Orientation of the closed structure: audit and corrected rules (D17)

*Added 2026-11-18.* This section is prompted by r4 §5 (F.6 item 5).

### F.7.1 Two readings of "monoidal biclosed with the Gray tensor"

**(I) Internal.** M is a monoid in (Cat_ω, ⊗_Gray), i.e. a Gray monoid, and its objects are formulas.
- M ⊗ M → M is a functor, so both A ⊗ – and – ⊗ A are ω-functors M → M.
- Biclosed means both have right adjoints as ω-functors. The adjunctions then give isomorphisms of hom ω-categories on *both* sides: M(A⊗B, C) ≅ M(B, A\C) and M(B⊗A, C) ≅ M(B, C/A).
- Interchangers χ_{f,g} of 1-cells are genuine non-identity 2-cells of M.
- This is the structure 𝒢 of F.5 and F.6 and of the r1–r4 prompts, and **its axioms are correct for this reading**.
- r4 §5 shows that ωCat itself, with lax 2-cells, is *not* an instance: there, – ⊗ A is not a 2-functor on lax cells, since it sends X ⊗ D¹ to X ⊗ D¹ ⊗ A.

**(II) Ambient.** This is the project's two-tier L ambient ∞Cat_lax (`conventions.md` §3–4). Objects are ω-categories, 1-cells are functors, and the hom-objects are Fun^lax. The ambient is Gray-gauche enriched.
- ⊗ of functors is strictly functorial in both variables, so 1-cell interchangers are identities (r4 Q5).
- Closure is one-sided at each orientation (`conventions.md` §4, AM):
  ```
  Hom(A⊗B, C) ≅ Hom(B, Hom_lax(A, C)) ≅ Hom(A, Hom_oplax(B, C)).
  ```
  Left currying is an isomorphism of *lax*-cell homs, and right currying of *oplax*-cell homs.
- The Gray content (schedules) lives inside the hom-objects, not in 1-cell interchange.

**The defect.** Several notes say "monoidal biclosed (∞,ω)-category with the Gray tensor" without choosing a reading. They then use (I)'s symmetric hom-isomorphisms while motivating the work by (II)'s type formers.

### F.7.2 Audit

| Item | Uses | Affected? |
|---|---|---|
| PL1 / D9 (Theorem A, A4, UL⊗) | 1-categorical biclosed monoidal category | **No.** Both readings have the same underlying biclosed 1-category; (II)'s hom-*sets* are isomorphic on both sides. |
| D10 (Theorems B, B6, B8, UL_I\*) | same, with unit | **No**, for the same reason. |
| D12 (cartesian closed, Rev/Dir) | symmetric cartesian product, pseudo cells | **No.** No Gray tensor is involved. |
| `conventions.md`, `internal-hom.md` §5, E.2/E.4 (B ⊗ Θ rule, mirror via the oplax hom) | reading (II), one orientation per side | **No.** Already one-sided and correct; these are the reference for the fix. |
| `archive/conjectures/planar-pasting-types.md` §4 obstruction | mapping spaces | **No**, at mapping-space level. |
| `archive/conjectures/planar-pasting-types.md` §4 Question PL-ω, §4.1, F.1–F.4 (Gray criterion, first test) | "free monoidal biclosed (∞,ω)-category"; t₁ ⇒ t₂ as a 1-cell interchanger | **Wording.** The test's cell is a 1-cell interchanger, so it is reading (I). In (II) the analogous t₁ and t₂ are equal functors, and the cell appears one level up, in Fun^lax. PL-ω must name its reading. |
| F.5–F.6, the r1–r4 prompts and answers (𝒢) | reading (I) | **No** for (I). These results are about (I). They do **not** transfer to (II) without the rules below. |
| E.3 (D7, both factors arbitrary via PL-ω) | wants (II)'s type formers | **Yes.** It needs the reading-(II) rule set below, not 𝒢. |

### F.7.3 Corrected rule set for reading (II): "Gray-gauche biclosed"

This is a draft. The data:
- **Underlying 1-category.** Objects and 1-cells, with ⊗ strictly associative and strictly functorial in both variables. There are no 1-cell interchangers.
- **Two families of 2-cells on the same 1-cells:**
  - lax cells 𝒢^λ(X, Y), the transformations X ⊗ D¹ → Y;
  - oplax cells 𝒢^ο(X, Y), the transformations D¹ ⊗ X → Y.

  Each family forms a 2-category with these 1-cells. Pseudo cells, those invertible in both, embed in both families.
- **Whiskering by tensoring:**
  - A ⊗ – : 𝒢^λ → 𝒢^λ is a 2-functor, but not on 𝒢^ο;
  - – ⊗ B : 𝒢^ο → 𝒢^ο is a 2-functor, but not on 𝒢^λ;
  - tensoring a lax cell on the right, or an oplax cell on the left, gives a *mixed-shape* cell, which is not a cell of either family. Its type is the Gray cylinder of `archive/gray-cylinders.md`.
- **Left closure:** Φ_L : 𝒢^λ(A⊗B, C) ≅ 𝒢^λ(B, A\C), with A\C = Hom_lax(A, C) in AM's naming.
- **Right closure:** Φ_R : 𝒢^ο(B⊗A, C) ≅ 𝒢^ο(B, C/A), with C/A = Hom_oplax(A, C).
- **Naturality:** both are strictly natural in every variable at the level of 1-cells. There are no interchangers to be lax about.
- **Higher cells:** the lax and oplax cells at dimension k are maps X ⊗ Dᵏ → Y and Dᵏ ⊗ X → Y. Higher cells of mixed shape are the hom-objects of `internal-hom.md` §5, with the lax/oplax duality §5.6 relating the two sides.

**Refinement from the verified round-5 answer** (`archive/conjectures/answered/gray-closed-scheduling-r5-2026-11-18.md`, 2026-11-18). That answer confirms reading (II) and states it more sharply.
- **The full structure is two-sided.** For each pair of objects there is the family ℍ(A, C)(P, Q) = Hom(P ⊗ A ⊗ Q, C), with probes P and Q. This is Gepner–Heine's bienrichment (§1.5, Ex. 3.2.6).
- **The two cell families are its one-sided restrictions.**
  - ℍ_r(A, C) has Q = Dᵏ and P = I, i.e. cells A ⊗ Dᵏ → C. These are the "lax cells" 𝒢^λ above.
  - ℍ_ℓ(A, C) has P = Dᵏ and Q = I, i.e. cells Dᵏ ⊗ A → C. These are the "oplax cells" 𝒢^ο.
  - The answer names them by parameter position to avoid the lax/oplax naming conventions; this note follows it.
  - Cells with both probes non-trivial form the **double hom**: lax and oplax arrows meeting in squares. These are the mixed-shape cells listed above.
- **Currying laws** (r5 eqs. (3), (4)). These agree with Φ_L and Φ_R above:

  ```
  ℍ_r(A⊗B, C) ≅ ℍ_r(B, A\C),        ℍ_ℓ(A⊗B, C) ≅ ℍ_ℓ(A, C/B).
  ```

- **Probe absorption** (r5 eq. (5)). With both probes present, a probe next to a curried variable is absorbed into the residual:

  ```
  Hom(P⊗A⊗B⊗Q, C)  ≅  Hom(B⊗Q, (P⊗A)\C)  ≅  Hom(P⊗A, C/(B⊗Q)).
  ```

  So currying on the "wrong" side is still an isomorphism, but it moves the probe into the residual's argument and does not preserve the probe position. This is the rule for every mixed currying. The rule set includes it as a third clause next to Φ_L and Φ_R.
- **What survives of reading (I)'s phenomena.** In 𝒢′ the round-5 answer proves H = H_L = 1_T. Non-invertible Gray interchange survives, as a modification between schedules of transformations rather than of functors. See "Interchange moves into the homs" below, as corrected by round 6.

**Check of E.2 against these rules (D17 (b), done).**
- E.2 represents B ⊗ Θ by maps B → [Θ, D], with [Θ, D] = Hom_oplax(Θ, D) = D/Θ in AM's naming (`conventions.md` §4). That is right currying of Θ.
- Its higher-cell clause, "the instance D := [Dᵏ, D]", reads Hom(B⊗Θ⊗Dᵏ, D) ≅ Hom(B, D/(Θ⊗Dᵏ)). This is exactly probe absorption with P = I and Q = Dᵏ.
- It is **not** the false one-sided claim ℍ_r(B⊗Θ, D) ≅ ℍ_r(B, D/Θ), and E.2 never states that claim.
- Its "Payoff", lax transformations as B ⊗ D¹ → C, is ℍ_r(B, C) at k = 1.
- The mirror, ⟦Θ⟧ ⊗ C via the oplax hom, is the same check with the sides exchanged.

So E.2 and E.4 are instances of the corrected rule set with one representable factor, and no change is needed.

**Consequences.**
- **Pasting types for (II).** A pasting type for reading (II) must record, for each cell, which side its time direction sits on: X ⊗ Dᵏ versus Dᵏ ⊗ X. This is the "time as a tensor position" of PL-ω, now with a side.
- **Interchange moves into the homs, but not as schedule posets.** *(Corrected 2026-11-18 after the verified round-6 answer, `archive/conjectures/answered/gray-closed-scheduling-r6-2026-11-18.md`.)*
  - For fixed Gray contexts Δ, the cells of Fun^lax(Δ, –) between the extreme vertices of ν(I^⊗n) are still F.5's schedule categories. That part of F.5 transfers.
  - The claim that *transformation-level* homs of 𝒢′ are schedule categories S(P) is **refuted**. Round 6 gives two endo-transformations α and β of 1_A with forward crossings in both directions, and their composite q embeds (ℕ, +) into End(α·β). So these homs are not posets.
  - Round 6 also shows that a non-invertible crossing can be built from structural maps alone.
  - **Round 7** (verified, `archive/conjectures/answered/gray-closed-scheduling-r7-2026-11-18.md`) shows what replaces schedules: crossings of generating endo-transformations of 1_A satisfy exactly the **positive braid relations**.
    - A model with hom Br⁺_S retracts the map F : Br⁺_S → modifications. So End(τⁿ) contains the positive braid monoid B⁺ₙ.
    - No modification changes a word's multiset of letters.
    - Open (r8): whether F is full, i.e. whether End(α·β) ≅ ℕ, and how the choice of probe stock affects this.
  - **2026-11-19** (verified, `archive/conjectures/answered/gray-biclosed-coherence-2026-11-19.md`):
    - The positive-braid description is **not** complete. Generators of probe degree ≥ 2 in the data source (α : J ▷ (J ▷ X) → Y) act as state changes of one event, giving modifications with no braid counterpart. The replacement is a free strict monoidal category with non-invertible braiding, **coupons** (modifications between words of different lengths) and per-event **state categories** K = ⊔(τ₁P_i)^op: End₂(f) ≅ Mon(K), End₂(1_A) ≅ Br⁺(K). Equality is decidable for uniform families and for positive braids with proper coupons (length invariant L(D)). For the endotransformation signature without residuals, the hom is exactly B Br⁺_S (so F is full there).
    - **1-cells of 𝒢 (reading I) have a decidable normal form**: N (context naturality), β, η form a terminating, confluent rewriting system. π ∘ ι = 1 is an instance of the cancellation T_a κ_a(h) ; e_a = h; ι ∘ π and forward uniqueness (2-cells of 𝒢) stay open.
    - The position-rigidity test (distinct endpoints, no endo-transformation generators) does **not** give a product of schedule categories.
    - **Constraint on any PL-ω rule (Q4 no-go):** an endpoint-symmetric coherence rule produces a reverse of the Gray square, and a boundary-lifting rule cannot be exact on Gray cubes if its arities identify the two boundary pastings of some cube (e.g. braid-relation quotients). So the rule must be asymmetric and keep those pastings distinct, as L's two-case rule and the support-based `dcoh_S` rule do.
    - Open: 𝒢′ for arbitrary residual arities, 2-cells of 𝒢, the directed rule in every dimension (`archive/conjectures/answered/gray-biclosed-coherence-r2-2026-11-19.md`).
    - **Internal attempt on ι ∘ π = 1_H (2026-11-19, D11, r2 Q2).** No decision yet. Three facts about the question, all proved:
      1. *Reduction through left currying.* In item 11, u = A ⊗ η with η = Λ_A(1_{A⊗B}) : B → U, and e = ev ⊗ 1. The Gray axiom χ_{A⊗f,g} = A ⊗ χ_{f,g} gives ι = (ev ⊗ Y) ∗ (A ⊗ θ_ι) and π = (ev ⊗ Y) ∗ (A ⊗ θ_π). Here θ_ι = χ_{η,d} ∗ (B ⊗ v) and θ_π = (U ⊗ d) ∗ χ_{η,v} are 2-cells between K′ = (U ⊗ d)(η ⊗ Y′)(B ⊗ v) and η ⊗ Y. Φ_A is a bijection on 2-cells and strictly natural in the context variable. So **E = ι ∘ π is 1_H iff m ∗ (θ_ι ∘ θ_π) = 1, where m = Φ_A(ev ⊗ Y) : U ⊗ Y → A\(A ⊗ B ⊗ Y)**. The left retraction (e, u) disappears: what remains is one structural event η crossing the right retraction (v, d) twice, whiskered by the strength map m. The mirror reduction through right currying is blocked, because χ_{η, ev^R} is not of the form θ ⊗ D.
      2. *Eckmann–Hilton constraint.* In any model where H is sent to the identity 1-cell of T, ι and π become endo-2-cells of an identity 1-cell. Those commute, so E ↦ ι ∘ π = π ∘ ι = 1. Every existing model sends H to 1 or has thin or codiscrete homs: 𝓜, 𝓟, the free-group model, 𝒟, and every strict-monoidal model with identity interchangers. **So none of them can decide the question.** A countermodel needs three things together: H ≠ 1_T as a 1-cell (as in the free-group model), hom-categories with a proper split idempotent (π ∘ ι = 1 ≠ ι ∘ π), and non-invertible structural retractions (item 15).
      3. *Ruled-out families.* Twisted graded models fail. These are strict monoidal categories with objects ℤ and morphisms the elements of a ℤ-graded monoid, where x ⊗ y twists y by σ^{|x|}. So do endofunctor models [C, C] with c an autoequivalence. In both, the interchange law turns the right inverse of a retraction p : c → I into a left inverse as well, so ι ∘ π = 1. A countermodel's split idempotent must therefore sit on a non-invertible object of the hom-category, or use non-shift-invariant tensoring.
      The question stays in r2 Q2 (outbox) and under D11.
    - **Mechanical checks (2026-11-19, in-house, standard 9).**
      - `scripts/d11/nbe_rewrite.py` implements the N/β/η system on typed context-decorated words, with left and right tags and curry bodies. It builds 3,000 random terms from generator seeds by random N-, β- and η-expansions, including inside curry bodies; terms have up to 27 nodes, and 1,326 of them contain at least two redexes.
      - Every expansion and every reduction step type-checks. Every step preserves the weight in the polarized model 𝓟 of F.6 item 4, so the rules are sound in a non-trivial model.
      - Every term has a single normal form: 2,816 terms were checked exhaustively over all reduction orders, and the rest by 8 random strategies each. That normal form equals the seed's.
      - No reduction sequence exceeds C(n,2)+⌊n/2⌋ steps.
      - Control: with rule N disabled, the confluence check fails.
      - `scripts/d11/coupon_invariant.py` runs random walks with the defining equations of positive braids with proper coupons: disjoint interchange, Yang–Baxter, and both coupon naturalities in both directions. That is 2,000 diagrams × 200 steps, including 58,833 naturality steps that change length. L(D) and the labelled coupon data are invariant, the flow law (5) holds, and #crossings ≤ L(D) always. Controls: the plain crossing count changes, and weights r(e)+r(f) in place of r(e)r(f) are not invariant.
      - **Agda proof (D18).** `archive/agda/src/CaTTExp/Gray/NBE/` proves termination (`Termination.sn`) and confluence (`Confluence.confluence`, by local confluence and Newman's lemma) of the N/β/η system. The syntax is untyped and has no X annotation on curries, and it is parametric in formula factors and generator labels. The termination measure is (n, Σ_nodes (n − depth)), lexicographic. N pushes a subtree one level deeper, and β and η delete two nodes. Local confluence follows the seven-row table above, plus the variable cases (a step inside η's body is either a step inside g, or row 7) and the disjoint cases. It uses only list cancellation and associativity, so no typing is needed. `Decide` gives the decision procedure, given decidable equality of factors and labels: normal forms, Church–Rosser for the generated conversion, and `decide`. Its N carries no nonemptiness guard, matching the paper rule. The checker's `nonempty Xn` holds automatically on typed words, so typed steps are exactly the untyped steps between typed words. `Typing` gives a relational typing (generators with sources and targets, e_{a,Z} : T_a(H_a Z) → Z, κ_a(f) : X → H_a Z with X ≠ ∅) and proves subject reduction (`sr`). So every reduction from a typed word stays typed, and confluence and decidability restrict to typed words (`typed-confluence`). D18 is closed.
- **What to keep from F.5–F.6.** Those results are about (I) and keep their value there. The project's own type theory (two-tier L, D7/E.3) needs (II).

**Open (D17).**
- (a) ~~Fix PL-ω's reading in `archive/conjectures/planar-pasting-types.md` §4~~ done: §4 now names both readings. F.1–F.4 are reading (I). The project's use of PL-ω is the type formers of (II).
- (b) ~~Check E.2~~ done (above): E.2 is probe absorption with Q = Dᵏ.
- (c) Decided: the project's type theory needs only reading (II), and round 5 confirms this. D11's remaining reading-(I) questions (the original 𝒢, ι∘π, forward uniqueness) are research side questions. They stay under D11 and do not block D7 or E.3.

### F.7.4 The biclosed rules of the kernel (D7, from the r3 answer)

*Added 2026-11-20, thread "Add Gray biclosed rules to the core" (GBIC). Source: `conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md`, Response 2 (verified). This turns the F.7.3 draft into rules. F.7.3's structural statements become derived facts (item 5 below). Agda: `archive/agda/src/CaTTExp/Gray/Biclosed/` (item 7).*

**Reading and names.** Reading (II). Names follow `conventions.md` §3.2:
- A\C = Hom_lax(A, C). Its evaluation takes the argument first, (A, A\C) ▸ C, as in `conventions.md` §4.
- C/A = Hom_oplax(A, C).
- The lax hom [Θ, C] of `internal-hom.md` §5.1 is C/⟦Θ⟧. Maps Δ ⊳ [Θ, C] are maps out of Δ ⊗ Θ, the right residual.

#### 1. Judgements

- **Objects.** Γ ⊢ A : ⋆, as before. There are three new formers: ⊗, \ and /.
- **Multimaps.** The new judgement is Γ ⊢ t : (X₁, …, Xₙ ▸ Z), with n ≥ 0 and every Xᵢ and Z an object. Its meaning is a map X₁ ⊗ … ⊗ Xₙ → Z, and the list is never bracketed.
  - With n = 1 it is an ambient 1-cell.
  - With one representable input it is the diagram judgement: (⟦Δ⟧ ▸ C) is Δ ⊳ C of `internal-hom.md` §5.
- **Time slots.** A *time slot* is an input position holding a representable ⟦Θ⟧. The cells of homs are multimaps with ⟦Dᵏ⟧ in a slot:
  - (B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C, a cell of ℍ_r;
  - (⟦Dᵏ⟧, B ▸ C) is an oplax k-cell, a cell of ℍ_ℓ;
  - a slot between two data inputs gives the mixed cells of the double hom.

  Faces are restrictions along ⟦s⟧, ⟦t⟧ : ⟦Dᵏ⁻¹⟧ → ⟦Dᵏ⟧. With n = 0 and a time slot, Dᵏ ⊳ C is a k-cell of C.
- **Invertible cells.** These are the marked judgement ⊨ (`internal-hom.md` §5.1, `invertibility-markings.md`) at a time slot. Response 2 needs balls Dⁿ of invertible homotopies of operations. Its paragraph "Where to put an invertible parameter" realizes them as cells at an extra time slot all of whose cells are invertible, because by completeness diagrams in the core of a hom are balls. The kernel uses that realization. The slot for an invertible ball is the rightmost gap. For invertible cells the side does not matter, since pseudo cells embed in both families.
- **Substitution and the ambient calculus.** Multimaps substitute into slots planarly, as in a planar multicategory, which extends the pre- and postcomposition of `internal-hom.md` §5. A substitution σ : Θ′ → Θ produced by the L core restricts a time slot along ⟦σ⟧. Composition of cells inside a one-hole hom is therefore L's coh with its side condition in V + S (`archive/design-decisions.md` §1.7). This is the "ambient calculus" that Response 2 takes as its base: the lax-grid calculus, whose model is Keidar–Neuhauser's (arXiv 2606.27574, Thm 4.15 and Cor 4.16).

#### 2. The rules

Every rule has the shape of `coh`: a generic context, a goal, and an admissibility test. Each produces a term with no definitional equation. Universal properties are witnessed by cells (standard 5).

```
(GB-form)   Γ ⊢ A : ⋆    Γ ⊢ B : ⋆   ⟹   Γ ⊢ A ⊗ B : ⋆,   Γ ⊢ A\B : ⋆,   Γ ⊢ B/A : ⋆

(GB-pair)   (U V : ⋆)  ⊢  m_{U,V} : (U, V ▸ U ⊗ V)
(GB-evℓ)    (A C : ⋆)  ⊢  e^ℓ_{A,C} : (A, A\C ▸ C)
(GB-evr)    (A C : ⋆)  ⊢  e^r_{A,C} : (C/A, A ▸ C)
(GB-probe)  ⊢  p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧)      for pasting shapes Δ, Θ
(GB-pt)     ⊢  pt : ( ▸ ⟦D⁰⟧)
```

- Δ ⊗ Θ in (GB-probe) is the Gray tensor of contexts (`internal-hom.md` §4), and p is its pair of inclusions. In Response 2 this is "for pure U, V use the identity on their probe product as m_UV".
- (GB-pt) is Response 2's nullary pure operation m₀, with ⟦D⁰⟧ as the probe unit I.

**Rows.** Each row is a restriction r : H → B between multimap types. It sends x to the two-vertex composite of x with the row's distinguished vertex.

| Row | H, the missing vertex | B, the outer operation | r(x) |
|---|---|---|---|
| pair at slot i | (L, U⊗V, R ▸ Z) | (L, U, V, R ▸ Z) | x ∘ᵢ m_{U,V} |
| probe pair at slot i | (L, ⟦Δ⊗Θ⟧, R ▸ Z) | (L, ⟦Δ⟧, ⟦Θ⟧, R ▸ Z) | x ∘ᵢ p_{Δ,Θ} |
| unit at slot i | (L, ⟦D⁰⟧, R ▸ Z) | (L, R ▸ Z) | x ∘ᵢ pt |
| left evaluation | (Φ ▸ A\C) | (A, Φ ▸ C) | e^ℓ ∘ (1_A, x) |
| right evaluation | (Φ ▸ C/A) | (Φ, A ▸ C) | e^r ∘ (x, 1_A) |

- L, R and Φ are lists of objects, and any entry may be a time slot.
- **Sort discipline.** Representables play the probe sort. The output Z or C of a row, and every object variable in an output position, ranges over non-representable formulas (atoms, ⊗, \ and /). Representables may appear in inputs, as time slots, and as bound arguments of residuals (Lemma GB-ext (ii)). Pure profiles (⟦Δ⟧, … ▸ ⟦Θ⟧) are built from L's substitutions, p_{Δ,Θ} and pt. The discipline also covers context variables: a hypothesis whose base profile has a representable output must have only representable inputs. A hypothesis y : (A, … ▸ ⟦Θ⟧) with a data input A is not a well-formed context entry. Without this clause such a y would be a profile with a data input and a pure output, and step 4 below would fail. In Cat_ω a representable is just an object, so this restriction loses no soundness. It keeps the free model's sorts, which conservativity over L uses (§4 step 4). To use ⟦Θ⟧ as a data output, take a data atom interpreted as ⟦Θ⟧.
- A time slot in Φ stays in its gap: the left row's outer input is (A, Φ) and the right row's is (Φ, A). So a cut never moves a directed time past the bound object (Response 2, "Under a cut, use the image of the same gap").
- In the unit row, B is a sub-case of the pair row with nullary m₀.

**(GB-cut_{ρ,n}), for a row ρ and n ≥ 0.** The generic context Ctx(ρ, n) contains:
- a fresh object variable for each formula of the row (U, V, L, R; or A, C and the entries of Φ);
- b, an invertible n-ball of operations of type B;
- u, an (n−1)-sphere of operations of type H, empty when n = 0;
- a, the collar r(u) ⊨ b|_{∂}, empty when n = 0.

Two goals are admissible in Ctx(ρ, n):
- **c_{ρ,n}**: the n-ball of type H with boundary u;
- **ε_{ρ,n}**: the invertible (n+1)-cell of type B from r(c_{ρ,n}) to b with the collar a adjoined.

The source of ε contains c as a term, not as a variable. At n = 0, c is the curry or factorization of b and ε : r(c) ⊨ b. At n = 1 with b constant, the rule connects two lifts of the same b, which is uniqueness.

**(GB-dcut_{ρ,k}), for a row ρ, k ≥ 1, and a time slot ⟦Dᵏ⟧ at a fixed gap of the row's lists.** The generic context contains:
- the object variables of the row;
- u⁻ and u⁺, parallel operations of type H at ⟦Dᵏ⁻¹⟧ in that gap, with their common boundary;
- b, an operation of type B at ⟦Dᵏ⟧ in the same gap;
- a^±, comparisons r(u^±) ⊨ b|_{∂^±} that agree on the common boundary.

The goals are d, of type H at ⟦Dᵏ⟧ with source face u⁻ and target face u⁺, and an invertible comparison r(d) ⊨ b relative to a^±. This is Response 2's template (6). Its exactness is the pushout (6) there.

**Orientation.** The only directed goal is d, and its direction is inherited from the hypothesis b. No template has a directed goal whose orientation is not that of a hypothesis. So the rules admit no reverse cells. The response's specialization argument rules out the reverse of the walking square and both directions of the ν(I^⊗4) pair 212321 / 123212 (r3 item 41).

#### 3. Admissibility and its decidability

A goal is **admissible** iff, up to renaming of context variables, its context and type are one of the templates of §2. The row's formula constructor is read off the goal's type. Admissible goals are then closed under type and term substitution, as for `coh`.

**Lemma GB-dec.** Admissibility is decidable.

*Proof.*
- The templates form finitely many families, indexed by (row, slot, gap, n or k), and the indices are bounded by the size of the goal.
- For each candidate index, matching compares a finite incidence presentation up to a bijection of variables (finitely many) and compares formula expressions syntactically.
- The ε and comparison goals are tested by building the term r(c), which needs no search for an operation.
- Restrictions along ⟦σ⟧ call L's side condition, which is decidable in every switch setting (`archive/design-decisions.md` §1.7, Lemma V-dec and its extension). ∎

Deciding whether an arbitrary sequent has *some* derivation is a different question, and it is undecidable (r3 item 38). The kernel never asks it.

#### 4. Soundness and exactness

- **Soundness.** In Cat_ω, ⊗ is Campion's Gray tensor, \ and / are its two closures (Campion, arXiv 2311.00205), and the probe base is the Gray maps of pasting shapes. Every template is sound there by Response 2's extension lemma, which says that a row is an equivalence iff every relative disk lifts. The combined kernel is sound wherever the L core is sound in Cat_ω, an existing item that this section does not change.
- **Exactness.** Response 2's theorem (3) says that the free data model 𝓕_Σ, built by reflecting at the tree conditions, the grid conditions and the table rows, is initial among data models over the lax-grid model. The two-step attachment identifies naming c and ε with that reflection.

**Lemma GB-ext (in-house, argument level; independent check requested, D7c).** Theorem (3) of Response 2 still holds with three extensions that the kernel needs:
- (i) **element generators**: profiles whose inputs are all probes and whose output is data, including the nullary profile;
- (ii) probes as **bound arguments** of residuals, so that [Θ, C] = C/⟦Θ⟧ is an instance;
- (iii) ~~any probe base generated by the L core in a fixed switch setting V + S~~. *Restated 2026-11-20 after the independent check (D7c):* the probe base is Response 2's own, the Gray maps between grids and globes in Cat_ω, written P. The kernel's probe judgements, which are L in a switch setting V + S, enter only through their interpretation U → P: each L-core substitution σ names the Gray map ⟦σ⟧. The grid tests are the ones over P, which is the reviewer's option of pulling the tests back along U → P. Such an interpretation exists if L is sound in Cat_ω, which is item E11 and is not changed here. The other option, showing that V + S computes the Gray mapping spaces on grids and globes, is not needed and is not claimed.

*Proof sketch.* The argument re-runs Response 2's proof step by step.
1. **Localization.** Allowing more profiles, and the table maps for the new instances (the evaluation rows with Γ pure or empty, and residuals with a probe as the bound argument), still localizes a presentable category at a set of maps. The cellular description (5) is unchanged, because the test objects are still compact.
2. **Grid tests.** The one-hole homs with no data input, G ↦ O(W(G); Z) with W a word of probes, get the same grid Segal and completeness tests. In Cat_ω they hold because O(P, G, Q; Z) = Map(G, P\Z/Q) is represented by an object.
3. **Local objects.** The representability argument goes through unchanged. Its conclusion "unary mixed homs are empty" becomes: probe-to-data homs may be nonempty, and data-to-probe homs are empty. That is the intended Cat_ω picture.
4. **Pure-probe preservation.** The point-extension right adjoint still works: a tree with pure output still has only pure vertices, because no profile has data inputs and pure output. This step uses nothing about the probe base, so semantically the biclosed rules add **no new maps between pasting shapes** beyond those of P.
   - *Syntactic form (the kernel).* The sort discipline of §2 (the output of a data rule is never a representable) means that no derivation of a pure judgement (⟦Δ₁⟧, …, ⟦Δₖ⟧ ▸ ⟦Θ⟧) passes through a data rule. Substitution cannot place a data-output term in an input of a pure-output profile. So no data rule enters a derivation of a pure judgement. The pure fragment is the free planar multicategory on L's substitutions, p_{Δ,Θ} and pt, with no equations between them. It is not L itself: p ∘ (σ, τ) and (σ ⊗ τ) ∘ p are distinct terms, different bracketings of iterated p differ, and p_{Δ,D⁰} ∘ (x, pt) : (⟦Δ⟧ ▸ ⟦Δ ⊗ D⁰⟧) is a unary pure term that is not an L substitution. The conservativity claimed is therefore: the pure judgements of the kernel are those of L + p + pt, in every switch setting, and no biclosed rule adds to them. This needs no comparison between V + S and P. The stronger form, pure judgements exactly L's, would need pure multimaps (⟦Δ₁⟧, …, ⟦Δₖ⟧ ▸ ⟦Θ⟧) to be defined as L substitutions out of Δ₁ ⊗ … ⊗ Δₖ, with ⊗ on substitutions and its unit and associativity laws strict or derivable in L. That is not claimed.
5. **Initiality.** Formula (3) follows from the reflection and the free-corolla property, with Σ now allowed to contain element generators x : (⟦Θ⟧ ▸ T).

What this sketch does not settle: whether step 2's extra tests interact with the table rows when Γ is pure. They should not, since both are locality conditions for one reflection. That is the point the independent check should look at. ∎

#### 5. Reconciliation with E.1, E.2, E.4, F.7.3 and `internal-hom.md` §5.1

Everything in this list is now **derived**. None of it is a primitive any more.

- **(lhom), `internal-hom.md` §5.1.**
  - [Θ, C] := C/⟦Θ⟧.
  - (lhom-Λ) takes φ : (⟦Δ⊗Θ⟧ ▸ C), restricts it by the probe-pair row to (⟦Δ⟧, ⟦Θ⟧ ▸ C), and applies c of the right row at n = 0. (lhom-♭) is the inverse composite of the two r's.
  - β is ε at n = 0.
  - η is c at n = 1, comparing the lifts (ψ, identity) and (Λ(ψ♭), ε).
  - (nat-Δ) and (nat-C) are n = 1 instances: both sides are lifts of the same outer operation.
- **E.2, the B ⊗ Θ rule.** B ⊗ Θ is the formula B ⊗ ⟦Θ⟧.
  - u_B := c_{right,0}(m_{B,⟦Θ⟧}).
  - h♯ := c_{pair,0}(e^r ∘ (h, 1)), and ε_h is built from the two ε's.
  - (⊗Θ-uni) is the n = 1 instance of the pair row.
  - So E.2's four rules are derived, and E.4, which is derived from E.2, is unchanged.
  - E.4 Prop. E2 (⟦Δ⟧ ⊗ Θ ≃ ⟦Δ ⊗ Θ⟧) now also follows directly, because both objects represent the same operation space (pair row against probe-pair row).
- **E.1, the warning.** The rows are equivalences of operation spaces with each time slot fixed in its gap. They are never equivalences of hom (∞,ω)-categories with a time slot moved. So the unsound naive rule of E.1 is not an instance. For example:
  - (B⊗C, ⟦Dᵏ⟧ ▸ D) ≃ (B, C, ⟦Dᵏ⟧ ▸ D) by the pair row;
  - the right row then curries C and the time slot *together*, giving (B ▸ D/(C ⊗ ⟦Dᵏ⟧));
  - that is E.1's "higher cells through [Dᵏ, D]", and it is probe absorption.
- **F.7.3.** All of F.7.3's statements are instances of the rows:
  - Φ_L and Φ_R (pair row, then the left or right row, with Γ = (B, ⟦Dᵏ⟧) or (⟦Dᵏ⟧, A));
  - probe absorption;
  - 2-functoriality of A ⊗ – on lax cells and of – ⊗ B on oplax cells;
  - the canonical but non-literal equivalence (A\C)/B ≃ A\(C/B) (r3 item 17): both sides represent (A, Φ, B ▸ C).
- **Mixed-shape cells.** These are multimaps with an inner time slot, as F.7.3 and `archive/gray-cylinders.md` describe.

#### 6. What changes in the kernel, and what does not

- **New:** the multimap judgement, the formers, five corollas, and the cut and directed-cut templates.
- **Unchanged:**
  - L's coh rule and its side condition in V + S (no biclosed rule enters a pure derivation, by the sort discipline, so pure judgements are those of L + p + pt; §4 step 4);
  - markings, which ⊨ already provides;
  - the pseudo hom of `internal-hom.md` §5.4–§5.5, which is cartesian and independent of these rules.
- **Retired as primitives:** (lhom) and (⊗Θ), which are now derived (item 5). They can stay in the checker as derived rules.
- **No universes, and no definitional equations** beyond CaTT's syntactic substitution. Planar substitution of multimaps is the meta-operation, as substitution is in CaTT.

#### 7. Formalization (standard 9) and open items

- **Agda: `archive/agda/src/CaTTExp/Gray/Biclosed/`** (type-checked locally with Agda 2.6.3, `--safe`, no postulates).
  - `Syntax`: formulas, multimap types, globular cell types with a gap and a mode, and terms. Boolean equality on all of them is proved sound and reflexive.
  - `Typing`: a checker `infer`/`wf`/`wfCtx`. Planar substitution and whiskering move the gap by the number of inputs to its left. The collar term `glue` has a stated typing rule: it stands for an L-core composite, and that composite is not derived from L's coh in Agda. Since 2026-12-16 the rule requires the collars to sit at the gap of the level they are glued to (C5b).
  - `Templates`: the five rows with their r, the generic contexts of (GB-cut) and (GB-dcut) for every n, the relation `Admissible`, and the decision procedure `admit?`.
    - `admit?-sound` and `admit?-complete` give Lemma GB-dec for the template relation. Renaming is handled by canonical numbering of the generic formulas.
    - `no-reverse` proves that a directed goal and its reverse are never both admissible, so the template relation is not endpoint-symmetric (r3 item 29). This is proved for the template relation on generic contexts. It covers substitution instances only once closure under substitution is formalized.
    - `dir-needs-dir` proves that an admissible directed goal has a directed hypothesis. It too is a statement about the template relation.
  - `Examples` (by evaluation):
    - For nine rows, the derived (lhom) and E.2 unit rows among them, every generated context and both goals are well typed, and both goals are admitted. That covers (GB-cut) at n ≤ 2 (and n = 3 for one row) and (GB-dcut) at k ≤ 2 at every gap.
    - Reversed directed goals are rejected. So are directed goals once b is made invertible.
    - Negative controls: non-generic or misnumbered formulas, n = 0 directed, wrong endpoint types, a dropped collar, and a goal from another row's context.
  - `TemplatesTyped` (D7f, 2026-11-20): `templates-typed` proves for **every** row, gap, mode and n that the generic context is well formed entry by entry and that both goals are well-formed types in it. The proof follows the collar chains through a mixed tower type that moves the levels below j to the H side. The `glue` typing rule is still the stated one.
  - `Subst` and `Instances` (D7e, 2026-11-20). `Subst` defines substitution of formulas and terms, and the judgement Γ ⊢ σ ∶ Δ. Its main result, `sub-infer` / `sub-wf`, says the type checker is stable under well-typed substitution: if x has type A in Δ, then x[σ] has type A[σ] in Γ. This includes the `glue` rule, because a successful glue matches at the one level whose dimension is the collars'. `Instances` defines AdmI Γ A: A is σ applied to a template goal (c or ε) with Γ ⊢ σ ∶ ctx t. It proves four results. `adm→inst`: generic admissibility is the identity instance. `inst-subst`: instances are closed under well-typed substitution, via composition of substitutions. `inst-typed`: every instance is well formed, from D7f. `inst-dir`: for a directed instance, the goal's top cell goes from σ(u⁻) to σ(u⁺), σ(b) is a directed cell from σ(β⁻) to σ(β⁺), and σ(a⁻), σ(a⁺) are invertible collars from r(σ(u±)) to the collared σ(β±). So its direction comes from the instance of b. AdmI does not impose the sort discipline of §2, so it is a superset of the kernel's instances, and `inst-typed` and `inst-dir` hold on it. `SortDisc` (2026-11-20) formalizes the discipline. A context declares its data-sorted object variables S. A substitution is data-sorted from S to S′ (`DSub`) when it sends each variable of S to a non-representable formula whose head variable, if any, lies in S′. The kernel instances `KInst S Γ A` are the AdmI instances whose σ is data-sorted from the template's data variable (the head of its output Z or C) to S. `kinst-subst` proves they are closed under well-typed, data-sorted substitution, via `dsub-⨾`. `adm→kinst` and `kinst→inst` relate them to the generic judgement and to AdmI. `templates-sorted` proves that every entry of every template context satisfies the context-variable clause of §2 for the template's data variable. That clause reads: an entry with non-representable output has its head variable in S, and an entry with representable output has only representable inputs. `sorted-sub` and `sortedCtx-sub` prove that a data-sorted substitution preserves the clause, so the clause carries from template contexts to instances. `no-reverse` and `dir-needs-dir` stay generic-only. Sending b to an identity can make σ(u⁻) = σ(u⁺), so the absence of reverse cells for instances is the semantic r3 argument (the walking square). (Until 2026-11-20 the coherence term was `here A` and inhabited every well-formed type, D7h, witnessed in `HereAmbiguity`; it is now `here t e φs ts`, which records its template and instance and is typed by CaTT's rule for coh(Γ, A)[σ].)
  - Theorem S, generic part (C5b, 2026-11-21, thread "Formalize the strict Gray model in Agda"). `Model` states what a semantics of the kernel needs: a planar multicategory over the formulas up to ≈, with an extrinsic typing judgement, invertible precomposition with the corollas m, p and pt, invertible left and right evaluation rows, and globes with σδ = 1. `ModelFacts` and `RowSem` derive planar composition, whiskering, degeneracies, and r with its inverse and faces for all five rows. `Sem` interprets terms from the values of the context variables, and each cell type as a predicate `Mem`; `SemComp` and `SemHere` prove composition, `glue` and `here` sound. `Soundness.soundness`: in every model, if the values satisfy Γ and `infer Γ t ≡ just A`, then ⟦t⟧ ∈ Mem A. Mode inv is read as flat (source ≈ target): soundness covers only valuations whose inv hypotheses are flat (⟦glue a x b⟧ = ⟦x⟧ relies on it), not non-identity invertible ones. It covers the biclosed fragment only; the L-core coh terms and the marking rules ((MARK), (COH-inv), (OP-inv), (INV-fac), (INV-obj), (PS-fac), (OBJ-k), ps) are not in the Agda syntax and stay at paper level. `Poset` and `PosetModel` give a nontrivial model: finite posets and monotone maps, with ⟦Dᵏ⟧ the chain 0 < … < 2k. **Strictly-invertible reading (C5b, 2026-12-16, thread "Formalize strictly invertible inv in Theorem S").** `Inv/CellStr` states what a model must add: for each gap and multimap type, a strict ω-category of cells (compositions ∘ⱼ with typing, faces, unit, associativity, interchange and identity laws, a choice of inverse for invertible cells), and the operations preserve strict invertibility (whiskering, plugging into an operation, r and r⁻¹; the last two are Lemma S1). `Inv/Sem` reads an inv-cell as having a two-sided inverse for the top composition, `glue a⁻ x a⁺` as the composite a⁻ ∘ x ∘ (a⁺)⁻¹ (collars whiskered up to x's dimension), the coherence c as r⁻¹ of the ball with all collars glued on, and ε as the identity on that cell (§5.4). `Inv/Soundness.soundness`: in every model with a `CellStr`, if the values satisfy Γ and `infer Γ t ≡ just A`, then ⟦t⟧ ∈ Mem A. Inv hypotheses may now be non-identity invertible cells. `DiscModel` (finite sets, thin globes ⟦Dᵏ⟧ = {0, 1} for k ≥ 1) with `Inv/DiscCells` is an instance in which invertible 1-cells need not be identities; `Inv/Example` applies the theorem to a context whose inv hypothesis goes from 0 to 1, where the flat reading does not apply. That instance is degenerate above dimension 1 (every cell is invertible there), so it shows consistency, not the preservation fields; a `CellStr` for 𝔖̂ is open (ledger C5b′). It cannot exist for every valuation: `Inv/DayNoCells.no-cellstr` exhibits a presheaf valuation (two edges of a square, glued at a corner) in which two composable 1-cells have no composite, so the repaired target restricts object variables to nerves. The strict reading needed one repair of the checker: `glue` now also requires the collars' gap to be the gap of the glued level. Above dimension 1 the types already force this; for 1-dimensional collars (type op M) it is a side condition, without which a glue across two different gaps has no composite in 𝔖. Templates satisfy it, and `TemplatesTyped` and `Subst` are updated.
  - The instance 𝔖̂ (2026-11-22). `Steiner/DayModel.dayModel` is a `Model`: Day convolution of setoid presheaves on Steiner codes, with rep and shp representable, m the coend injection, p, ι and pt by Yoneda, and δ, σ from globe chain maps. Tensors match 𝔖 only as inputs (`archive/gray-model-formal-plan.md`, Status; literal 𝔖 was C5c, closed 2026-12-22). `Soundness.no-term` is the D7g instance criterion in every model.
  - D7g for the generic contexts (2026-11-21). `DirEnv` values the generic context of a directed template by a tower of cells, in any model; `D7g.d7g` proves, for every row, gap and k, that no term has the reversed goal type, by soundness in the poset model and monotonicity at the interior of the globe.
  - **Not formalized:** the ∞-categorical initiality of §4, which stays on paper (Response 2, verified; Lemma GB-ext, checked at argument level under D7c).
- **Open items:**
  - (D7c, closed 2026-11-20) Lemma GB-ext checked at argument level by an independent reviewer, with (iii) restated over P and conservativity stated as "no biclosed rule enters a pure derivation";
  - (D7e, closed 2026-11-20) closure of admissible goals under substitution, `Subst`, `Instances` and `SortDisc` above, independently reviewed (PR #329);
  - (D7g) no reverse cells for directed instances: proved for the generic contexts in the strict Gray model 𝔖, at argument level (`free-objects-proofs.md` §5.4–§5.5), and in Agda (`D7g`, above, with inv read as flat). The earlier wording "unless σ(b) is invertible" is false for instances; the corrected criterion is there. The instance criterion and the four-cube computation are not yet in Agda (thread "Formalize the strict Gray model in Agda");
  - implementing the new judgement in the type-checker, which belongs to the thread that implements lhom (E.4's note).

---

# Part G. Open items left by this note

| Item | Owner after this thread |
|---|---|
| D10 completeness of UL_I (B.3 generation statement) | CLOSED thread (D10a), in progress |
| ~~A4 generalization lemma written out in full~~ | done (Lemma A5, D9a closed) |
| ~~D7 remainder: both factors arbitrary~~ | done (F.7.4). D7c (independent check of Lemma GB-ext) and D7d (Agda, `archive/agda/src/CaTTExp/Gray/Biclosed/`): GBIC thread |
| D11: event order across residuals; ω-version; soundness/completeness | out to researcher (`archive/conjectures/answered/gray-pasting-types-2026-11-18.md`); internal attempt: CLOSED thread |
| D12: higher coherence for free cartesian closed (∞,1)/(∞,ω)-categories | `archive/conjectures/cartesian-closed-higher-coherence.md`, ready to send; internal attempt: CLOSED thread |
| ~~D8 for uniform L~~ | done (§D.4–D.5, `GrayDualityUniform.agda`, `Gray/Biclosed/Mirror.agda`) |
| Implement L_ε in the support checker | L-core thread (E1) |
