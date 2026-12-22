# Do descent and the comma criterion for fibrations force cores to be definable from limits, colimits, the Gray tensor and initial algebras?

## Background

**Ambient.** Coinductively complete (∞,ω)-categories (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504) with the lax Gray tensor ⊗.
- Dⁿ is the n-globe, σ_n : Dⁿ → Dⁿ⁻¹ the collapse of its top cell, I = D¹, and ⊤ the terminal object.
- An object X is *groupoidal* when the constant map X → [I, X] is an equivalence, where [I, –] is right adjoint to – ⊗ I.

**Cells of level k.** A *cell of W at level k* is a map X ⊗ Dᵏ → W with X groupoidal, so that X ⊗ Dᵏ ≃ X × Dᵏ. The cell is *invertible* when it factors through the localisation of X ⊗ Dᵏ at the top cells x ⊗ Dᵏ.

**Cores.** A *wide sub-object* of Y is a mono into Y through which every point of Y factors. For a set S of levels, the *S-core* Y_S → Y is the wide sub-object whose cells are those cells c of Y such that c and all its iterated faces are invertible at every level in S. It is characterised by the **lifting rule**: a map h : W → Y factors through Y_S, essentially uniquely, exactly when h sends every cell of W at a level in S to an invertible cell. The cores in question are:
- the *k-core* for k ≥ 2, S = {k, k+1, …}, the coreflection into (∞, k−1)-categories;
- the *p-low core* for p ≥ 2, S = {1, …, p−1}.

**The language.** Constructions are finite terms in object variables. Universal properties are witnessed by maps and invertible higher cells, never by strict equations, and every construction is stable under substitution. The formers are:
1. *Limits* of finite diagrams, with lax, pseudo or strict cone cells chosen per cell. These include:
   - lax cotensors [K, –], where maps X → [K, Z] are maps X ⊗ K → Z;
   - pseudo cotensors [K, –]^♮, where maps X → [K, Z]^♮ are maps X × K → Z;
   - the comparison j : [K, Z]^♮ → [K, Z].
2. *Colimits* of finite diagrams, lax, pseudo or strict per cell. Suspension ΣA collapses the two ends of A ⊗ I separately to poles s and t.
3. *Gray-closed and cartesian structure:* ⊗, both residuals, ×, and cartesian exponentials. The product is the localisation of ⊗ at the mixed cells.
4. *Full sub-objects on points:* for a cell or object c(x) depending on a generic point x of L, tested at groupoid-parametrised generic points X → L (X groupoidal), not only at global points ⊤ → L, the full sub-object of L on the points where c(x) is invertible, k-groupoidal or n-truncated, or a conjunction of these.
5. *Initial algebras* of finite strictly positive signatures. These may have several sorts, sorts over fixed bases, operations whose sources are finite limits of the sorts with fixed objects, and cell constructors. One example is the (−1)-truncation over B:
   Im_B(v) := μ(X over B, s : A → X over v, r : π₁ ≃ π₂ over X ×_B X).
6. *Localisation* at an object-indexed family of arrows, and in higher dimensions likewise. Localising X × I at the arrows indexed by X gives X × I^inv, and tests each of those arrows. *Collapse* is part of this item: the localisation of X ⊗ Dᵐ at its top cells is X ⊗ σ_m, so a cell is invertible exactly when it factors through the collapse of its top cell.
7. *Descent* for cocartesian fibrations, in Gepner–Heine's sense. **Fibrations are defined by the bare recursive comma criterion and nothing else.** A map p : E → B is a cocartesian fibration when
   - (CF-1) the comparison r : [I, E]^♮ → p ↓ B, from the pseudo cotensor to the pseudo comma, has a left adjoint with invertible unit, whose counit has invertible components that are pseudo squares;
   - (CF-hom) for every pair of generalised elements x, y : T → E, with T arbitrary (not only groupoidal), the map of fibred homs T ×_{E×E} [I, E] → T ×_{B×B} [I, B] over T is a cartesian fibration by the dual of (CF-1), with (CF-hom) again for its own fibred homs;
   - (CF-wh) whiskering by cells of E preserves the universal cells of (CF-hom).

   No further condition is imposed, in particular none on decorations or classes of cells of the total space (such as a requirement that a distinguished cell be one whose base part and fibre part are distinguished). Descent applies to **every** map satisfying this criterion:
   - a compatible family of cocartesian fibrations over the pieces of a finite (partially lax) colimit S glues to one over S, and maps glue likewise;
   - at pseudo colimits, base change along a cocartesian fibration preserves the colimit;
   - families with n-truncated fibres over a groupoid Y descend along Y → ‖Y‖_{n+1}.

"Provable" means valid in every structure that interprets items 1–7 with their universal properties, not only in the ambient.

**Known.**
- *The groupoid core* (all levels ≥ 1) is definable with a provable lifting rule: Y ×_{[I, Y⊗I]} [I, Y⊗I]^♮, the pullback of j along the unit ι : Y → [I, Y ⊗ I].
- *Image terms.* Let N be the initial algebra of zero and successor, and U → N the globe family, with fibre Dⁿ over n. For a profile S let e^S_Y evaluate the internal family of globes of Y that pass the S-test, faces included, and put P_S(Y) := Im_Y(e^S_Y). In the ambient P_S(Y) is the S-core, and every globe of P_S(Y) passes the S-test in every structure. Its lifting rule follows from *density* (Im_W(ev_W) → W is an equivalence, where ev_W evaluates all globes of W).
- *Density is not provable, even with item 7 as stated.* In the structure M_{≥1} (below), which interprets items 1–7 with the bare comma criterion (sketch), density fails at (BʳN)^♯: BʳN has one cell in each degree below r and the monoid N in degree r, ♯ distinguishes every cell of degree r, and the wide sub-object with only the invertible cells distinguished receives every globe. So any derivation must use test shapes that are not globes.
- *Decorated structures.* A *decorated structure* equips each object with replete classes of distinguished cells, containing the invertible ones, closed under compositions and whiskerings, and preserved by maps; a cell is *invertible* in the sense of the language when it is distinguished. In *M_{≥1}* there are classes Pₙ for every n ≥ 1; the Gray tensor carries the class generated by x ⊗ y with x or y distinguished (Verity's stratified rule); the lax cotensor [K, Z] keeps the cells D^m ⊗ K → Z that send x ⊗ k to a distinguished cell for distinguished k, and distinguishes those whose top evaluations on all cells of K are distinguished.
- *Candidate terms.* Write H(A) := {(s, t)} ×_{ΣA×ΣA} [I, ΣA], the fixed-endpoint lax hom of the suspension.
  - *Low cores.* With d = p − 1, put A_d(Y) := [D^d, Y] ×_{[∂D^d, Y]} Core([∂D^d, Y]), let L be its full sub-object on the points whose principal d-cell and positive faces are invertible, and T_p(Y) := Im_Y(L ⊗ D^d → Y).
  - *High cores.* For an arrow f : x → y of A, let J_f be the full sub-object of {f} ×_{A^I} A^{[2]} (cartesian exponentials, factorisations of f) on the two factorisations (1, f) and (f, 1). In the ambient J_f is I when f is not invertible, and a point when it is. Applied to the universal n-globe over G = Core(Y^{Dⁿ}), with d = n − 1, this gives an evaluation J_n ⊗ D^{n−1} → Y. Then B_k(Y) := Im_Y(Core(Y) ⊔ ∐_{1≤n<k} J_n ⊗ D^{n−1} → Y).
  - T_p and B_k have their lifting rules throughout M_{≥1}.
- *A sufficient detection rule.* Fix a cut d ≥ 1. Write E_j(W) for the domain J_j ⊗ D^{j−1} above, and Q_*(W) := W ×_{H(W)} Im_{H(W)}(G_all(W) ×_N H_N(U) → H(W)), with G_all(W) the groupoidal index of all globes, for the suspended image over all globes.

  **(DET_d)** A mono into W through which the four maps dom(ev_W) → W, Q_*(W) → W, ∐_{j≤d} E_j(W) → W and A_d(W) ⊗ D^d → W factor is an equivalence.

  (DET_d) gives the k-core (k = d + 1) and the p-low core (p = d + 1) as images of finite coproducts of the summands above, with provable lifting rules, using two auxiliary facts that are provable from items 1–6:
  - (A1) for a family f : G → A^I of invertible arrows over a groupoidal G, the family J → G of the objects J_{f(g)} is an equivalence (for invertible f, J_f is the full sub-object on the factorisations whose first edge is invertible, so no disjunction is needed in item 4);
  - (A2) an m-cell (m > 0) of A_d(Y) whose top mixed (m + d)-cell is invertible is itself invertible.

  Both use items 1–6 only, with collapse and the reading of item 4 above. (A2) follows from the pushout identity (M ⊗ D^d) ⊔_{M⊗∂D^d} ∂D^d ≃ Σ^d M under the boundary and absolute collapse; (A1) from (A2) in dimension one and the groupoid core.
- *Gluing lemma (from item 7).* If p : M → W is monic and a cocartesian fibration, and the internal globe evaluation of W factors through p, then p is an equivalence. (It uses item 4 for (−2)-truncation at a groupoid-parametrised generic point. Proof: glue p and the identity over the pseudo pushout W ⊔_V K of the evaluation domain V along its groupoidal index K; the pushout is groupoidal; a monic fibration over a groupoid with inhabited fibres at the images of both legs is an equivalence.)
- *Reduction for low cuts.* Let i : C → Y be a mono receiving the evaluation of the globes passing the low test of cut d, and suppose the tautological map B⁰_i → B_i := [∂D^d, C] ×_{[∂D^d, Y]} [D^d, Y] lifts through [D^d, C] → B_i, where B⁰_i is the full sub-object on the points whose principal d-cell and positive faces are invertible. Then every passing map W → Y factors through i, provided item 6 localises X × I at the arrows indexed by X and tests those arrows (the pullback of i along a passing map satisfies the comma criterion at hom levels below d by localising pointwise invertible pseudo families, and at level d by the lift; then the gluing lemma applies). The initial model C of a finite strictly positive signature over Y (low-admissible evaluation, contraction of the kernel pair, and a d-cell constructor over each diagram of B⁰_C) satisfies these hypotheses. Whether C, or any such mono, contains only cells whose low cells are invertible in Y is not known; this is what is missing for the low-core lifting rule.
- *A class where item 7 forces detection.* Suppose a positive n-cell has a weight in a complete lattice L_n (one mark: the two-element lattice; independent marks: powersets), maps weakly increase weights, products and pullbacks use meets, colimits use generated weights, and tensoring with a least-marked globe propagates weights by join-preserving maps a_n : L_n → L_{n+1}, with residuals tested by the right adjoints, over an ordinary ambient with globe detection. If base change holds for every map satisfying the bare comma criterion, then every a_n is surjective, (DET_d) holds for every d, and B_k, T_p have their lifting rules. The proof builds, when a_n is not onto, an identity-underneath map E → B over the pseudo pushout B = BʳN ⊔_* BʳN that satisfies the bare criterion but violates base change. If instead fibrations were required to satisfy a fibre-part condition on decorations, (DET_d) would fail for every d (one-sided tensor structures), while terms for both families would still exist; that variant is excluded by item 7 as stated here.
- *Necessity in a relative form.* For a sound functorial pair of candidate monos D^±(Y) → Y and simultaneous localisations ℓ^± : W → L^± W, put M(W) := (W ×_{L⁺W} D⁺(L⁺W)) ×_W (W ×_{L⁻W} D⁻(L⁻W)). Both candidates have their lifting rules iff M(W) → W is an equivalence for every W, iff some finite list of compatible test maps detects monos.
- *Limit-type terms cannot give the 2-core, even in the ambient.* The walking adjunction R with invertible unit has a 2-core C → R that is an epimorphism. C → R lifts against [I, Z]^♮ → [I, Z] and against full sub-objects on points. So every sub-object of R built from these inclusions by pullback, intersection and composition, and containing C, is all of R.

## Question

**(Main.)** In every structure interpreting items 1–7, with fibrations defined by the bare comma criterion of item 7, do the k-cores (all k ≥ 2) and the p-low cores (all p ≥ 2) have terms with provable lifting rules? Give a derivation, or a structure interpreting items 1–7 in which some specified core has no term with the rule. The two families may have different answers.

- One route is to derive (DET_d) for every d from items 1–7; (A1) and (A2) are already provable. Another is the low-cut reduction above, which needs only soundness of a single finite term.
- A structure refuting definability must satisfy base change for every map passing the bare comma criterion, so it must lie outside the weight class above; for instance, it might carry classes on non-globular shapes (composable pairs, pasting diagrams) that no finite term detects. It must also defeat every term, including those listed.

If the main question resists, the following would still settle the low cores: prove or refute that the initial model C of the low-cut signature above sends every cell at levels 1, …, d to an invertible cell of Y.

## What would count as a solution

A derivation valid in every interpretation of items 1–7 (with the bare comma criterion), or a structure interpreting items 1–7, with proofs of each item, in which a specified core has no term with the lifting rule. A reference also counts.

## Literature

- Suspension and its homs: Loubaton, *Theory and models of (∞,ω)-categories*, arXiv:2406.05425, Proposition 2.3.3.6; Gepner–Heine, arXiv:2607.18418, Proposition 2.2.13.
- Fibrations and comma criteria: Gepner–Heine, arXiv:2607.18418, Corollary 3.2.11, Proposition 3.2.12, §4.3; colimits and descent, arXiv:2608.02592, Theorems 1.8.1–1.8.2, Corollary 1.8.4.
- Stratified and marked models: Verity, *Complicial sets* (Mem. AMS 2008), *Weak complicial sets I* (Adv. Math. 2008); Loubaton's marked (∞,ω)-categories.
- Θ-density: Berger, *A cellular nerve for higher categories*, Adv. Math. 2002; Ara, *Higher quasi-categories vs higher Rezk spaces*, J. K-Theory 2014.
