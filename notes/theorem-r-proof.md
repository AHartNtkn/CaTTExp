# Theorem R for BREP with an open body: the full proof, and (Core_J)

*2026-12-22, thread "Review the conservativity reduction proof", ledger E11. The split was agreed with "Prove the whole kernel sound": this file proves the theorem, and that thread updates `kernel-soundness.md` §§14–21, §46.4 and the E11 row.*

*This replaces the sketches of `kernel-soundness.md` §14, §18 and §§20–21, which were checked by `reviews/theorem-r-2026-12-22.md` and `archive/reviews/theorem-r-second-reading-2026-12-22.md`. All their corrections are included: 𝒥 is the cube category □; FULL tests marks on j/J; Lemma P goes along the telescope; DESC is used at every level; (F) is dropped.*

*Status: argued in full, by hand. Nothing is machine-checked. Every step is written out relative to the hypotheses H1–H7 of §0. The EZ property is pinned (Campion). The lifting of equivalences is proved here (Lemma 2.3). Where a step needs more than the existing sketches assumed, §8 says so.*

## 0. Statement, scope, hypotheses

**What is proved.**
- Theorem R (§5) in every cube dimension m, for BREP with any finite cone diagram Φ and an open body c over Γ, Δ, and at every cell dimension k of the body (Λ on cells).
- (BREP-β), (BREP-cone) at Φ = X_i, the cells u and w at general Φ, η, (C2), and (C1), (C3), (C4) as derived.
- (Core_J) for BREP (§7), in the form of `kernel-soundness.md` §46.3: for every cube J, the interpretation is natural on the core of its parameters, evidence and binder bodies included, compatibly with end faces and projections.

**Conventions.**
- 𝒱 is the model in which the kernel is interpreted (C, the coinductively complete model, or Gl^J as in §46). Its objects are those of an (∞,ω)-category.
- *Space* means Kan complex, or ∞-groupoid when the presentation does not matter.
- A *contractible space of solutions* always means this: a homotopy-invariant predicate "is a solution" on tuples of cells with fixed data, and an ∞-groupoid of such tuples (relative to the data) that is contractible. Every use below is stated in this form and given its own justification (§3).

**Hypotheses.** Each is cited, or is a row of the soundness table, as noted.
- **H1** (presentation). 𝒱 is presented by an algebraically fibrant object Y of a combinatorial model category 𝓜_or of (∞,ω)-categories. Fibrant objects are the (∞,ω)-categories, and Theorem L interprets the coherence fragment in S_L(Y) for every algebraically fibrant Y, functorially along maps that preserve the chosen fillers (`models-comparison-extensions.md` §B.3; second reading §2, step 3).
- **H2** (the model category and the diagram objects).
  - (a) 𝓜_or is the left Bousfield localisation of the injective model structure on simplicial presheaves on Θ^or that presents oriented (∞,ω)-categories (`models-comparison-extensions.md` §B.2).
    - So it is combinatorial, left proper and **simplicial**: a left Bousfield localisation of a left proper combinatorial simplicial model category is simplicial (Hirschhorn, *Model Categories and Their Localizations*, Thm 4.1.1).
    - Its cofibrations are the monomorphisms.
    - Its fibrant objects are the local injective-fibrant presheaves, i.e. (∞,ω)-categories. For fibrant B and any R, the derived mapping space Map(R, B) is the ∞-groupoid of R-shaped diagrams in B.
  - (b) J ↦ 𝒱^{(J)}, the (∞,ω)-category of J-diagrams in 𝒱 with strong naturality, is an ∞-functor □^op → ∞Cat_ω. Every section from §14 on presupposes this.
  - *Earlier version.* PR 2273 pinned H2 to Ozornova–Rovelli–Verity 2023, which is about the pretensor of *saturated N-complicial sets*. Those present (∞,N)-categories for finite N, which is not the model 𝓜_or used here, so that pin did not apply. It is replaced by (a) and (b), and by Lemmas 2.1 and 2.3, which prove what was asked of H2 directly.
- **H3** (formers in 𝒱^J). 𝒱^J is presentable, and the formers of the kernel exist in it: limits, colimits, ⊗ and the residuals, INIT under the corrected hypotheses of row 11, FULL and SUB under (E_FULL) and (E_SUB) of row 10, and DESC at cocartesian θ at every k as an equivalence natural in base change (row 12; first review §5).
- **H4** (Lemma P, as corrected by the first review §4 and the second reading §4). For an admitted positive Δ and an admitted Φ, sources, targets and Φ are functors of the model built so far, on strong morphisms. Along a factor Λ with constant parameters they are pointwise. Targets preserve limits and are accessible. I re-derive the one consequence that is used, the graph lemma, in §4.6.
- **H5** (INIT). Initial models exist in Mod_J(Δ) (strong morphisms) for every J and every admitted Δ. Map_Mod(μΔ, σ) is contractible.
- **H6** (walking equivalence; only for §7). There is a contractible (∞,ω)-category 𝔼 with two objects such that a map 𝔼 → 𝒱 is the same as an equivalence of 𝒱 with its coinductive inverse data, and evaluation 𝒱^{(𝔼)} → 𝒱 at either object is an equivalence. This holds in coinductively complete models and in the gluing Gl (§46.3 step 1). It fails in C taken absolutely at tower-sourced cells (Lemma T), and that is (S-conj)'s scope.
- **H7** (size). A Grothendieck universe in the metatheory, so that the data presheaves of §3 are sets. The kernel gets no universe.

## 1. The cube category

**Definition.** □ has objects the powers Λᵐ (m ≥ 0) of the span Λ = (e⁻ ← r → e⁺). Its maps are generated by:
- *end faces* ∂_{i,ε} : Λᵐ⁻¹ → Λᵐ, inserting e^ε in coordinate i;
- *projections* p_i : Λᵐ → Λᵐ⁻¹, deleting coordinate i.

There are no diagonals, symmetries or connections.

**Lemma 1.1 (Eilenberg–Zilber).** □ is an EZ Reedy category: the degree is m, faces raise it and projections lower it. In every presheaf of sets X on □, each element x ∈ X(Λᵐ) is x = p*y for a unique projection p and a unique non-degenerate y. Non-degenerate means: not in the image of any projection.

*Proof.*
- Every map of □ factors uniquely as a projection followed by a face. The face–projection relations are the cubical identities without connections.
- Projections have sections (the end faces), so they are split epimorphisms. Two split epimorphisms with the same sections are equal, because a projection is determined by the set of deleted coordinates.
- So □ is EZ. Pinned: Campion, "Cubical sites as Eilenberg–Zilber categories", arXiv:2303.06206, Thm 7.9 and Cor. 7.10: every cubical site without diagonals is a strongly skeletal generalized Reedy category, hence EZ. With no symmetries or reversals, it is regular skeletal Reedy. The unique root is the Eilenberg–Zilber lemma for EZ categories. ∎

**Lemma 1.2 (end faces).** For j ∈ J = Λᵐ, the slice j/J is the end face ∏ᵢ jᵢ/Λ, with r/Λ = Λ and e/Λ = {e}. For an end face U ⊂ J, restriction 𝒱^J → 𝒱^U preserves every former of H3, strictly up to the chosen packages of §4.

*Proof.*
- The formula for j/J is the product of the slices.
- U is a cosieve, since no arrow of Λ leaves e. So for u ∈ U, u/J = u/U.
- *Pointwise formers* (limits, colimits, ⊗, DES) commute with restriction.
- *Internal homs:* [A, B](u) = lim over u/J of [A_{u′}, B_{u′}]-data, and u/J ⊂ U.
- *INIT:* restriction has the right adjoint Ran_U, with (Ran_U N)(j) = lim over U ∩ j/J of N. It sends models to models: S(Ran N) → T(Ran N) is the adjunct of S(N) → T(N), because S restricts pointwise and T preserves limits (H4). So restriction is a left adjoint on models that preserves initial objects.
- *FULL and SUB* are defined through j/J (§4.8), which is contained in U.
- *DESC:* by naturality in base change (H3). ∎

**Lemma 1.3 (projections).** For p : J × Λ → J, the constant-diagram functor p* : 𝒱^J → 𝒱^{J×Λ} preserves every former of H3.

*Proof.* The left adjoint of p* is colim along Λ, and its right adjoint is lim along Λ.
- p* preserves limits and colimits, since it has both adjoints.
- *Internal homs:* [p*A, p*B](j, k) is the limit of [A_j, B_j] over k/Λ. k/Λ has an initial object, so it is weakly contractible, and the limit is [A_j, B_j].
- *INIT:* lim_Λ is right adjoint to p* and sends models to models (targets preserve limits; sources have the comparison S(lim M) → lim S(M)). So p* preserves initial models.
- *FULL and SUB:* the marks are tested pointwise, and a constant diagram has the same values.
- *DESC:* p* commutes with base change and with colimits. ∎

The same two lemmas hold with Λ replaced by 𝔼 (§7), where both are immediate from H6.

## 2. The presentation

**Lemma 2.1 (a strict Reedy fibrant presentation).** There is a strict functor Y_• : □^op → 𝓜_or that is Reedy fibrant and presents J ↦ 𝒱^{(J)} (H2(b)), with Y_{pt} ≃ Y.

*Proof.*
1. *Rectify.* □ is an ordinary 1-category. By H2(b), J ↦ 𝒱^{(J)} is an ∞-functor from □^op into the underlying ∞-category of 𝓜_or. Every such functor is equivalent to the image of a strict diagram □^op → 𝓜_or (Lurie, HTT Prop. 4.2.4.4, for the combinatorial simplicial model category 𝓜_or).
2. *Reedy fibrant replacement.* By Campion's Thm 7.9 (Lemma 1.1), with no symmetries or reversals, □ is a regular skeletal Reedy category with trivial automorphism groups, i.e. an ordinary Reedy category. So the Reedy model structure on Fun(□^op, 𝓜_or) exists (Hovey, *Model Categories*, Thm 5.2.5). Its weak equivalences are pointwise. A fibrant replacement Y_• of the rectified diagram is Reedy fibrant and pointwise equivalent to it.
3. *Matching maps.* The matching object M_J Y at J = Λᵐ is the limit of Y over the proper end faces. Reedy fibrancy says Y_J → M_J Y is a fibration. M_J Y is a homotopy limit, and it presents 𝒱^{(∂Λᵐ)}, the diagrams on the union of the proper faces. ∎

**What this costs compared with a strict cotensor.** Y_{J×Λ} is equivalent to spans in Y_J, but not equal to them. So "a map in Y_{J×Λ} is a triple of maps with invertible squares" is a *reading*, chosen by one more package, P6′ in §4.6. That is the second reading's "second unsaid point".

**Lemma 2.2 (strict fillers).** There is a choice of fillers for the generators of R_L at every Y_J such that every face restriction and every projection preserves the chosen fillers. So each S_L(Y_J) is an L-model, and restrictions are strict L-model maps.

*Proof.* This is Lemma S of §3 applied to the package P1 of §4.1. ∎

**Lemma 2.3 (lifting equivalences along fibrations; replaces the citation in H2(b) of PR 2270).** Let q : A → B be a fibration between fibrant objects of 𝓜_or, i : R₀ ↪ R a monomorphism, and x : R → A. Let e be a path in Map(R, B), constant on R₀, from q x to a map y. Then there is x′ : R → A with q x′ = y and x′|_{R₀} = x|_{R₀} strictly, and a path from x to x′ in Map(R, A) over e, constant on R₀.

*Proof.* By SM7 (H2(a)), the map
Map(R, A) → Map(R₀, A) ×_{Map(R₀, B)} Map(R, B)
is a Kan fibration, because i is a cofibration and q a fibration. The path e, together with the constant path at x|_{R₀}, is a path in the base starting at the image of x. A Kan fibration has the right lifting property against Λ⁰[1] ↪ Δ[1]. So e lifts to a path starting at x, and its endpoint is x′. ∎

*Every dimension.* R is any finite cell complex, cells of every dimension included, so e is the whole relative equivalence of an R-shaped tuple at once. Nothing is lifted cell by cell, and no saturation or marking is needed.

*Why paths are the right notion.* An "equivalence relative to R₀" in §3 means exactly a path in the fibre of Map(R, B) → Map(R₀, B), because the solution ∞-groupoids of §3 are defined as subspaces of these fibres (below). So Lemma 2.3 is all that the strictification step uses. The coordinator's suggested route (the end inclusion into the marked edge is an acyclic cofibration, plus saturation) would also work in a marked model. In 𝓜_or the simplicial direction gives it for free.

## 3. The section lemma: the one place contractibility is used

**Definition (package).** Solution ∞-groupoids are taken literally as spaces. For data d at J, Sol_h(J, d) is the union of the path components of the fibre of Map(R_h, Y_J) → Map(R_h⁰, Y_J) over ⌈d⌉ on which the predicate holds. An "equivalence relative to R_h⁰" means a path in that fibre. A *package* h consists of:
1. a presheaf of sets D_h on □, the *data*;
2. for each J and d ∈ D_h(J), a finite cell complex R_h relative to a subcomplex R_h⁰, and a map ⌈d⌉ : R_h⁰ → Y_J. The *solutions* over d are the maps s : R_h → Y_J extending ⌈d⌉ that satisfy a predicate Sol_h(J, d) invariant under equivalence relative to R_h⁰;
3. stability:
   - (S-face) for a face f : U → J, f* sends solutions over d to solutions over f*d;
   - (S-deg) for a projection p, p* sends solutions over d to solutions over p*d;
   - here f* and p* act on Y_• and on D_h, and ⌈–⌉ is natural.

Then the solutions form a presheaf Sol_h → D_h.

**(S-contr).** For every J and d, the ∞-groupoid of solutions over d (equivalences relative to R_h⁰) is contractible.

**Lemma S (strict sections).** Let h be a package satisfying (S-contr). Then there is a section s_h : D_h → Sol_h of presheaves on □. Moreover:
- *Relative version.* For a sub-presheaf D′ ⊂ D_h closed under faces and projections, any section on D′ extends.
- *Uniqueness.* Any two sections are joined by an equivalence of sections, compatible with faces and projections.

*Proof.* By induction on the degree m, over all data at once. Suppose s has been chosen on all data of degree < m, compatibly with faces and projections. Let d ∈ D_h(Λᵐ).

1. *Degenerate d.* By Lemma 1.1, d = p*e for a unique projection p and a unique non-degenerate e, of lower degree. Put s(d) := p* s(e). It is a solution by (S-deg). It is well defined by the uniqueness of the root.
2. *Non-degenerate d.* The faces ∂_{i,ε}*d have degree m − 1, so their solutions s(∂_{i,ε}*d) are chosen. They agree on shared sub-faces, by induction, so they define one map s_∂ : R_h → M_J Y extending ⌈d⌉|_∂ (Lemma 2.1).
   - *A solution at J exists.* By (S-contr) the solution space over d is non-empty: pick a solution s₀.
   - *Its boundary agrees with s_∂ up to equivalence.* By (S-face), each face of s₀ is a solution over the corresponding face datum. The solution ∞-groupoid over ∂d is the limit over the faces of contractible ∞-groupoids. It is a homotopy limit, because Y_• is Reedy fibrant (Lemma 2.1), so it is contractible. So s₀|_∂ ≃ s_∂ by an equivalence e relative to R_h⁰.
   - *Strictify.* By Lemma 2.3, applied to the fibration Y_J → M_J Y (Lemma 2.1) with R := R_h and R₀ := R_h⁰,, there is s′ with s′|_∂ = s_∂ strictly and s′ ≃ s₀. The predicate is invariant, so s′ is a solution. Put s(d) := s′.
3. *Compatibility.*
   - A face of a degenerate d = p*e, in a direction that p deletes, is e. In any other direction it is p′* of a face of e, whose solution is p′* of the chosen one.
   - Faces of non-degenerate d have the chosen values by construction.
   - So s is a map of presheaves.

The relative version is the same induction, starting from D′. For uniqueness, run the same induction for the package whose data are pairs of sections and whose solutions are equivalences between them. Its solution spaces are path spaces of contractible spaces, so they are contractible. ∎

*Note on where the earlier sketches were short.* The second reading's step 2 asked for "a lift relative to the fillers on the faces, which exists because Y_J → M_J Y is a fibration". That works only if a solution already exists whose boundary is *equivalent* to the given one. That is the second bullet of step 2. It needs the boundary solution space to be contractible, which uses (S-face) for every package and the homotopy-limit property of Lemma 2.1. Both hold here, so the sketch was right, but this is where the argument actually sits.

## 4. The packages

Each package below satisfies (S-face) by Lemma 1.2 and (S-deg) by Lemma 1.3, applied to the property that defines its solutions. (S-contr) is checked case by case, and **every use of contractibility in the proof is one of these items.** The order is the second reading's outer order. A package's data may contain the chosen outputs of earlier packages.

### 4.1 P1: coherence fillers
- *Data:* a generator A ↪ B of R_L, and a map A → Y_J.
- *Solutions:* extensions B → Y_J.
- *(S-contr):* the generators are trivial cofibrations, and Y_J is fibrant. So the space of extensions is the fibre of the trivial fibration Map(B, Y_J) → Map(A, Y_J), which is contractible.
- (DES) towers are chosen in the same way, one filler per level, coinductively. Each level is a P1 instance.

### 4.2 P2: limits of finite diagrams
- *Data:* a finite diagram D : Θ → 𝒱^J, given by strict cells.
- *Solutions:* (L, λ), with λ a cone over D that is a limit cone. This is a homotopy-invariant property.
- *(S-contr):* the limit cones form the terminal objects of the ∞-category of cones, and the space of terminal objects is empty or contractible (HTT Prop. 1.2.12.9). It is non-empty by H3.
- Colimits, ⊗ and the residuals are the same, with their universal properties.

### 4.3 P3: factorisations through a universal object
- *Data:* a limit (L, λ) (from P2), an apex V, and a cone ν from V. Here V = W ⊗ Dᵏ for some k ≥ 0, with prescribed boundary maps b : W ⊗ ∂Dᵏ → L and boundary cells λ ∘ b ≅ ν|_∂.
- *Solutions:* f : V → L with f|_∂ = b and a cell λ ∘ f ≅ ν extending the boundary cells.
- *(S-contr):* the map Map(V, L) → Cone(V; D) is an equivalence, naturally in V, by the limit property. Apply it to ∂Dᵏ ↪ Dᵏ. The square
  ```
  Map(W⊗Dᵏ, L) → Cone(W⊗Dᵏ)
        ↓               ↓
  Map(W⊗∂Dᵏ, L) → Cone(W⊗∂Dᵏ)
  ```
  has horizontal equivalences, so it is a homotopy pullback. The solution space is its fibre over (b, ν, the boundary cells), which is a fibre of an equivalence, hence contractible.
- k = 0 is (BREP-intro). k ≥ 1 is Λ on cells, i.e. (higher). This is "every dimension" for Λ.

### 4.4 P4: initial models, recursors, model-morphism cells
- *Data:* the values of Γ's parameters at J, and Δ's interpretation as strict presheaf maps (sources, targets and marks, built from earlier packages).
- *Solutions:* an initial object μ of Mod_J(Δ).
- *(S-contr):* the space of initial objects is empty or contractible, and it is non-empty by H5.
- *Sub-packages:*
  - rec: data (μ, σ), solutions a model morphism μ → σ. The solution space is Map_Mod(μ, σ), contractible by H5.
  - model-morphism cells between two such maps: their solution space is a path space of Map_Mod(μ, σ), so it is contractible. This gives cone_h at Φ = X_i, the cell κ : rec_μ ≅ 1, and the higher cells of J2 at every level.

### 4.5 P5: the BREP object and its legs
- *Data:* P4's data together with Φ, a finite diagram whose objects are `lim`s over Δ.
- *Solutions:* a limit (∀Δ.Φ, λ) of the finite diagram Φ_J(μ). This is P2 at that diagram.
- π_σ := Φ_J(rec_σ) ∘ λ, composed by P1 coherences. Here Φ_J(rec_σ) : Φ_J(μ) → Φ_J(σ) is the action of Φ on the strong morphism rec_σ (H4). That action is the induced map between limits over earlier entries: each object of Φ is a `lim` over Δ, so the action is a P3 instance at k = 0. So π_σ involves no new choice.
- At Φ = X_i, Φ_J(μ) is the single object μ_i. Then ∀Δ.X_i is a limit of a one-object diagram, joined to μ_i by an equivalence that is a P2 solution.

### 4.6 P6: graphs

**Lemma 4.6 (graph lemma).** Mod_{J×Λ}(Δ) at a point constant along Λ is equivalent to Fun(Λ, Mod_J(Δ)^{str}), naturally in J.

*Proof.* By H4, along Λ with constant parameters every source and target is pointwise:
S_{J×Λ}(M)(j, k) = S_J(M(–, k))(j).
- *Along the telescope.* Suppose the part of Δ before an entry has been identified with Λ-diagrams of strong morphisms. The entry's source and target at J × Λ are then the pointwise ones, with transitions S(h), and an operation is a family of operations at e⁻, r and e⁺ with invertible squares. Invertible, because 𝒱^{J×Λ} has strong naturality. So the entry identifies with Λ-diagrams of strong morphisms of the next stage. This is the first review's §4 argument, now with the induction made explicit.
- *Marks* are pointwise, since a strongly natural cell is invertible iff it is invertible at each object. ∎

- *Data:* a strong J-model morphism h : σ → τ.
- *Solutions:* a J × Λ-model G with G|_{e⁻} = σ and G|_{e⁺} = τ strictly, whose leg l : G_r → σ is an equivalence of models, together with a model-morphism cell ω : ρ ≅ h ∘ l, where ρ : G_r → τ is the other leg.
- *(S-contr):* by Lemma 4.6, the solution space is the space of spans σ ←l– G_r –ρ→ τ in Mod_J(Δ)^{str} with l an equivalence and ω : ρ ≅ h l.
  - Forgetting ρ and ω is an equivalence onto the space of (G_r, l), because (ρ, ω) ranges over the paths from h l, which is a contractible space.
  - The space of objects with an equivalence to σ is contractible.
  - So the whole space is contractible.
- At h = rec_σ this is Gr(rec_σ).

**P6′: reading maps of Y_{J×Λ} as spans.**
- *Data:* a map g in Y_{J×Λ}.
- *Solutions:* an apex component g_r in Y_J and leg cells exhibiting the two squares against the end components g_{e⁻} and g_{e⁺}. The end components are strict, being the restrictions along the two end faces. The apex r is not an object of □, since {r} ⊂ Λ is not a cosieve, so g_r is part of the solution rather than a restriction.
- *(S-contr):* Y_{J×Λ} presents 𝒱^{(J×Λ)} ≃ (𝒱^{(J)})^{(Λ)}, the (∞,ω)-category of spans in 𝒱^{(J)} (H2(b)). So the solution space is the fibre of an equivalence over the given components, and it is contractible.
- *At degenerate data* p*V the root rule of Lemma S gives p* of the identity reading, so the leg cells are identities. By the third point of the second reading's §2, Gr(1_σ) need not be degenerate, and nothing below uses that it is.

### 4.7 P7: the cells of BREP at general Φ
- *u* : Φ(rec_X)·π_G ≅ π_{X,Δ}, over Γ, Δ. At a J-point (γ, σ), both sides are cones from ∀Δ.Φ to Φ_J(σ) of the form Φ_J(m)·λ, for m a point of the contractible Map_Mod(μ, σ):
  - on the left, m = rec_σ ∘ (the identification of G with μ);
  - on the right, m = rec_σ.
  - *Solutions:* Φ_J(p)·λ for p a path between them in Map_Mod(μ, σ). The space of such p is a path space of a contractible space, so it is contractible.
  - Φ_J acts on paths of strong morphisms, because it is an ∞-functor on Mod_J(Δ)^{str} (H4).
- *w* : u[G] ≅ Φ(κ)·π_G. Both sides are Φ_J of paths in the contractible Map_Mod(μ, μ), between the same ends. *Solutions:* Φ_J of a 2-path between them. These form a contractible space for the same reason.
- *cone_h at general Φ* is notation (kernel summary), so it needs no package.

### 4.8 P8: FULL and SUB
- *FULL:* x ∈ L(j) is in Full_J(j) iff ⟦c⟧_{j/J}, at the extension of x to j/J, is marked at every object of j/J (second reading §3). j/J is an end face by Lemma 1.2, so this is a strict condition on data. Full_J is then determined as the full sub-object: a P2-type package whose universal property is (E_FULL) of row 10, and whose solution space is contractible because it is the space of representing objects for a functor.
- *SUB:* the same, with the invertibility profile tested at j. Transitions preserve invertibility.
- *(S-face):* by j/J ⊂ U for j ∈ U. *(S-deg):* the condition at a constant point is the condition for the constant value.

### 4.9 P9: DESC
- *Data:* descent data in 𝒱^J.
- *Solutions:* a glued fibration with its R_μ-equivalence.
- *(S-contr):* by H3, Fib^cocart(colim^μ γ) ≃ lim Fib^cocart(γ), naturally in base change. So the space of glued fibrations over given data is a fibre of an equivalence, hence contractible. Fibrations in 𝒱^J are sections over J of j ↦ Fib^cocart(S(j)) (first review §5), so this holds at every m.

## 5. Theorem R

**Theorem R.** Fix the sections s_h of Lemma S for the packages of §4, in the order of §4. Then, by structural recursion on terms, every term t over Γ has an interpretation ⟦t⟧ that is a map of presheaves on □, from J-points of Γ to values in Y_J. In particular:
- **(E)** ⟦t⟧ commutes strictly with every end face;
- **(I)** ⟦t⟧ commutes strictly with every projection, so constant points take constant values;
- **(S)** ⟦t[σ]⟧ = ⟦t⟧ ∘ ⟦σ⟧ strictly;
- **(B)** for every BREP instance with body c over Γ, Δ, every J-point γ of Γ and every J-model σ of Δ(γ), the cell β_σ : π_σ ∘ Λ_Δ c ≅ c(γ, σ) exists and is a value of ⟦–⟧, so it satisfies (E), (I) and (S). The same holds for cell bodies α : Φ(W ⊗ Dᵏ), for every k.

*Proof.*

**Definition of ⟦t⟧.** A head of package h is interpreted by s_h applied to the datum built from the interpretations of its arguments. For a binder (Λ_Δ c, FULL's body, and so on), the datum contains the family
(f : J′ → J, δ a J′-point of Δ over f*γ) ↦ ⟦c⟧(f*γ, δ),
over all J′ → J. Since c is a proper subterm, ⟦c⟧ is defined at every shape by the induction hypothesis. This datum lies in D_h: it has the properties of H4 and H5 at every J′ (second reading's "first unsaid point"), because ⟦c⟧ is a presheaf map, again by the induction hypothesis.

**(E), (I).** s_h is a map of presheaves (Lemma S), and the datum is natural in J, because the parameters are and the body family is restricted by precomposition. A composite of presheaf maps is one.

**(S).** By induction on t. The datum of t[σ] at γ is built from the ⟦u[σ]⟧(γ) = ⟦u⟧(⟦σ⟧γ) and from the body family (f, δ) ↦ ⟦c[σ, δ]⟧ = ⟦c⟧(⟦σ⟧(f*γ), δ). The data contain only these values, not γ itself. So the datum of t[σ] at γ is literally the datum of t at ⟦σ⟧γ, and s_h gives the same output.

**(B).** Let γ be a J-point of Γ, σ a J-model, and put μ := μΔ_J(γ) (P4) and L := ∀Δ.Φ (P5).
1. *The graph.* Let G := Gr(rec_σ) (P6). It is a model at the J × Λ-point p*γ, by Lemma 4.6, because Δ(p*γ) = p*Δ(γ) by (I). Its ends are μ and σ, its legs are l : G_r → μ (an equivalence) and ρ : G_r → σ, and ω : ρ ≅ rec_σ ∘ l.
2. *The body at the graph.* ⟦W⟧(p*γ) = p*⟦W⟧(γ) by (I). So ν := ⟦c⟧(p*γ, G) is a map in Y_{J×Λ} from p*W to Φ_{J×Λ}(G). Its reading by P6′ (§4.6) is a triple of cones (ν_{e⁻}, ν_r, ν_{e⁺}), with the cells of p*W's legs ι₋ and ι₊ (P6′'s reading of a degenerate datum) and invertible cells
   θ₋ : Φ(l) ∘ ν_r ≅ ν_{e⁻} ∘ ι₋,   θ₊ : Φ(ρ) ∘ ν_r ≅ ν_{e⁺} ∘ ι₊.
   Here Φ_{J×Λ}(G) has legs Φ(l) and Φ(ρ) by Lemma 4.6 and H4.
   - P6′ reads the degenerate datum p*W as the constant span, so ι₋ and ι₊ are its two leg equivalences, read on the same apex.
   - By (S-deg) and the root rule of Lemma S, P6′'s reading of p*V is p* of the reading at J. That is the identity span on V, so ι₋ = ι₊ = 1_W.
   - This is where strictness in the projection direction does its work: it fixes the reading of constant data, so the first review's non-unique equivalence cannot enter.
3. *The ends.* By (E), ν_{e⁻} = ⟦c⟧(γ, μ) and ν_{e⁺} = ⟦c⟧(γ, σ).
4. *Λ.* Λ_Δ c := the P3 solution f : W → L with a cell χ : λ ∘ f ≅ ν_{e⁻} = ⟦c⟧(γ, μ).
5. *β.* The composite
   π_σ ∘ f = Φ(rec_σ) λ f ≅[Φ(rec_σ)χ] Φ(rec_σ) ν_{e⁻} ≅[θ₋⁻¹] Φ(rec_σ) Φ(l) ν_r ≅[Φ(ω)⁻¹] Φ(ρ) ν_r ≅[θ₊] ν_{e⁺} = ⟦c⟧(γ, σ).
   Each step is a cell already chosen, a Φ-image of a chosen path, or a (DES) inverse (P1). Their composite is a P1 coherence composite. Define β_σ to be this composite. It is a value of ⟦–⟧, because every ingredient is.
6. *Cell bodies.* Replace W by W ⊗ Dᵏ, with its prescribed boundary. W ⊗ Dᵏ lies over Γ alone, so it is constant along Λ. Steps 1–5 apply verbatim, with P3 at k. ∎

**Corollary 5.1 (the BREP rules are sound at every J).**
- *(BREP-form), (BREP-leg), (BREP-intro), (higher)* are P5, the definition of π_σ, and P3 at k = 0 and at k ≥ 1.
- *(BREP-β)* is (B).
- *(BREP-cone) at Φ = X_i* is a P4 model-morphism cell. So **(C2) holds by construction**: cone cells are chosen in Map_Mod, so they are cells of model morphisms.
- *u and w at general Φ* are P7.
- *(BREP-mark):* by Lemma 4.6 and the pointwise reading of marks.
- *η, (C1), (C3), (C4)* are derived in the kernel (`chosen-cells.md` §3, spec kernel summary), so their interpretations are interpretations of derived terms.
- *What a derived rule could still need.* A derived rule's soundness is automatic, unless its derivation uses an equality of interpretations that is not a kernel rule. The derivations of (C1) and (C3) in `chosen-cells.md` §3 use only BREP-β, Λ on cells and (DES). The second reading's §5 checks that no clause needs (F). ∎

## 6. Every dimension, and general Φ: what was used where

| Dimension or generality | Where it enters | Handled by |
|---|---|---|
| cube dimension m | the section induction | Lemma S at every degree; Lemma 2.1 at every m |
| cell dimension k of the body | Λ on cells, β at cells, (C4) | P3 at k; §5 step 6 |
| dimension of Δ's operations (cells out of S(X)) | Lemma 4.6 | the telescope step, with S(X) ⊗ Dⁿ pointwise along Λ |
| coherence above 2-cells in J-diagrams | DESC, models in 𝒱^J | strong naturality throughout; DESC at every level (P9) |
| general finite Φ | legs, u, w, β | P5, P7; §5 step 5 uses Φ only through H4 |
| nested binders | bodies containing binders | the recursion is on terms, at all shapes at once. An inner β at J × Λ reads its body at J × Λ × Λ, a smaller term |
| marked Δ, marked bodies | (BREP-mark), (LAM-inv) | pointwise marks; strongly natural cells are invertible iff pointwise |

## 7. (Core_J) for BREP with an open body

**Statement (§46.3).** For every J ∈ □, the interpretation of BREP in J-diagrams (∀Δ.Φ, π, Λ, β, the cone cells, u, w, and Λ on cells) is natural on the core of its parameters in J-diagrams, evidence and binder bodies included, compatibly with (E) and (I).

**Making "natural on the core" precise.** Let □_𝔼 be the category with objects Λᵐ × 𝔼ⁿ and maps generated by end faces and projections in both kinds of factor. Here 𝔼 is H6's walking equivalence, with its two objects as end faces.
- A path in the core of the parameters at J is a (J × 𝔼)-point whose two 𝔼-ends are the given points.
- Higher paths are (J × 𝔼ⁿ)-points.
- *Natural on the core* means: the interpretation extends to (J × 𝔼ⁿ)-points, compatibly with all faces and projections.

**Theorem 7.1.** Under H6, Theorem R holds verbatim with □_𝔼 in place of □. Hence (Core_J) holds for BREP with an open body, and for every former of §4.

*Proof.*
1. *□_𝔼 is EZ Reedy*, being a product of the EZ categories generated by Λ and by 𝔼, each with faces and projections (the proof of Lemma 1.1 uses only the coordinatewise face/projection combinatorics, so it applies verbatim with two kinds of coordinate). So Lemma 1.1 holds.
2. *Lemmas 1.2 and 1.3 for 𝔼 factors.* By H6, evaluation at an end of 𝔼 and the constant functor are inverse equivalences 𝒱^{(𝔼)} ≃ 𝒱. So they preserve every former and every universal property.
3. *Lemma 2.1* for □_𝔼: rectify J ↦ 𝒱^{(J)} on □_𝔼^op, which is again an ordinary Reedy category with trivial automorphisms, then replace it Reedy fibrantly. Lemma 2.3 is unchanged.
4. *Packages.* P1–P9 have (S-contr) at J × 𝔼ⁿ, because 𝒱^{J×𝔼ⁿ} ≃ 𝒱^J preserves every universal property used in §4. Lemma 4.6 is unchanged, since Λ and 𝔼 factors are independent.
5. So Lemma S gives sections over □_𝔼, and §5's recursion defines ⟦t⟧ on □_𝔼-points.
6. *The body.* Its family is now indexed over □_𝔼. This is the induction hypothesis of (Core) for the body: it is exactly what it means for ⟦c⟧ to be natural on cores, and it holds because c is a proper subterm.
7. *Evidence parameters.* These are values like any other: a path of evidence is a (J × 𝔼)-point of the evidence entries, which is how the comparison e ≈_c e′ is read (§46.3 step 2, R1).
8. *Tower-sourced cells.* In the model Gl, a cell of D is an equivalence by §46.3 step 1, so it extends to 𝔼 by H6. ∎

**What this adds to §46.4.** The final-text check asked for two things.
- *"What moves includes β at every model".* Here β is a value of the presheaf map at J × 𝔼 × Λ, so it moves with the rest.
- *"Theorem R is not a uniqueness statement".* Naturality now does not come from uniqueness at all: it comes from evaluating the same strict sections at shapes with 𝔼 factors. Uniqueness enters only inside each package's (S-contr).
- Dependence of Δ on Γ: μΔ moves because P4 is chosen at J × 𝔼 as well.

## 8. Where the proof needs more than the earlier sketches stated

1. **The strictification step of Lemma S** needs two things: lifting of relative equivalences along the matching fibrations, which is now proved as Lemma 2.3 from SM7, and contractibility of the boundary solution space. The second needs (S-face) for *every* package and the homotopy-limit property of Lemma 2.1. The earlier sketches used both implicitly. *No extra assumption remains here.*
2. **No strict cotensor is assumed.** The leg-square reading is the package P6′. Strictness along projections makes the reading of constant data the identity, which is what (B) needs. The only assumption is H2(b), that J ↦ 𝒱^{(J)} exists as an ∞-functor, which every earlier version presupposed.
3. **(Core_J) needs H6**, the walking equivalence with 𝒱^{(𝔼)} ≃ 𝒱. In C taken absolutely, tower-sourced equivalences do not extend to 𝔼 (Lemma T). So (Core_J), and with it (CYL-ind)'s BREP row, holds in the coinductively complete model and in Gl, and in C for tower-free parameters. This is (S-conj)'s scope (`s-forall-nat-draft.md` §5.0), so nothing new is lost. *Weakest assumption:* H6 for the cells along which naturality is asked, i.e. "every cell of the parameter cylinder is a path in the model". This is §46.3 step 1.
4. **INIT at non-constant parameters (P4 at J).** This needs H5 in 𝒱^J for Δ(γ) with γ varying along J, under row 11's corrected hypotheses: the sources of `inv` operations satisfy the target condition, and sorts are over fixed bases.
   - The first hypothesis is pointwise, so it holds in 𝒱^J.
   - The second needs a base that is fixed in Γ's sense to stay fixed after passing to J-diagrams, which is (I).
   - Nothing further is needed, but the INIT row's existence proof must be cited at 𝒱^J, not just at 𝒱. It is Adámek–Rosický in the presentable 𝒱^J (H3), which is fine.
5. **FULL and SUB inside a body** rely on (E_FULL) and (E_SUB) existing in 𝒱^J. Row 10 states them for ∞Cat^coind, with other models listed as open. In C and Gl this is §29–30's input (ii). *So Theorem R inside FULL- or SUB-bodies has row 10's status, not its own.* This was implicit in the sketches.
6. **Nothing failed.** No step needed (F), longer spines, (PW) or uniqueness of graphs at identities.

## 9. Summary of status

| Item | Status here |
|---|---|
| Theorem R, (E), (I), (S), (B), every m and k, general Φ | **argued in full**, relative to H1–H5 and H7 |
| BREP rules at every J, including (C2) by construction | argued (Cor. 5.1) |
| (Core_J) for BREP with an open body | argued (Thm 7.1), relative to H6 as well |
| FULL/SUB bodies | relative to row 10's (E_FULL)/(E_SUB) |
| H2(a) | 𝓜_or as in `models-comparison-extensions.md` §B.2; simplicial by Hirschhorn Thm 4.1.1 |
| former H2(b) (lifting equivalences) | **proved** (Lemma 2.3, from SM7) |
| H2(b) (J ↦ 𝒱^{(J)} as an ∞-functor) | presupposed by every version of Theorem R |

**Owner of the remaining items:**
- updating `kernel-soundness.md` §§14–21, §46.4 and E11 to point here: "Prove the whole kernel sound";
- an independent check of this file: to be assigned by the coordinator.
