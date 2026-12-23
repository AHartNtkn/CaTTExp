# Theorem R for BREP with an open body: the full proof, and (Core_J)

*2026-12-22, thread "Review the conservativity reduction proof", ledger E11. The split was agreed with "Prove the whole kernel sound": this file proves the theorem, and that thread updates `kernel-soundness.md` §§14–21, §46.4 and the E11 row.*

*This replaces the sketches of `kernel-soundness.md` §14, §18 and §§20–21, which were checked by `reviews/theorem-r-2026-12-22.md` and `archive/reviews/theorem-r-second-reading-2026-12-22.md`. All their corrections are included: 𝒥 is a cube category; FULL tests marks on j/J; Lemma P goes along the telescope; DESC is used at every level; (F) is dropped.*

*Revision 3 (after the line-by-line check `reviews/theorem-r-proof-check-2026-12-22.md`, PR 2284). It applies repairs T1–T4, T6 and T7, and the wording points of the check's §1. T5 (the gluing Gl) is owned by "Prove the whole kernel sound", and §0 states what is relative to it.*
- *T1:* the legs of BREP at a general Φ are defined through graphs, not through a functor Φ.
- *T2:* reading constant data is prescribed by the relative Lemma S, and packages may take values in Y_{J×Λ}.
- *T3:* the boundary loop for cell bodies is filled.
- *T4:* P10 for (CYL-ind), and the remaining heads.
- *T6:* H6 is split, so (Core_J) holds in C without restriction.
- *T7:* relative Ran.
- *Everything is now over the cube category with 𝔼 factors from the start.*

*Status: argued, by hand. Nothing is machine-checked. Second reading of revision 3: `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §1 (PR 2344). It found §4.5 right and two steps wrong, the composite graph and ι of §4.7, and P10. Revision 4 applies its repairs (Gr_n, ι from the constant model, w by coherence, P10a/P10b, P6′ in stages), each checked by this thread before it was applied.*

> **The packages added on 2026-12-23 have been read** (`reviews/theorem-r-new-packages-check-2026-12-23.md`). The claims hold, with repairs to write in: P9 needs sections over J and not a limit of spaces; the general form of the coherence rule is P10 and not P1; last structures are not pointwise at varying parameters, but restrict to faces by an extension by ∅; (nat) needs a package, given there.

## 0. Statement, scope, hypotheses

**What is proved.**
- Theorem R (§5), at every cube shape and at every cell dimension k of a body (Λ on cells). It covers BREP with any finite cone diagram Φ, whose objects are `lim` over Δ and whose arrows are arbitrary terms over Γ, Δ, and an open body c over Γ, Δ.
- (BREP-β), (BREP-leg), (BREP-cone) at Φ = X_i, the cells u and w at general Φ, η, and (C1)–(C4).
- (Core_J) for BREP (§7), in the form of `kernel-soundness.md` §46.3, in every model, C included (T6).
- Every head of the kernel has a package or a stated reduction to one (§4.10, T4, and §4.11 for chapter 8 and the remaining kernel-coverage cases).

**Scope.** 𝒱 is C or the coinductively complete model. *For the gluing Gl*, the proof applies once H3 and H5 hold for Gl^J. Gl is not presentable, so these are not covered here (check T5). They are owned by "Prove the whole kernel sound", following `kernel-soundness.md` §§26.2, 34.7–34.10. Everything that reads Theorem R in Gl inherits this: (CYL-ind) with tower evidence, C5⁺, and conservativity. *In Gl, Theorem R holds in a relative form* (`reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §2.4):
- the syntactic component is the span translation of the term, with its cells κ_t;
- (E) and (S) are strict, but (I) holds only up to a chosen path (Lemma C of the rectification check, PR 1595);
- the displayed part is given by the packages below, over that translation.

For values in C itself, (I) is strict as written.

**Conventions.**
- *Space* means Kan complex, or ∞-groupoid when the presentation does not matter.
- A *contractible space of solutions* is always a space of the form fixed in §3: path components of a fibre of mapping spaces, cut out by an equivalence-invariant predicate. **When a solution is an object or a cell "together with an identification", the identification is part of the solution** (check T1, T2). A bare predicate such as "is of the form Φ(p)·λ" or "is a span equivalent to g" does not give a contractible space in general.

**Hypotheses.**
- **H1** (presentation). 𝒱 is presented by an algebraically fibrant object Y of 𝓜_or. Theorem L interprets the coherence fragment in S_L(Y) for every algebraically fibrant Y, functorially along maps preserving the chosen fillers (`models-comparison-extensions.md` §B.3; second reading §2, step 3).
- **H2** (the model category).
  - (a) 𝓜_or is the left Bousfield localisation of the injective model structure on simplicial presheaves on Θ^or that presents **oriented categories**, i.e. categories enriched in ∞Cat with the lax Gray tensor (`models-comparison-extensions.md` §B.2). It is combinatorial, left proper and simplicial (Lurie, HTT Prop. A.3.7.3), and its cofibrations are the monomorphisms.
  - *Completeness.* Fibrant objects are nerves of complete oriented categories. So for fibrant B, a path in Map(R, B) is the same as an equivalence of R-shaped tuples in B (check §1).
  - (b) J ↦ 𝒱^{(J)}, J-diagrams with strong naturality, is an ∞-functor on the shapes of §1, with 𝒱^{(J×K)} ≃ (𝒱^{(J)})^{(K)}.
    - *Proof sketch (check §1).* For an ordinary category J, let C ⊠ J be the oriented category with objects Ob C × Ob J and homs C(a, a′) × J(j, j′). It is defined because spaces act centrally on (∞Cat, Gray). It preserves colimits in C, so it has a right adjoint 𝒱 ↦ 𝒱^{(J)}, functorial in J. (C ⊠ K) ⊠ J ≃ C ⊠ (J × K) gives the product law. A map D ⊠ [1] → 𝒱 is a pseudo-natural transformation, because the arrow of J commutes strictly with the cells of D.
    - *Not to be confused with:* the marked-nerve power of PR 2273, which presents diagrams with every arrow inverted. For Λ that is a path object, not spans. Marking is right for 𝔼 and wrong for Λ.
- **H3** (formers in 𝒱^J). 𝒱^J is presentable, and the formers exist in it:
  - limits, colimits, ⊗ and the residuals;
  - INIT under row 11's corrected hypotheses;
  - the full image Img and (full) (§4.8′; FULL and SUB are no longer rules; the core and the k-cores are terms, so they need no case);
  - descent: gluing along a cell of type ≡ or →, at every level, as an equivalence natural in base change (row 12, restated in §4.9).
- **H4** (Lemma P along the telescope; first review §4, second reading §4). For an admitted positive Δ, every source and target is a functor of the model built so far, on strong morphisms. Along a factor Λ or 𝔼 with constant parameters it is pointwise. Targets preserve limits and are accessible.
  - *Cell entries:* their boundaries are terms built from earlier entries, by the spec's clause for cell entries (spec §9.3). So they act on strong morphisms along the telescope as well (check T7).
  - *Not assumed:* that a cone target Φ is a functor. Its arrows are arbitrary terms (check T1).
- **H5** (INIT). Initial models exist in Mod_J(Δ) (strong morphisms) for every shape J and every admitted Δ, and Map_Mod(μΔ, σ) is contractible.
- **H6a** (interval). There is a contractible oriented category 𝔼 with two objects, and evaluation 𝒱^{(𝔼)} → 𝒱 at either object is an equivalence. This **holds in every model, C included**, because 𝔼 ≃ pt.
- **H6b** (cells as paths). Every `inv` cell of the interpretation, with its inverse data, extends to 𝔼, and the space of extensions is contractible.
  - This holds in the coinductively complete model and in Gl (§46.3 step 1), and in C for cells whose evidence uses no tower.
  - It is used **only** in P10 (ind), in conj (§4.10), and at the variables of type ≡ of the coherence rule's pasting contexts, globular or planar (P1 notes). That is (S-conj)'s scope (check T6).
- **H7** (size). A Grothendieck universe in the metatheory, so that data presheaves are sets. The kernel gets no universe.

## 1. The cube category

**Definition.** □ has objects Λᵐ × 𝔼ⁿ (m, n ≥ 0), where Λ = (e⁻ ← r → e⁺) is the span and 𝔼 is H6a's interval, with objects e⁻ and e⁺. Its maps are generated by:
- *end faces*, inserting e^ε in one coordinate of either kind;
- *projections*, deleting one coordinate.

There are no diagonals, symmetries or connections. Proving everything over this □ from the start serves (Core_J) (§7), u and w (§4.7), ind and (G-abs) (§4.10) at once (check T4).

**Lemma 1.1 (Eilenberg–Zilber).** □ is an EZ Reedy category, with degree m + n. In every presheaf of sets on □, each element is p*y for a unique projection p and a unique non-degenerate y.

*Proof.*
- Every map factors uniquely as a projection followed by a face.
- Projections are split by end faces, and a projection is determined by its deleted coordinates.
- Campion, "Cubical sites as Eilenberg–Zilber categories", arXiv:2303.06206, Thm 7.9 and Cor. 7.10: a cubical site without diagonals is a strongly skeletal generalized Reedy category, hence EZ. With no symmetries or reversals it is regular skeletal Reedy, i.e. ordinary Reedy with trivial automorphisms.
- Two kinds of coordinate change none of this, since the argument is coordinatewise. ∎

**Lemma 1.2 (end faces).** For j ∈ J, the slice j/J is an end face: it is the product of r/Λ = Λ, e/Λ = {e}, and 𝔼 (or {e}) at the 𝔼 coordinates. For an end face U ⊂ J, restriction 𝒱^J → 𝒱^U preserves every former of H3.

*Proof.*
- U is a cosieve in the Λ directions, and in the 𝔼 directions restriction is an equivalence (H6a). So u/J = u/U up to equivalence.
- *Pointwise formers* commute with restriction.
- *Internal homs:* their value at u is a limit over u/J.
- *INIT, relative to bases (check T7).* Restriction has the right adjoint N ↦ Ran_U N ×_{Ran_U(B|_U)} B, for sorts over a base B and targets with parameters. It sends models to models: S(Ran N) → T(Ran N) is the adjunct of S(N) → T(N), because S restricts pointwise and T preserves limits over its base. So restriction preserves initial models.
- *FULL* is defined through j/J (§4.8).
- *DESC:* by naturality in base change. ∎

**Lemma 1.3 (projections).** For a projection p, the constant-diagram functor p* preserves every former of H3.

*Proof.*
- p* has both adjoints (colim and lim along the deleted factor), so it preserves limits and colimits.
- *Internal homs:* at (j, k) the value is a limit over k/Λ, which has an initial object, so it is weakly contractible. Along 𝔼, use H6a.
- *INIT:* lim along the factor is right adjoint to p* and sends models to models; over a base use lim p*B = B. So p* preserves initial models.
- *FULL, SUB and DESC:* pointwise. ∎

## 2. The presentation

**Lemma 2.1 (a strict Reedy fibrant presentation).** There is a strict Reedy fibrant Y_• : □^op → 𝓜_or presenting J ↦ 𝒱^{(J)} (H2(b)), with Y_pt ≃ Y.

*Proof.*
1. Rectify the ∞-functor of H2(b) to a strict diagram (HTT Prop. 4.2.4.4).
2. □ is ordinary Reedy (Lemma 1.1), so the Reedy model structure on Fun(□^op, 𝓜_or) exists (Hovey, *Model Categories*, Thm 5.2.5). Take a fibrant replacement.
3. The matching map Y_J → M_J Y, to the limit over the proper end faces, is a fibration, and M_J Y is a homotopy limit. ∎

**Diagrams over enlarged shapes.** For a fixed shape K, the diagram J ↦ Y_{J×K} is Reedy fibrant over □ in J relative to K-ends (check T2). Its matching map at J is
Y_{J×K} → (the limit over (∂J × K) ∪ (J × ∂K)),
and (∂J × K) ∪ (J × ∂K) is a union of faces of J × K, so this map is a fibration of Y_• itself. Packages may take values in such diagrams.

**Lemma 2.2 (strict fillers).** Fillers for the generators of R_L can be chosen at every Y_J so that every face and projection preserves them. Each S_L(Y_J) is an L-model, and restrictions are strict L-model maps.

*Proof.* Lemma S applied to P1. ∎

**Lemma 2.3 (lifting equivalences along fibrations).** Let q : A → B be a fibration between fibrant objects, i : R₀ ↪ R a monomorphism, x : R → A, and e a path in Map(R, B), constant on R₀, from q x to y. Then there is x′ with q x′ = y and x′|_{R₀} = x|_{R₀}, together with a path x ⇝ x′ over e, constant on R₀.

*Proof.* By SM7, Map(R, A) → Map(R₀, A) ×_{Map(R₀, B)} Map(R, B) is a Kan fibration, and paths lift from their start. A version that needs no simplicial structure is Hirschhorn, Prop. 7.3.11 and Cor. 7.3.12(2), applied under R₀ (check §1). R is any finite cell complex, so this covers every dimension at once. By completeness (H2(a)), a path is an equivalence of tuples. ∎

## 3. The section lemma: the one place contractibility is used

**Definition (package).** A package h consists of the following.
1. *Data:* a presheaf of sets D_h on □.
2. *Target:* a Reedy fibrant diagram Z_• of the kind in §2, i.e. Y_• or J ↦ Y_{J×K}.
3. *Shape:* for each d ∈ D_h(J), a finite cell complex R_h relative to R_h⁰, and a map ⌈d⌉ : R_h⁰ → Z_J, natural in J. Prescribed restrictions, such as a graph's Λ-ends, are part of ⌈d⌉.
4. *Solutions:* Sol_h(J, d) is the union of those path components of the fibre of Map(R_h, Z_J) → Map(R_h⁰, Z_J) over ⌈d⌉ on which an equivalence-invariant predicate holds.
5. *Stability:* (S-face) and (S-deg). Faces and projections send solutions to solutions.

**(S-contr).** Every Sol_h(J, d) is contractible.

**Lemma S (strict sections).** If h satisfies (S-contr), then there is a section s_h : D_h → Sol_h of presheaves on □. Moreover:
- *Relative version.* For a sub-presheaf D′ ⊂ D_h closed under faces and projections, every section on D′ extends.
- *Uniqueness.* Any two sections are joined by an equivalence of sections.

*Proof.* By induction on the degree, over all data at once.
1. *Degenerate d.* Then d = p*e with e non-degenerate (Lemma 1.1). Put s(d) := p* s(e). It is a solution by (S-deg), and well defined by the uniqueness of the root.
2. *Non-degenerate d, not in D′.* The face solutions agree on shared faces, by induction, so they give s_∂ into the matching object.
   - By (S-contr), pick a solution s₀ at d.
   - By (S-face), s₀|_∂ is a boundary solution. The boundary solution space is a homotopy limit (Lemma 2.1) of contractible spaces, so it is contractible. Hence s₀|_∂ ≃ s_∂.
   - By Lemma 2.3 along the matching fibration, there is s′ with s′|_∂ = s_∂ strictly and s′ ≃ s₀. It is a solution, since the predicate is invariant.
3. *Compatibility.* As before: faces of p*e are p′* of faces of e, or e itself.

The relative version starts the induction from D′. Uniqueness is the same induction at the package of equivalences between two sections, whose solution spaces are path spaces of contractible spaces. ∎

## 4. The packages

(S-face) and (S-deg) hold by Lemmas 1.2 and 1.3 for every package below. (S-contr) is argued for each one, and **every use of contractibility in the proof is one of these items.** The order is the second reading's outer order.

### 4.1 P1: coherence fillers
- *Data:* a generator A ↪ B of R_L and a map A → Y_J.
- *Solutions:* extensions B → Y_J.
- *(S-contr):* the fibre of the trivial fibration Map(B, Y_J) → Map(A, Y_J).
- (DES) towers, and evidence towers in general, are chosen level by level as P1 instances (check T7, last point).
- *The one coherence rule* [added 2026-12-23; repaired after `reviews/theorem-r-new-packages-check-2026-12-23.md` §3].
  - *Patterns.* Δ contains cells of type ≡, so A ↪ B is not a generator of R_L. Use instead the **complex of Δ**, for the one rule over a pasting context Δ that is globular or a planar tree T (spec kernel-summary §8). (SLOT-coh) is gone; its complex survives as this one, and the construction is the one recorded in §4.11 with Π := Δ.
    - *Reading of Δ.* At a planar tree the lowest cells of each vertex Θ_v are multimaps, read as maps out of the P2 tensor of their inputs (P11). The value is taken in the pair P_Δ = (𝓜, 𝓔) that Δ presents, with the shapes ⟦Θ_v⟧ in the gaps of the input word w(T). The side condition ⟦s⟧ = ⟦t⟧ is computed there, in the Gray tensor of the shapes. A globular Δ is the tree with one input, and then P_Δ is the free ω-category on Δ.
    - *E_A* has the generating cell of each variable of Δ, with an 𝔼-cell for each variable of type ≡, and one generic solution for each term in T(A): P2 for the tensor of an input word, P11 for τ_T and for composites, P1 for an inner coh and for inverse data, R_{A_k} for a head k[τ]. The contraction gives E_A ≃ Δ₀. The side condition gives a cell over Δ₀, and R_A adds h **with an identification** with that cell. Then E_A → R_A is a trivial cofibration. Without the identification, the fillers form a torsor under loops and not a contractible space. Since t ≡ u is a type read as a path, H6b is not used.
  - *The general form,* where Δ contracts to Γ₀ and the type A may contain any former (for example ind at p : x ≡ y, with A(y, p) the type of a map out of an initial model that depends on y). This is **P10**, not P1. The coordinates of Δ over Γ₀ form an iterated based path space. P10a gives a path ê from κ to σ that is constant at κ, and P10b transports the value of the pattern's coherence along it. (coh-β) is comp: at κ the path is constant. H6a is enough, since these cells are paths.
- *First and last structures* (`ad-hoc-primitives.md` §2.3) [repaired after the check, §4]. At parameters constant along J, the structures in 𝒱^{(J)} are Fun(J, Struct), so first and last structures are constant diagrams. **At varying parameters this fails for last structures.** *Example:* Σ = (X, K ⊗ X → A). Its last structure is K\A, and in 𝒱^J its value at j is an end over j/J, not K_j\A_j. What Lemma S needs is less, and it holds:
  > **Lemma.** Let Σ be of direction *last*. Its last structure exists in 𝒱^J at every J-point of the parameters, and restriction to an end face and the constant-diagram functor p* preserve it.
  *Proof.* *Existence:* 𝒱^J is presentable, and linear sources preserve colimits there, since colimits and ⊗ are pointwise. So the colimit argument applies in 𝒱^J itself. *End faces U:* U is closed under arrows out of it, so the left adjoint of restriction extends M by ∅ outside U. That extension is a structure in exactly one way: a linear source is ∅ at ∅, and at u ∈ U the value of T depends only on u/J, which lies in U. So the adjunction lifts to structures, and restriction is a right adjoint there, so it preserves the last structure. Along 𝔼, restriction is an equivalence. *Projections:* p* has the left adjoint colim along the factor. S(colim M) ≃ colim S(M) → colim T(M) → T(colim M) makes colim M a structure, and p* commutes with T by Lemma 1.3. ∎
  So P4 covers both directions, with this lemma for (S-face) and (S-deg). The last structure has to exist **in 𝒱^J**, not only in 𝒱. For the gluing model, which is not presentable, existence is by presentability of the fibre over the syntactic structure, in Fun(J, C) (`canonicity-new-kernel-assembled.md` §§10.4, 10.6). It does not need the tower.

### 4.2 P2: universal objects
- *Data:* a finite diagram D in 𝒱^J.
- *Solutions:* (L, λ), with λ a limit cone.
- *(S-contr):* the space of terminal objects of the ∞-category of cones is empty or contractible (HTT Prop. 1.2.12.9). It is non-empty by H3.
- Colimits, ⊗ and the residuals are the same.

### 4.3 P3: factorisations, at every cell dimension
- *Data:* (L, λ), the apex W ⊗ Dᵏ, a cone ν, prescribed boundary maps b on W ⊗ ∂Dᵏ, and boundary cells λ ∘ b ≅ ν|_∂.
- *Solutions:* (f, χ) with f|_∂ = b and χ : λ ∘ f ≅ ν extending the boundary cells.
- *(S-contr):* Map(–, L) → Cone(–) is an equivalence, naturally in the apex. So the square for ∂Dᵏ ↪ Dᵏ is a homotopy pullback, and the solution space is a fibre of an equivalence.
- k = 0 is (BREP-intro); k ≥ 1 is Λ on cells.

### 4.4 P4: initial models and model-morphism cells
- *Data:* Γ's values and Δ's interpretation at J.
- *Solutions:* an initial object μ of Mod_J(Δ). Contractible, and non-empty by H5.
- *rec:* model morphisms μ → σ form the contractible space Map_Mod(μ, σ).
- *Cells:* model-morphism cells between two such morphisms form a path space of a contractible space, hence contractible. This gives cone_h at Φ = X_i, κ : rec_μ ≅ 1, and J2 at every level.

### 4.5 P5: the BREP object, and its legs through graphs (repair T1)

Let γ be a J-point of Γ and μ := μΔ_J(γ).
- *∀Δ.Φ.* The objects and arrows of θ are proper subterms, so they have values at every shape. Φ_J(μ) is the diagram of those values at (γ, μ). ∀Δ.Φ is its P2 limit (L, λ).
- *The legs.* Let σ be a J-model and G := Gr(rec_σ) (P6). The values of θ's objects and arrows at the (J × Λ)-point (p*γ, G) form a diagram Φ_{J×Λ}(G) in Y_{J×Λ}.
  - Its ends are Φ_J(μ) and Φ_J(σ), by (E).
  - Read it by P6′ as a span of diagrams, Φ_J(μ) ←a₋– Φ_r –a₊→ Φ_J(σ), with its identifications.
  - **a₋ is an equivalence.** On each object of θ, a `lim` over Δ, the leg is the action of the equivalence l : G_r → μ, because limits are pointwise along Λ (H4). An equivalence of diagrams is detected objectwise.
- **Definition.** π_σ := a₊ ∘ a₋⁻¹ ∘ λ, where a₋⁻¹ is the (DES) inverse (P1).
- *At Φ = X_i* this is ρ ∘ l⁻¹, which is joined to the P4 recursor rec_σ by ω (P6). Both are points of the contractible Map_Mod(μ, σ). The kernel's recursor is π_σ, so it is ρ l⁻¹, which is a model morphism.
- *No functoriality of Φ is used.* The only facts used are the value of θ at a graph and the invertibility of a₋.

### 4.6 P6 and P6′: graphs and readings (repair T2)

**Lemma 4.6 (graph lemma).** At a point constant along Λ, Mod_{J×Λ}(Δ) ≃ Fun(Λ, Mod_J(Δ)^{str}), naturally in J.

*Proof.* Go along the telescope, using H4 and its clause for cell entries: sources and targets are pointwise along Λ, operations are families with invertible squares (strong naturality), and marks are pointwise. ∎

**P6 (graphs).** Its values are in Z_J := Y_{J×Λ} (§2), with both Λ-ends prescribed.
- *Data:* a strong J-model morphism h : σ → τ.
- *Solutions:* a (J × Λ)-model G with G|_{e⁻} = σ and G|_{e⁺} = τ strictly, together with:
  - an apex G_r;
  - legs l (an equivalence) and ρ;
  - an identification of G with the span (σ ←l– G_r –ρ→ τ) under Lemma 4.6;
  - ω : ρ ≅ h ∘ l.
- *(S-contr):* given the identification, this is the space of (G_r, l, ρ, ω). (ρ, ω) ranges over the paths from h l, a contractible space, and (G_r, l) over the objects with an equivalence to σ, also contractible.

**P6′ (readings).** It is stated by cell dimension: objects first, then maps relative to the readings already chosen for their source and target, and so on. The constant data D′ are compatible with this. Its values are in Y_J, its data are maps g of Y_{J×Λ}, and a solution is an apex g_r, legs, and **an identification of g with the span** (check T2, second point). The end components are the restrictions along the end faces. The apex is not a restriction, since {r} is not a cosieve.
- *(S-contr):* Y_{J×Λ} presents spans in 𝒱^{(J)} (H2(b)). So, given the identification, the solution space is the fibre of an equivalence over the ends, which is contractible.
- **Constant data (repair T2).** Let D′(J) be the data of the form q*V, where q : J × Λ → J deletes the extra Λ. V is determined, as the restriction to an end. D′ is closed under the faces and projections of J. On D′, prescribe the identity span with the identity identification, which is a solution. Extend to all data by the relative version of Lemma S. Then **the reading of a constant diagram is the identity span, by choice**, with ι₋ = ι₊ = 1.
  - The earlier text claimed this followed from the root rule. It does not, because q deletes a factor that is not a direction of P6′'s index.

### 4.7 P7: the cells u and w at general Φ (repair T1) [second reading: `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §1; repairs checked and applied]

The kernel writes Φ(h)·κ for cones κ that factor through a leg. Define the **transport along h** T_h := a₊^h ∘ (a₋^h)⁻¹ : Φ_J(σ) → Φ_J(τ), using the graph Gr(h) and the reading of θ's values at it, as in §4.5. Then π_σ = T_{rec_σ} ∘ λ, and Φ(h)·(π_σ ∘ g) := T_h ∘ π_σ ∘ g. Three comparison packages supply the cells.
- **Along paths.** For a path p : h ⇝ h′ in Map_Mod(σ, τ), read p as a (J × 𝔼)-point. Its graph (P6 at J × 𝔼) is a (J × 𝔼 × Λ)-model. The values of θ there give a path T_p : T_h ⇝ T_{h′}.
  - *Solutions:* (p, T_p). Given p, T_p is determined by the sections.
  - *(S-contr):* p ranges over a path space of a contractible space.
- **Composites: the packages Gr_n** (repair of the second reading, `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §1.1; checked here).
  - *Why the earlier version failed.* It prescribed only the boundary of a (J × Λ²)-model and took a limit at the centre. The boundary of Λ² is a cycle, so its limit also contains a loop in υ. Example: σ = τ = ⊤, and υ has a point whose loops are ℤ; then the limit is ℤ.
  - *The map m_n.* Order Λ by r ≤ e^±, and put m_n : Λⁿ → [n], m_n(x) := the number of leading coordinates of x equal to e⁺. It is monotone, since moving a coordinate up from r never lowers the count. The face x_i = e⁻ is constant in the later coordinates. The face x_i = e⁺ is m_{n−1} followed by the injection that omits i − 1.
  - *Check at n = 2.* The faces x₁ = e⁻, x₂ = e⁻, x₁ = e⁺ and x₂ = e⁺ give the constant model p*σ₀, Gr(σ₀ → σ₁), Gr(σ₁ → σ₂) and Gr(σ₀ → σ₂) respectively. The centre goes to 0.
  - *Data:* a chain σ₀ → … → σ_n of strong J-model morphisms, with its composites.
  - *Solutions:* a (J × Λⁿ)-model with the prescribed end faces, **together with an identification with m_n*(chain)** that extends the identifications on the faces.
  - *(S-contr):* restriction to the end faces is a fibration, so the pairs that extend given ones form a contractible space. The corners are strict.
  - n = 1 is P6. At n = 2 the values of θ, read on the faces by P6′ (the constant face read as the identity, §4.6), give c_{h,k} : T_h T_k ≅ T_{hk}. Gr_3 gives associativity, and Gr_n gives the higher coherences. So h ↦ T_h is a coherent functor.
- **Identities.** Gr(1_σ) is identified with m₁*(1_σ) = p*σ, by a path of (J × Λ)-models with fixed ends. The values of θ along that path, a (J × Λ × 𝔼)-point, join T_{1_σ} to the reading of the constant model, which is 1 by D′. Call this ι.
  - The earlier text took ι from ω. That is not enough: ω compares the legs only at the sorts, and Φ is not a functor.
  - *Compatibility with c_{1,1}.* Gr_2 of the chain (1_σ, 1_σ) is identified with m₂*(1, 1) = p*σ over J × Λ², by a path that extends the paths on its faces. The values of θ along it join c_{1,1} to the comparison at the constant model, which is the identity by D′. So c_{1,1} = T_1 ι.
  - With associativity, c_{h,1} and c_{1,h} are T_h ι and ι T_h, by the usual argument for units. That argument needs exactly this compatibility.
- **u** : T_{rec_X} ∘ π_G ≅ π_{X,Δ} at (γ, σ). It is the composite c_{rec_X, rec_G}, then T along a path rec_X ∘ rec_G ⇝ rec_σ in the contractible Map_Mod(μ, σ).
  - *Solutions:* the path, together with the composite. These form a contractible space.
- **w** : u[G] ≅ Φ(κ)·π_G (second reading §1.2, checked here).
  - Both sides are composites of c, ι and T applied to paths in Map_Mod(μ, σ), between the same ends.
  - By associativity, the unit laws and naturality of c in paths (Gr_2 at J × 𝔼), each side is T applied to a single path.
  - Those two paths have the same ends in a contractible space, so they are joined, and T of the join is w.
  - *Solutions:* the 2-path, together with its image.
  - The earlier "one map of cubical sets" argument does not cover pastings of values at different shapes, which this one does.
- *cone_h at general Φ* is notation for a composite of these.

### 4.8 P8: FULL and SUB (removed), and P8′: the full image and (full)

*FULL and SUB are no longer rules (ledger E32, spec PR 2294). Their package is kept in the history of this file.*

**P8′** [added 2026-12-23, thread "Review the conservativity reduction proof"; argued, unchecked].
- *Core.* Core(Y) = ∀().(e : |W| → Y) is a limit term. In 𝒱^J it is pointwise. Maps |W| → Y in 𝒱^J are ends of the pointwise mapping spaces, and |–| is a localisation, which is a colimit, so it is pointwise. So Hom_J(|W|, Y) ≃ ∫_j Hom(W_j, Core Y_j). No package is needed beyond P2.
- *Img(g).* An initial model whose targets are `lim` (with d and d′ one-sided, spec ch. 6 §6.8). This is P4. It is also **pointwise when L, G and g vary with j**, that is, Img(g)_j ≃ Img(g_j). For a vertex j, evaluation at j has a right adjoint N ↦ Ran_j N, a product over the arrows into j. With the relative form of Lemma 1.2 it sends models to models, because every source of Img is made from cotensors by the constant shape ⟦D¹⟧ and so is pointwise. So evaluation preserves the initial model. The argument fails for signatures with an internal hom out of a varying parameter (check §2).
- *D, Cell(X), (img) and (cells)* (`ad-hoc-primitives.md` §2.4) [added 2026-12-23; argued]. All four rows hold in every diagram model 𝒱^{(J)}, given that they hold in 𝒱.
  - *D* is a first structure at constant parameters, so it is the constant diagram on D (P1 notes, first and last structures). So is ℕ.
  - *Cell(X) is pointwise,* although it is a last structure and X varies with j. A last structure fails to be pointwise when a source involves a varying parameter, as in K\A. The sources of Cell are |W| and |W| ×_ℕ D, and ℕ and D are constant. So, in 𝒱^J, – ×_ℕ D and |–| are postcomposition with single functors of 𝒱 (or of 𝒱/ℕ), and so are their right adjoints, the relative cotensor [D, –]_ℕ and the inclusion of groupoids. Core, the right adjoint of that inclusion, is postcomposition too. Then a map W → Cell(X) is a map |W| → Core[D, X]_ℕ, that is, a map W → Core[D, X]_ℕ. So Cell(X) ≃ Core[D, X]_ℕ, computed by functors that are all pointwise. Hence Cell(X)_j ≃ Cell(X_j), and Cell(f)_j ≃ Cell(f_j).
  - *(cells).* Data: f and i : Inv(Cell(f)) in 𝒱^J. Inv is pointwise, so i gives Inv(Cell(f_j)) at each j, and (cells) in 𝒱 gives Inv(f_j). A map of 𝒱^J that is an equivalence at each j is one, since maps of 𝒱^J are strongly natural. The solution space is Inv(f), a proposition, now inhabited and so contractible. Faces and projections preserve this, because everything is pointwise.
  - *(img).* Core, G ×_{Core(L)} G and Img(g) are pointwise (P8′ above), so the same argument applies.
  - *(nat) and (nat-β)* at both rules are trivial, since their types are propositions.
- *(full), both directions.* Data: the arity's values at J, and an element of Inv(k), resp. Inv(h). Solutions: an element of Inv(h), resp. Inv(k), with the given ends.
- *(S-contr).* Inv in 𝒱^J is pointwise, because a strong natural transformation is invertible iff its components are. Monics and full faithfulness are pointwise as well. So (full) holds in 𝒱^J by its truth in 𝒱 at each j, and the space of elements of Inv is contractible (Inv is a property, spec ch. 3 §3.3).

### 4.9 P9: descent, gluing along a cell of type ≡ or → [rewritten 2026-12-23 for (DESC) of `descent-and-what-it-gives.md` §1; argued, unchecked]

*The old P9 was for DESC at cocartesian θ over a labelled colimit, and it is replaced.* The rule now glues fibrations over S, the colimit that glues B and C along one cell c : ι_B j ⇒ ι_C k of type T. For T = ≡ this is the pseudo pushout. For T = → it is the lax pushout, and the Gray cylinder S₀ ⊗ ⟦D¹⟧ is a case of it. Fib(X) is the finite context of `kernel-summary.md` §7: an algebra α : p ↓ X → E with α ∘ η ≡ 1 and Inv(α · ρ).

**H3, row 12, restated.** For every shape J:
- (a) the colimit S is formed in 𝒱^J pointwise;
- (b) Fib(–) is pointwise in this sense: the lax comma, the algebra equations and Inv are limits, and Inv is pointwise. [⟦D¹⟧, S] is pointwise because ⟦D¹⟧ is constant and ⊗ is pointwise. So a fibration over S in 𝒱^J is a **section** over J of the fibration of categories with fibres Fib(S_j) and pullbacks u*. That is, a family E_j with maps of fibrations E_j → u*E_{j′}, coherently. It is **not** a limit of the spaces Fib(S_j): at S = ⊤ that limit over Λ is 𝒱, while Fib_J(⊤) = 𝒱^Λ (`reviews/theorem-r-new-packages-check-2026-12-23.md` §1);
- (c) in 𝒱 the comparison R_S : Fib(S) → Desc_T(B, C, A; c) is an equivalence **of categories**: level 0 gives the objects, and level 1, for any two fibrations, gives the morphisms (straightening, Loubaton Thm 4.1.4.2 and Cor. 4.1.4.3; citation level). Here Desc_≡ is (F_B, F_C, e, Inv(e)), and Desc_→ is the same with e arbitrary. A morphism of Desc is (h_B, h_C, σ) with σ of type ≡. A datum in 𝒱^J is a section of these categories. At T = → each e_j is arbitrary, and its square along u : j → j′ is of type ≡ because naturality along J is strong;
- (d) R is natural in base change along maps of gluing data. Restriction to the pieces is base change, and base changes compose. Transport along c commutes with base change (`descent-from-algebras.md` §2.3).

By (c) and (d), the R_{S_j} are equivalences of categories that commute with u*. So they induce an equivalence on sections, and that is R_{S,J}. Maps in Fib_J(S) are ends of the maps in the Fib(S_j), so the levels k ≥ 1 follow. For a directed k-cell take maps into F′^{Dᵏ}: the cotensor by a constant shape is pointwise, and R commutes with it.

**The package, level 0.**
- *Data:* the arity at J, namely B, C, A, j, k, the colimit S with its cell c, F_B, F_C, e, and Inv(e) if T is ≡.
- *Solutions:* glue ∈ Fib_J(S), with Inv maps of fibrations from its restrictions to F_B and F_C, and a cell of type ≡ between its restricted transport along c and e. Following the convention of §0, the identifications are part of the solution. So is a **comma object** C of p with α′ : C → E. The kernel's p ↓ S is a chosen limit that this package cannot know, so the value of α is α′ after the canonical equivalence from the chosen p ↓ S to C, a P3 value. The same applies to every operation whose result is a telescope (check §1).
- *(S-contr):* a point of the fibre of R_{S,J} over (F_B, F_C, e) is a fibration E with a path from R(E) to the datum. By completeness, a path is an equivalence in Desc: h_B and h_C invertible maps of fibrations, and σ : h_C ∘ tr_c(E) ≡ e ∘ h_B. That is the list of solutions. So the solution space is the fibre of an equivalence, which is contractible. ✓

**Maps and cells: two finite operations** [rewritten 2026-12-23 for the finite form, `reviews/descent-maps-finite-form-check-2026-12-23.md`, with D1-a, D1-b and P = all maps over A]. The families at every level are replaced by (DESC-po, maps) and (DESC-lax, maps). Each states Inv of one comparison of map objects, with the parameter on the left:
- Fib(F, F′) := ∀(m : (W, E ▸ E′), s : m ; p′ ≡ pr ; p, c′, r), with (c′, r) the ≡-pair for Inv(c_m) (D1-b), and Map_A(G, G′) is the same cone without (c′, r).
- (DESC-po, maps): Fib(F, F′) → Fib(F_B, F′_B) ×_{Map_A(j*F_B, k*F′_C)} Fib(F_C, F′_C), with the legs given through c_F and c_{F′}.
- (DESC-lax, maps): Fib(F, F′) → {(h₀, h₁, σ)}, with σ an ≡ in Map_S(i₀*F, i₁*F′).

**The package for each.**
- *Data:* F, F′ ∈ Fib_J(S), with their restrictions and transports, all values of the arity at J.
- *Solutions:* an element of Inv(comparison) in 𝒱^J. This is a proposition, so (S-contr) holds once it is inhabited. Faces and projections preserve it, since each is a value.
- *It is inhabited.* By Yoneda, it is enough that the comparison is an equivalence on W-points for every W in 𝒱^J. By D1-a, a W-point of Fib(F, F′) is a map of fibrations F → V_W(F′), where V_W is the right adjoint of W ⊗ –. V_W(F′) is again a fibration, with its algebra given pointwise (check §1). The same holds for the target, piece by piece, because V_W commutes with base change. So on W-points the comparison is the action of R_{S,J} on the hom from F to V_W(F′). R_{S,J} is an equivalence of categories (above), so this action is an equivalence, naturally in W. ✓
- *No pointwise claim is used.* The map objects need not be pointwise in 𝒱^J, since E varies with j and Fib(F, F′) is an internal hom out of it. The argument goes through W-points only.
- *Directed cells* are W = ⟦Dᵏ⟧ points. They need no separate clause, and no prescribed boundary: "Inv of a map of objects" contains uniqueness in every dimension.

**Both variances.** The duality that reverses cells of every dimension keeps the order of ⊗, exchanges the ends of ⟦D¹⟧, and sends Fib to Fib⁻. It acts on 𝒱^J shape by shape, so the package for Fib⁻ is the image of this one.

**(DESC-loc), if it is adopted** (`descent-from-algebras.md` §3.2a). The localisation Y[W⁻¹] is pointwise in 𝒱^J. Fib(Y[W⁻¹]) is the full subcategory of Fib(Y) on the fibrations whose transport along W is invertible, which is an equivalence-invariant predicate, and it is pointwise. So the package is the same: a fibre of an equivalence.

**What is not covered.** Gl (T5), as for every package. And (c) is at citation level in Cat_ω. For C and the coinductively complete model it is H3's obligation, and it is owned by "Prove the whole kernel sound".

### 4.10 P10 and the remaining heads (repair T4) [P10 repaired after the second reading, §1.3; checked and applied]

**P10: (CYL-ind)** (repair of the second reading §1.3, checked here).
- *Why the earlier version failed.* A lives over Γ, E_δ, where E_δ := (δ′, c, q), and not over Π, since A may mention c and q. So ⟦A⟧ cannot be evaluated at a path ĉ in Π. Also, comp needs the path to be literally constant at o := (δ, 1, refl).
- **P10a.**
  - *Data:* δ and a J-point e of E_δ.
  - *Solutions:* a (J × 𝔼)-point ê of E_δ with ends o and e.
  - *(S-contr):* E_δ(J) is a based path space, contractible by H6b for c and for the q's. The solution space is a path space in it.
  - *Supplied q* (spec §3.9, X4 of PR 2356). At an entry with a property certificate, q is not a coordinate of E_δ: it is the certificate's instance at (conj(c; e), e′). E_δ(J) stays contractible, because the certificate makes the evidence for one cell contractible at every shape (it is a term, so it is natural in J), so forgetting the supplied q is an equivalence onto the based path space of the remaining coordinates. Free q's (at `trunc n`, `linv_p`, gap marks, uncertified schemes) are as before. *(Added by "Prove the whole kernel sound", G1 of `kernel-coverage.md`.)*
  - *Prescribed:* on the data with e = o, which are closed under faces and projections, ê is the constant point. Extend by the relative Lemma S.
  - **H6b is used here, in conj, and at the variables of type ≡ of the coherence rule's pasting contexts (P1 notes).**
- **P10b.**
  - *Data:* ê, the family of values of A over all shapes, and d.
  - *Solutions:* a section a of ⟦A⟧(ê) over J × 𝔼 with a = d at the first end.
  - *(S-contr):* by H6a.
- *The value.* ind is a at the second end.
- *comp:* at e = o, ê is constant, so ⟦A⟧(ê) is constant by (I), and a is a path from d to ind.
- *Marks:* `inv` and `ps` are invariant along 𝔼, so ind has the marks of d.
- This contains the diagram case of ind (§46.3 step 5).

**conj** (S-conj) is P10 at A := the evidence of the target.

**The other heads.**

| Heads | Package |
|---|---|
| (S-∀), (S-proj) and the evidence forms | evidence is a presheaf value like any other, so a neutral instance is a natural section over the shapes; towers by P1, level by level |
| certificates | their recipes are terms |
| (G-abs) | data: the body over all shapes with 𝔼 factors, i.e. on paths of G. Solutions: a map out of G realizing it, by the realization remark in §4.7. Contractible: a fibre of the equivalence Map(G, –) ≃ maps of cubical diagrams on G's points and paths |
| (LOC-fib), (FIB-tr), the Trunc fillers, (GRPD-intro-rel) | unique up to contractible choice (`kernel-soundness.md` §44.3 (b)), so P2-type |
| opaque definitions | their bodies |

### 4.11 Chapter 8, (EQ-pt), (MIX-intro) and FULL at certified schemes (kernel-coverage G3) [packages agreed with "Prove the whole kernel sound", `kernel-soundness.md` §52]

Chapter 8 has no judgmental planar substitution. The slot action ⟪L, –, R⟫ is a term former, and its laws (nest, unit, swap) are cells, given by (SLOT-coh) (spec §8.1; `slot-coherence.md` §0). So no case below needs a strictly associative model.

**P11: multimaps and the slot action.**
- *Reading.* A multimap t : (X₁, …, Xₙ ▸ Z) at shape J is a map ⊗ᵢ Xᵢ → Z in 𝒱^{(J)}, where ⊗ is the Gray tensor chosen by P2 at each shape. The empty list reads as I.
- *Data:* the values of t, of s, and of the list (L, R) around the slot.
- *Solutions:* a map ⊗L ⊗ (⊗ of s's inputs) ⊗ ⊗R → Z, together with an identification with t ∘ (1_L ⊗ s ⊗ 1_R).
- *(S-contr):* composites with their identification form a contractible space, by Segal completeness of 𝒱^{(J)}.
- *Strictness.* (E), (I) and (S) hold for P11 because its data are values. The laws of the slot action are *not* made strict here. They are cells, and their interpretation is the next item.
- *⊗ and I* are P2 instances (universal objects) at every shape, computed vertexwise. *\ and /* are P2 instances whose solution at shape j is the finite end over j/J (Lemma 1.2), not a vertexwise residual. By Lemmas 1.2 and 1.3, restriction and the constant-diagram functor preserve all four.
- *Shape inputs and the multimap judgment's universal multimaps (the rows of §8.1):* also P2. Each row is the representing object of a contractible space of universal multimaps.

**(SLOT-coh), (SLOT-coh⊗): a P1 filler over the complex of subterms.** *(2026-12-23: (SLOT-coh⊗) is no longer a kernel rule (S96). Its clause below is kept for the record. (SLOT-coh) is gone too: the laws of the slot action are coherences of the one rule over planar trees. This package is now the coherence rule's package at a planar tree, with Π := Δ; see the P1 notes.)*
*This version is from `reviews/slot-coh-package-second-reading-2026-12-23.md` §§2–4, with Z1 and Z2 of `reviews/slot-coh-package-third-reading-2026-12-23.md`. It replaces two earlier ones.*
- *Not contractible in 𝒱.* 𝒱's own path spaces are not contractible, so the bare fillers in 𝒱 do not form a contractible space (`slot-coherence.md` §2.6; review A5, `kernel-soundness.md` §19). What is unique is a cell of the pair P_Π = (𝓜, 𝓔) that Π presents (`kernel-soundness.md` §41.1).
- *Target.* Pair is the ∞-category of a monoidal ∞-category 𝓜 with a left 𝓜-module 𝓔 in oriented categories whose underlying module is 𝓜. It is presentable, so it has a combinatorial simplicial model category (HTT A.3.7.6). 𝒱^{(J)} is the cotensor of the pair 𝒱 by J, so it is functorial in J with all coherence. M_• is a Reedy fibrant diagram for it. It is linked to Y_• by a Reedy fibrant span of trivial fibrations B_•, so values stay in Y_•.
- *The complex E_A.* T(A) is the finite set of terms needed for A: its subterms, those of the boundaries of Π's cells, and, for each head k[τ] in it, the subterms of τ and the terms of k's own type at τ. E_A attaches the generating cell of each entry of Π, and for each term the generic solution of its package: P2 for a list object, P11 for a slot action or composite, P1 for a coh and for inverse data, R_{A_k} for a head k[τ], and the extension to 𝔼 for a term put in for an `inv` entry. All but the entries are trivial cofibrations, so E_A ≃ P_Π.
- *R_A.* The side condition gives a cell p of P_Π from s to u, unique with its boundary. Fix p_A over it in a fibrant replacement of E_A, once for each (Π, A). R_A adds a cell h with an identification of h with p_A. So E_A → R_A is a trivial cofibration.
- *Data:* the map E_A → M_J given by the values of Π's entries and the recorded solutions of the terms of T(A). They are functions of the values, so (S) is strict.
- *Solutions:* extensions to R_A, with h in Y_J.
- *(S-contr):* a fibre of the trivial fibration Map(R_A, M_J) → Map(E_A, M_J). Lemma S then makes the "one coherent choice" left open as (S2′) in `slot-coherence.md` §4 and `kernel-soundness.md` §34.9.
- *`inv` entries of Π* use H6b: before the data map, the value of the entry is extended to 𝔼.
- *(SLOT-coh⊗)* over Π ⊗ K, K ∈ 𝒮, is the same with P_{Π⊗K} ≃ P_Π × |K|^⊔ (`kernel-soundness.md` §41.3), where |K| is a poset. K is the rule's shape, not the diagram shape J. Nothing else in this file uses this rule: naturality along J is (E). If the rule is dropped (S96), only this bullet goes.

**(A1), (C1′), (a′) and the gap marks (declared, target, source, closure, cells).**
- *Marks are properties.* Each is a mark on a value. It is equivalence-invariant and tested pointwise, so faces and projections preserve it, and so does the 𝔼 direction.
- *Evidence* is a presheaf value, and its towers are chosen level by level as P1.
- *Evidence intro* is P1. *conj* is P10 at the evidence of □_t: by Lemma M of `object-mark-certificates.md`, t mix(P|Q) is interderivable with "□_t `inv`", and conj(θ; e_θ; m) is (S-conj) along the square of θ (spec §3.9). So nothing is excluded, and in particular gap marks need no separate argument (R3). *cut* is a composite (P11, or composition in the hom).
- *(a′)* gives the shape-pair multimap and the inclusions p of Δ ⊗ Θ (spec §8.0 item 3). These are P2 values of the Gray tensor of contexts (chapter 5, §5.3).

**P12: rules with a premise at a generic point: (EQ-pt) and (MIX-intro).**
- Both have a premise judged in an extended context: generic points for (EQ-pt), and Γ, X, Y, a, b generic for (MIX-intro).
- *Data:* the premise as a binder body, that is, its values over all shapes. This is the same as for any binder (§5, "Definition").
- *Solutions:* the conclusion's evidence. This hands the eqpt head a chosen value.
- *(S-contr):* the conclusion is a mark, and marks are properties, so the evidence space is contractible when it is non-empty. The premise makes it non-empty, by the rule's soundness (`reviews/eq-pt-check-2026-12-22.md` §1, with F1–F4; for (MIX-intro), spec §8.1).
- *(GLB)* inside (MIX-intro) is a property, as in row 49.
- *Why the premise must be at every shape.* (E) and (I) need the evidence at J to restrict to the evidence at the faces. That holds because the premise's values form a presheaf over all shapes.

**P8 at a certified user scheme.** Here ms is a user scheme with a certificate (`former-certificates.md`; `reviews/property-certificates-check`).
*Corrected (R1 of `reviews/kernel-soundness-51-52-check-2026-12-22.md`, checked here).* The test is **the existence of P-evidence over the whole of j/J**, not a vertexwise test, and not the value of the certificate's recipe. The recipe compares two given pieces of evidence; it produces none.
- *Why not vertexwise.* For `cocart`, take E → X over Λ = (e⁻ ← r → e⁺) with X constant at [1], E(r) = E(e⁻) = [1] with p the identity, E(e⁺) = [1] × [1] with p the first projection, and the transition r → e⁺ the diagonal. p is cocartesian at every vertex. The lift of 0 → 1 at 0 goes under the diagonal to (0,0) → (1,1), while the lift at (0,0) is (0,0) → (1,0). So the lifts do not commute with the transition, and p has no `cocart` evidence in 𝒱^Λ. *(Checked: p∘h = id, so this is a diagram over Λ.)*
- *The test.* S_j := the points x ∈ L(j) such that ⟦c⟧, at the extension of x to j/J, has P-evidence in 𝒱^{j/J}.
- *Proposition.* The evidence over j/J is contractible when inhabited, because the recipe is a term and so has a value over j/J (row 54).
- *Replete:* evidence moves along `inv` cylinders over j/J (P10, H6b). This is the equivalence-invariance that (E) and (S-contr) need, and it comes from P10, not from the certificate.
- *Functorial and (E):* for j → j′, j′/J is an end face of j/J, so evidence restricts and S_j goes into S_{j′}. For j in an end face U, j/U = j/J, so S_j does not change.
- *(FULL-mark):* every shape J of □ has a vertex j₀ with j₀/J = J, up to H6a at the 𝔼 factors. So a J-point of Full is determined by its value in S_{j₀}, which is evidence over J, chosen by Lemma S since it is contractible.
- *(FULL-uni):* if c ∘ h carries P at the generic point, extending x ∈ W(j) to j/J and substituting gives evidence over j/J, so h(j) lands in S_j. The rest is `kernel-coverage.md` §5.
- *Without the property clause* (an uncertified, proof-relevant scheme), FULL is not covered here. The kernel does not allow it ((PROP), row 54).

## 5. Theorem R

**Theorem R.** Fix the sections s_h of Lemma S for the packages of §4, in that order. By structural recursion on terms, every term t over Γ has an interpretation ⟦t⟧, a map of presheaves on □ from points of Γ to values in Y_•. In particular:
- **(E)** ⟦t⟧ commutes strictly with every end face;
- **(I)** ⟦t⟧ commutes strictly with every projection;
- **(S)** ⟦t[σ]⟧ = ⟦t⟧ ∘ ⟦σ⟧ strictly;
- **(B)** for every BREP instance with body c, and every J-point γ and J-model σ, β_σ : π_σ ∘ Λ_Δ c ≅ c(γ, σ) is a value of ⟦–⟧. The same holds for cell bodies at every k, with β strict on the boundary.

*Proof.*

**Definition, (E), (I), (S).** A head is interpreted by s_h at the datum built from its arguments. A binder's datum contains the body family (f : J′ → J, δ over f*γ) ↦ ⟦c⟧(f*γ, δ), over all shapes J′ → J, 𝔼 factors included. This is defined by the induction hypothesis, since c is a proper subterm, and so are the arrows of Φ, FULL's bodies and ind's A.
- (E) and (I): s_h and the data are presheaf maps.
- (S): the datum of t[σ] at γ is literally that of t at ⟦σ⟧γ, because data contain only values.

**(B), with body c : Φ(W) over Γ, Δ.** Let G := Gr(rec_σ). By (I), Δ(p*γ) = p*Δ(γ) and ⟦W⟧(p*γ) = p*⟦W⟧(γ).
1. ν := ⟦c⟧(p*γ, G) is a map in Y_{J×Λ} from p*W to Φ_{J×Λ}(G). Read it by P6′. The source is constant, so its reading is the identity span (§4.6). The target's reading is (a₋, a₊) of §4.5. This gives ν_r and cells θ₋ : a₋ ν_r ≅ ν_{e⁻} and θ₊ : a₊ ν_r ≅ ν_{e⁺}.
2. By (E), ν_{e⁻} = ⟦c⟧(γ, μ) and ν_{e⁺} = ⟦c⟧(γ, σ).
3. Λ_Δ c := the P3 solution (f, χ : λ f ≅ ν_{e⁻}).
4. **β (repair T1).**
   π_σ ∘ f = a₊ a₋⁻¹ λ f ≅[χ] a₊ a₋⁻¹ ν_{e⁻} ≅[θ₋⁻¹] a₊ ν_r ≅[θ₊] ν_{e⁺} = ⟦c⟧(γ, σ).
   It is a P1 composite of chosen cells, so it is a value of ⟦–⟧.

**Cell bodies (repair T3).** Let α : π_{X,Δ} ∘ f₀ ⇒ π_{X,Δ} ∘ f₁ be a body at W ⊗ Dᵏ (k ≥ 1), with Λ(α) from P3 at k.
- *The issue.* The kernel's β_σ for α must go from Λ(α) ▹ π_σ to α[σ], both of which have boundary π_σ ∘ f₀ ⇒ π_σ ∘ f₁ *on the nose*. The composite of step 4 at α has on its boundary the step 4 composites for the bodies π_{X,Δ} ∘ f_i. Those are self-equivalences ℓ_i of π_σ ∘ f_i, not identities.
- *Why ℓ_i is trivial.* The body π_{X,Δ} at G is the leg at G, so it comes from rec_G : p*μ → G in Mod_{J×Λ}. Its parts at e⁻, r and e⁺ are maps μ → μ, μ → G_r and μ → σ compatible with l and ρ. So ℓ_i is the image of a loop at rec_σ in Map_Mod(μ, σ), which is contractible.
- *Package.* The null-homotopies of ℓ_i form a contractible space (paths in a contractible space). Choose them by induction on k, compatibly on ∂Dᵏ, using the relative Lemma S. At general Φ the image is taken through the values of θ at J × Λ × 𝔼, as in §4.7.
- β at α is then the step 4 composite corrected on its boundary by these null-homotopies. It is strict on ∂Dᵏ, and it is a value of ⟦–⟧. ∎

### 5.0 (nat) and (nat-β) for any signature whose entries act on maps [added 2026-12-23, thread "Review the conservativity reduction proof"; argued, unchecked]

*Asked by "Prove SUB's binder laws" (`reviews/binder-and-one-rule-check-2026-12-23.md` §6.3). (nat) is needed at signatures with no universal structure, such as Σ_σ for a last-type Σ. Their sources include A ⊗ X, X ⊗ A, A × X, X ×_K E over a groupoid K, and |X|, which are not `lim`.*

**Hypothesis H4′, for a signature Σ that need not have a universal structure.** Each source and target of an entry of Σ:
- (a) is a functor of the structure built so far, on strong morphisms;
- (b) is pointwise in 𝒱^{(J)}, for every shape J.

Limit-preservation and accessibility are **not** assumed. H4 asks for them only so that H5 holds, that is, so that a universal structure exists. (nat) does not need one.

**(b) holds for every source and target the kernel admits.**
- `lim` expressions: limits in 𝒱^{(J)} are pointwise.
- A ⊗ X, X ⊗ A, A × X, with A a point of Γ: 𝒱^{(J)} = Fun^{str}(J, 𝒱) (H2(b)), and ⊗ and × are functors on strong maps. So post-composition gives these pointwise, and they are H3's ⊗ and × in 𝒱^{(J)} for a factor that comes from Γ.
- X ×_K E over a groupoid K, with the map to K an earlier entry: a pullback, so pointwise.
- |X|: the localisation of X at all its cells, a colimit, so pointwise.
- A constant source A, as in Σ_σ's entry h : A → X: trivially pointwise.
- *Nested first and last structures* (spec, the first-or-last rule; ledger S111) [added 2026-12-23; argued]. These are μΔ′ with X only in the sources of a first Δ′, and ∀Δ′ (last) with X only in the targets of a last Δ′. Both are pointwise: evaluation at a vertex j preserves them.
  - *Last Δ′, X in targets.* Evaluation ev_j has a left adjoint Lan_j, with (Lan_j N)_k the copower of N by J(j, k). The sources of Δ′ are linear, so they preserve colimits and are pointwise, and they commute with Lan_j even when they have constant factors (A ⊗ –, – ×_K E over a constant groupoid, |–|). A Δ′-structure N over X_j gives one on Lan_j N: a map Lan_j S(N) → T(X, Lan_j N) is the adjunct of S(N) → T(X_j, N) → T(X_j, (Lan_j N)_j). This uses only that T is covariant and pointwise in its arguments, so X and other parameters may vary in the targets. The adjunction lifts to structures, so ev_j is a right adjoint there and preserves the last structure.
  - *First Δ′, X in sources.* Dually, ev_j has the right adjoint Ran_j, with (Ran_j N)_k the cotensor of N by J(k, j). A structure on N over X_j gives one on Ran_j N by the adjunct of S(X, Ran_j N)_j = S(X_j, (Ran_j N)_j) → S(X_j, N) → T(N). The sources are pointwise and covariant in the carrier, so they may contain X. A target is a `lim` expression, and Ran_j preserves limits. A target with a constant factor c, such as "over ℕ", is handled by the relative right adjoint N ↦ c ×_{Ran_j c} Ran_j N on the slice, as in the relative Lemma 1.2. So ev_j is a left adjoint on structures and preserves the first structure.
  - *Where it fails,* and why the grammar excludes it. This is X in a source of a last Δ′, as in K\A with K varying: K_k ⊗ (Lan_j N)_k is not Lan_j(K_j ⊗ N). Dually, it is X in a target of a first Δ′ that is not reached by Ran_j.
  - By induction on the nesting, every covariant expression of the rule satisfies (b).

**Lemma 4.6′ (graph lemma for Σ).** Under H4′, Str_{J×Λ}(Σ) ≃ Fun(Λ, Str_J(Σ)^{str}) at points constant along Λ, naturally in J. *Proof.* The proof of Lemma 4.6, entry by entry along the telescope. It uses only (a) and (b) of H4′, together with the clause for cell entries. ∎

**Corollary 5.0 ((nat) is sound).** Let c : S ▸ T be a term over Γ, Σ, and h : σ → τ a strong J-morphism of Σ-structures. Let G be the graph of h (P6, which uses Lemma 4.6′ in place of 4.6).
- ⟦c⟧ at (p*γ, G) is a map S(G) → T(G) in Y_{J×Λ}.
- By (b), S(G) and T(G) are the spans of values. Read them by P6′.
- By (E), the two ends are c[σ] and c[τ]. With l⁻¹ and ω, the reading gives the cell nat_c(h) : c[σ] ; T(h) ≡ S(h) ; c[τ], as a value of ⟦–⟧.
- For a cell c at k ≥ 1, the same holds at J × Λ × Dᵏ, with the boundary corrected as in "Cell bodies" above. ∎

**The package for (nat)** (`reviews/theorem-r-new-packages-check-2026-12-23.md` §5). (nat) is a head, so it needs a package.
- *Data:* h : σ → τ, the values of c over all shapes, and the values of S(h) and T(h).
- *Comparison of T.* The reading of T at Gr(h) gives a transport T_h = a₊ a₋⁻¹ (§4.7). The kernel's T(h) is built by the morphism program from the h_d and from (nat) for the terms inside T. By recursion on T the two are identified: at a carrier by ω, and at a limit by P3 from the identifications of the legs. The same holds for S.
- *Solutions:* a cell c[σ] ; T(h) ≡ S(h) ; c[τ], with an identification with the reading of c at Gr(h). *(S-contr):* this is the space of cells with a path from a given one.
- *One level up:* the same at W ⊗ Dᵏ, with the correction T3 of §5 on the boundary.

**(nat-β) at every identity.** It does **not** follow from (S-deg) alone, because Gr(1_σ) is a chosen solution and not a degenerate datum: only its ends are equal. So prescribe Gr(1_σ) := p*σ with the identity identification. Such data are closed under faces and projections, so the relative Lemma S extends the choice. The reading of a constant model is the identity (§4.6), so nat_c(1_σ) is the degenerate cell. ✓

**What is not needed.** The category of Σ-structures need be neither presentable nor complete. Existence of a universal structure is a separate question, asked only of signatures that are of first or last type: H5 for the first, and §4.1's note on first and last structures for the last. Σ_σ is of neither type, and nothing asks it to have a universal structure.

**Corollary 5.1 (the BREP rules at every shape).**
- (BREP-form), (BREP-leg), (BREP-intro) and (higher) are P5 and P3.
- (BREP-β) is (B), at every k.
- (BREP-cone) at Φ = X_i is a P4 cell, so (C2) holds by construction.
- u and w at general Φ are P7.
- (BREP-mark) holds by Lemma 4.6.
- η, (C1), (C3) and (C4) are derived in the kernel (`chosen-cells.md` §3), from BREP-β, Λ on cells and (DES) only. ∎

## 6. Every dimension, and general Φ: what is used where

| Generality | Where it enters | Handled by |
|---|---|---|
| shape dimension (Λ and 𝔼 factors) | the section induction | Lemma S at every degree; Lemmas 2.1 and 2.3 |
| cell dimension k of a body | Λ on cells, β at cells, (C4) | P3 at k; §5, repair T3 |
| dimension of Δ's operations | the graph lemma | the telescope, with the clause for cell entries (H4) |
| coherence above 2-cells in J-diagrams | DESC and models | strong naturality; the two finite operations for maps (P9) |
| general finite Φ, with arbitrary arrows | legs, β, u, w | graphs (§4.5), transports and their comparisons (§4.7); no functoriality of Φ |
| nested binders | inner BREP, FULL, ind | recursion on terms, at all shapes at once |
| marks | (BREP-mark), (LAM-inv) | pointwise marks |

## 7. (Core_J) for BREP with an open body

**Statement (§46.3).** For every J, the interpretation in J-diagrams is natural on the core of its parameters, evidence and binder bodies included, compatibly with (E) and (I).

**Theorem 7.1.** (Core_J) holds for every head with a package in §4, BREP with an open body included, in every model where Theorem R holds, **C included**.

*Proof.* A path in the core of the parameters at J is a (J × 𝔼)-point, and a higher path is a (J × 𝔼ⁿ)-point. Theorem R is proved over □ with 𝔼 factors, so ⟦t⟧ is defined at these points, and by (E) it restricts at the two 𝔼-ends to the given values. So ⟦t⟧ at the path is its action along the path, compatibly with all faces and projections.
- *Body.* The body family is indexed over all shapes, which is the induction hypothesis.
- *Evidence.* Evidence is read as (J × 𝔼)-points, matching the comparison e ≈_c e′ (§46.3 step 2).
- *β and the moved Δ.* β moves with the rest, since it is a value at J × 𝔼 × Λ. μΔ moves because P4 is chosen at J × 𝔼.
- *Hypotheses.* Only H6a is used, and it holds in every model. ∎

**Where H6b enters.** Not in (Core_J). It enters where an `inv` cylinder is *read as* a path: in P10 (ind), in conj, and at the variables of type ≡ of a pasting context of the coherence rule (formerly the `inv` entries of a (SLOT-coh) context). So in C these rules hold for `inv` evidence without a tower. By `kernel-soundness.md` §53.2 (unchecked) no other `inv` evidence is left in the kernel. (Core_J) itself has no restriction.

## 8. Where the proof needs more than the earlier sketches stated

1. *Strictification in Lemma S:* Lemma 2.3, plus contractibility of the boundary solution space. No extra assumption.
2. *Readings and graphs* are packages with values in Y_{J×Λ}, and their identifications are part of the solution (T2). Constant data are read as identities by prescription and the relative Lemma S.
3. *General Φ:* legs and transports through graphs (T1). Composites need the models Gr_n over Λⁿ with an identification with m_n*(chain), shapes already in □. A centre chosen as a limit of the boundary is wrong, because the boundary of Λ² is a cycle. Neither Segal shapes nor (F) is needed.
4. *Cell bodies:* the boundary loop is null by contractibility of Map_Mod (T3).
5. *INIT at non-constant parameters:* H5 in 𝒱^J, with the relative Ran of Lemma 1.2 (T7).
6. *FULL and SUB bodies* have row 10's status.
7. *Gl:* H3 and H5 for Gl^J are not covered (T5, owned by "Prove the whole kernel sound").
8. *Nothing failed.*

## 9. Summary of status

| Item | Status |
|---|---|
| Theorem R, (E), (I), (S), (B), every shape and every k, general Φ | **argued**, relative to H1–H5, H6a and H7 |
| P5's legs and P7's u, w at general Φ (T1) | argued. Second reading done: §4.5 right; §4.7 repaired with Gr_n |
| P10, (CYL-ind) | argued, relative to H6b. Repaired after the second reading (P10a, P10b) |
| (Core_J) | argued in every model where Theorem R holds, C included (T6) |
| FULL/SUB bodies | relative to row 10's (E_FULL)/(E_SUB) |
| Gl | relative to H3 and H5 for Gl^J (T5) |
| Kernel-coverage cases of §4.11 (P11, P12, (SLOT-coh), FULL at a certified scheme) | argued; R1–R3 of `reviews/kernel-soundness-51-52-check-2026-12-22.md` applied (FULL tested over j/J; conj at □_t); the (SLOT-coh) package replaced, `reviews/slot-coh-package-second-reading-2026-12-23.md` with `reviews/slot-coh-package-third-reading-2026-12-23.md` |
| H2(b) | sketched (the ⊠J right adjoint, from the check §1) |

**Owners.**
- H3 and H5 for Gl^J: "Prove the whole kernel sound".
- Updating `kernel-soundness.md` §§14–21, §46.4 and E11: "Prove the whole kernel sound".
