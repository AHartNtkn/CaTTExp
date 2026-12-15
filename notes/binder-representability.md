# One universal-construction schema: representability with a binder (ledger S52)

*Thread "Unify INIT, colimits and ⟦Γ⟧ via representability", 2026-12-15. Anthony (2026-12-15): "What now is standing in the way of unifying/simplifying/defining away complexity in the current design?" `simplification-blockers.md` §2 item 1 listed S52: redo the comparison of `unified-engine.md` §5.5 now that S46 has closed, and settle whether one representability schema with a binder can replace INIT, colim and ⟦Γ⟧ as primitives, or whether the limit form is circular because the span translation is derived from INIT.*

*Markers as in the other notes. **[proved here]** a proof written out here. **[sketch]** steps given, not all checked. **[agda]** machine-checked in `src/`. **[recall]** background, not re-checked.*

---

## 0. Answer

**Yes. One schema suffices, and it is not circular.**

1. **The schema (BREP, §1).** It is representability with a bound context: an object ∀Δ.Φ whose maps in, W → ∀Δ.Φ, are the Φ(W)-data definable over a bound model of Δ. It has intro (Λ), legs (π), β, η, and a **cone rule**: the legs are natural along strong model morphisms. With Δ empty it is chapter 6's REP, so it covers lim, homs, cotensors and weighted limits. With Φ = X it is the limit form of INIT, so it covers μΔ, and through U4.1/U4.2 colim := μ(Cocone) and ⟦Γ⟧ := μ(Δ_Γ).
2. **BREP derives INIT with no parametricity (Proposition B.1, [proved here], [agda] 1-truncated).** This is Freyd's argument, done in the syntax of the rules. The generic model's operations are Λ-terms. J1 is β. J2 follows from η, the cone rule and Λ on cells. Nothing uses the span translation, (HR) or SSC, and no parametricity beyond the cone rule.
3. **The cone rule cannot be dropped (Proposition B.2, [sketch]).** Without it, J2 fails in the βη term model of System F. That is the failure of η for Church numerals without parametricity. The cone rule is J2 under another name, and it is the "legs form a cone" part that every limit rule already has.
4. **INIT derives BREP's Φ = X instance only through the span translation (Proposition B.3).** This is spec §9.3's limit form, which needs S46 and SSC.
5. **Circularity: none (§3).** The span translation is used only in the direction INIT ⇒ limit form. In the direction BREP ⇒ INIT it is not used. Over a BREP kernel the translation is still admissible, and its clauses for BREP's own heads use only BREP (several sorts), the derived J1/J2 and the cone rule. They never use the translation (Proposition B.4, [sketch]).
6. **What stays outside (§4).** DESC is not representability and stays independent (F12). There is no copositive dual (final models are unsound in general). Colimits are BREP instances exactly where they are INIT instances today, so S37(e′) still governs colim in uniform L.

So the obstruction that `simplification-blockers.md` §2 item 1 suspected does not exist. The two presentations of the kernel compare as in §5. By the evidence there, BREP is the one schema the kernel states (§6).

## 1. The schema

**Data.** A context Γ, and a **bound part** Δ: a finite context positive in its sorts X₁, …, X_m (spec §9.3, with several sorts and bases), possibly empty. A **cone target** Φ is a finite diagram context Θ with a substitution θ into Γ, Δ, such that every object in θ satisfies the target condition of §9.3 in the X_i: X_i occurs only under X_i, ⊤, Hom_{X_i}(x, y), cotensors and lax cotensors by objects not mentioning X, and finite limits of these. Write Φ(W) := Cone(Θ; W)[θ], the cone context of chapter 5, §5.4, with apex W.

A **model** of Δ is a substitution σ : Δ[A/X]. A **model morphism** is strong, as in §9.3.

```
(BREP-form)   Δ positive,  Φ a cone target over Γ, Δ     ⟹   ∀Δ.Φ : ⋆                      (over Γ)
(BREP-leg)    Γ' ⊢ σ : Δ[A/X]                             ⟹   π_σ : Φ(∀Δ.Φ)[A/X, σ]
(BREP-cone)   Γ' ⊢ h : σ → τ  a strong model morphism     ⟹   an invertible cell  Φ(h)·π_σ ≅ π_τ,
              coherent with composition of model morphisms and with the β cells
(BREP-intro)  Γ, Δ ⊢ c : Φ(W),  W an object over Γ alone  ⟹   Λ_Δ c : W → ∀Δ.Φ
(BREP-β)      Γ' ⊢ σ : Δ[A/X]                             ⟹   an invertible cell  π_σ ∘ Λ_Δ c ≅ c[A/X, σ]
(BREP-η)      f : W → ∀Δ.Φ                                ⟹   an invertible cell  Λ_Δ(π_{X,Δ} ∘ f) ≅ f
(higher)      Λ on cells: W ⊗ Dᵏ in place of W, with fixed boundary (chapter 6's horn form, §6.2);
              the cells above are coherent at every level
(BREP-mark)   for Φ = X_i:  each operation of the generic model (§2) carries its mark of Δ,
              and ∀Δ.X_i carries the object marks of X_i
```
Here π_σ ∘ Λ c means the cone π_σ precomposed with Λ c. Φ(h) is the action of h on cones, which exists because θ is covariant in X. The variable model (X, id_Δ) is a model in context Γ, Δ, so π_{X,Δ} is a leg in that context. W must be an object over Γ alone, with no variable of Δ, as in §9.3's LIM-intro.

**Instances.**
- *Δ empty.* No model varies. BREP-cone is vacuous, the legs are the universal cone, and BREP is REP: ∀().Φ = lim_Θ[θ] with `ucone` as its leg. Chapter 6 is this instance: ⊤, ×, pullbacks, commas, homs, cotensors, lax and weighted limits.
- *Θ = D⁰, θ = X_i.* Then Φ(W) = (W → X_i), and ∀Δ.X_i is the limit form of INIT. §2 shows it is INIT.
- *Both nontrivial.* Semantically ∀Δ.Φ is lim_Θ[θ] evaluated at the initial model μΔ. Example: ∀(X, z, s). Hom_X(z, s z) is the hom of ℕ from 0 to 1. These instances are derivable from the two pure ones through the span translation. Stated as part of one schema they need nothing.

BREP has the shape of a published limit rule (REP: a former, a universal cone, a factorization with β and η cells). The one new feature is the binder, which §9.3 already allows (spec §0.2: no object classifies models, and no universe appears).

## 2. BREP and INIT

### Proposition B.1 (BREP derives INIT) [proved here; agda, 1-truncated]

Let Δ be positive in X, and L := ∀Δ.X. Then INIT-form, INIT-J1 and INIT-J2 of spec §9.3 are derivable from the BREP rules for Φ = X. No parametricity, span translation, (HR) or SSC is used.

*Proof.*
1. **The generic model.** For an operation o : S(X) → X of Δ, put o_L := Λ_Δ(o ∘ S(π_{X,Δ})) : S(L) → L. W := S(L) is over Γ alone, because L binds Δ. S(π_{X,Δ}) exists because sources are covariant. For a target T(X) built by the target condition, a map S(L) → T(L) is a cone of maps into L, into cotensors [A, L] and into homs of L. Each component is Λ of the corresponding component of o ∘ S(π_{X,Δ}), with W := S(L) ⊗ A for a lax cotensor and S(L) × A for a cartesian one. For Hom_L(x_L, y_L), the boundary of the Λ-cell agrees with x_L, y_L up to the invertible cells of BREP-β and BREP-η. Composing with those cells, using (DES), corrects the boundary. A cell variable c : u ⇒ v of Δ becomes c_L := Λ_Δ(c ∗ S(π_{X,Δ})) on W := S(L) ⊗ Dᵏ, boundary-corrected the same way. Marks come from BREP-mark, which is the analogue of INIT-form's mark conclusions. So η_L : Δ[L/X] is a model. This gives INIT-form. *Boundary correction, written out.* Let k := Λ(o-component) : S(L) ⊗ D¹ → L be the Λ-cell for a hom-valued target Hom_X(x, y), with x, y earlier points. Its two ends are Λ(c ∘ (S(L) ⊗ ∂_i)). By (C1) of step 5 these are invertible-cell-equal to Λ(c) ∘ (S(L) ⊗ ∂_i), and by the boundary of c they are equal to Λ(x ∘ !) and Λ(y ∘ !), which are x_L ∘ ! and y_L ∘ ! by definition. Call the composite invertible cells e₀ and e₁. Then k′ := e₀⁻¹ ∗₁ k ∗₁ e₁, a vertical composite in 𝒦(S(L), L) with e_i⁻¹ supplied by (DES), has boundary exactly (x_L ∘ !, y_L ∘ !). So it is a map into the pullback Hom_L(x_L, y_L). For k-cells and Dᵏ the same composite is taken over each face of ∂Dᵏ in order of dimension, using the k-dimensional instance of (C1).
2. **J1.** rec_σ := π_σ. For each operation o, BREP-β at σ gives π_σ ∘ o_L ≅ (o ∘ S(π_{X,Δ}))[A/X, σ] = o_A ∘ S(π_σ). The leg at the variable model substitutes to the leg at σ. These cells, with the analogous ones for cell variables, make π_σ a model morphism from η_L to σ.
3. **The leg at the generic model is the identity.** By BREP-η with f := π_{η_L}, π_{η_L} ≅ Λ(π_{X,Δ} ∘ π_{η_L}). π_{X,Δ} is a model morphism from η_L to the variable model, by step 2 in context Γ, Δ. So BREP-cone gives π_{X,Δ} ∘ π_{η_L} ≅ π_{X,Δ}. Λ on cells gives Λ(π_{X,Δ} ∘ π_{η_L}) ≅ Λ(π_{X,Δ} ∘ id), and BREP-η with f := id gives Λ(π_{X,Δ} ∘ id) ≅ id. So π_{η_L} ≅ id_L.
4. **J2.** Let h : η_L → σ be a model morphism. Then h ≅ h ∘ π_{η_L} ≅ π_σ, by step 3 and then BREP-cone along h. For two such h, h′, the composite gives h ≅ h′.
5. **Cells of model morphisms, and higher levels [sketch; written out 2026-12-15].** Step 4 gives a cell κ_h := (cone cell along h) ∘ h·(π-gen)⁻¹ : h ≅ π_σ between the underlying maps. INIT-J2 asks for more: a cell of *model morphisms*, and uniqueness at every level. Both follow from four coherence clauses. They make explicit what BREP's "(higher)" line says.
   - (C1) *Λ is natural in W.* There are invertible cells Λ(c) ∘ g ≅ Λ(c ∘ g), coherent with composition in g, and compatible with the β and η cells.
   - (C2) *Cone cells are cells of model morphisms.* For h : σ → τ, both h ∘ π_σ and π_τ are model morphisms from η_L, with the structure cells from β and from h. The cone cell is compatible with these structure cells.
   - (C3) *Cone cells compose and are unital.* The cone cell along g ∘ h is the paste of g·(cone cell along h) and the cone cell along g, and the cone cell along id is the identity, up to coherent invertible cells.
   - (C4) *Higher cells.* Each clause holds in every dimension, with W ⊗ Dᵏ in place of W.

   *Model-morphism cells.* By (C1), the η cells of step 3 are cells of model morphisms η_L → η_L, because the operations o_L are Λ-terms and the η cells commute with precomposition. So π-gen is a model-morphism cell. With (C2), κ_h is a model-morphism cell. So the space Map_Mod(η_L, σ) of model morphisms is nonempty (J1) and connected (κ), for every model σ.

   *All levels.* Apply this at the path model σ^{S¹} := σ ×_{σ×σ} σ, a finite limit of σ, which is a model because positive targets preserve limits. Map_Mod(η_L, σ^{S¹}) is the free loop space of Map_Mod(η_L, σ), and it is connected by the previous paragraph. A connected space whose free loop space is connected has trivial π₁, since the components of the free loop space are the conjugacy classes of π₁. Iterating with σ^{Sⁿ} kills every πₙ, so Map_Mod(η_L, σ) is contractible, which is INIT-J2 at every level. The lax and directed levels of §9.3, cells into the lax cotensor [⟦Dᵏ⟧, A], are model morphisms into the pointwise model on [⟦Dᵏ⟧, A], so they are covered by the same statement. (C3) is used to identify the comparison for a composite, κ_{p∘s}, with the paste of p·κ_s and κ_p. This is needed when the loop-space argument is run in the slice over a fixed boundary.

   *Status of the clauses.* In Kernel I, (C1)–(C4) are theorems: Λ is substitution, and the cone cells are J2's cells, which are coherent by INIT's own higher clause. So adding them to BREP costs nothing in soundness. They are the standard coherence conditions of a limit's universal cone, which REP's horn form (spec §6.2) states through the transfor shapes Tr_n. In the 1-truncated Agda shadow they are vacuous. ∎

*Agda.* `CaTTExp.HIT.LimFormInit` (`--safe`, no postulates) checks steps 1 to 4 for Δ = (X, a : F X → X) with an arbitrary covariant source F, 1-truncated. The seven fields of `LimForm` are L (BREP-form), Λ (intro), π (legs), β, η, Λ-cong (Λ on cells) and nat (the cone rule). `Λ` and `β` range over all Agda families, but the derivation uses them only at term-definable ones. `alg` is step 1, `J1` step 2, `π-gen` step 3, and `unique`/`J2` step 4. The module is an interface. It claims nothing about existence, and it does not formalize B.2. *Binder level* (S52(b)): `CaTTExp.Binder.Brep` encodes BREP's formers in the binder kernel (∀ and π_g for any diagram Θ with a cone shape, Λ at dimension 0 for any Θ; for the one-object diagram also Λ on cells, β, β⁻ (map bodies), η, η⁻, cone, cone⁻), with Λ's body passed as tag entries of the telescope so that the kernel's telescope premise types it. `CaTTExp.Binder.BrepInit` translates INIT's formers into BREP terms (μ ↦ ∀Δ.X, η ↦ Λ(S(π) ; o), rec ↦ π, rec_y ↦ β, uni ↦ the step 3–4 composite built from η, η⁻, Λ on cells and the cone rule). `BrepInitExamples` checks, with both certified checkers, that each image has exactly the translated INIT type: ℕ, even/odd (two sorts), a parameter source, and INIT-form for cell variables with variable boundaries (the circle, a 2-cell). Examples only, not a proof for every telescope. *β on cells* (S52(b3), 2026-12-15, thread "Encode BREP β on cells and telescopes"): `Binder/Brep`'s β and β⁻ take cell bodies of every dimension (checked at dimensions 2 and 3), with the naturality cylinder of the body along β as type ((Λα ▹ π_σ) ∗₁ β_b ⇛ β_a ∗₁ α at a 2-cell α : a ⇒ b). With it, rec_y at a cell and uni over telescopes with cells translate and check with INIT's type: the circle, a 2-cell between endomaps, and 3-cells over ⊤ and over a sort. *Boundary corrections* (step 1, composite boundaries): the generic cell of a 2-cell a ⇒ b whose boundaries are composites of earlier entries is cor⁺a ∗₁ Λ(body) ∗₁ cor⁻b, where cor⁺a := η⁻ then Λ on the cylinder a↑ : a[ηL] ; π_X ⇒ â of a along π_{X,Δ} (K₁), and cor⁻b := Λ on the reverse cylinder b↓ : b̂ ⇒ b[ηL] ; π_X (built from β⁻, `Naturality/DimOneRev`, `Binder/CylRev`), then η. It has INIT's type on four checked telescopes (z ⇒ z ; s, z ; s ⇒ z, f ; g ⇒ g ; f, id_X ⇒ f). The inverse direction comes from β⁻ and η, not from (DES). *J1/J2 at composite boundaries* (S52(b3), 2026-12-15): over BREP with `BrepCoh`'s formers, rec_y at such a cell is a vertical composite of 3-cells: coherences (rebracketing, a whisker distributing over a composite, units) and, whiskered into place, β on the cell bodies (ŷ, a↑, b↓), the β–η triangle (reverse at a composite source, forward at a composite target), η's law η⁻ ; η ⇒ id, and at a composite target the *cylinder inverse law* b↓ ∗₁ b↑ ⇛ id. That law is derived, not assumed: `Naturality/DimOneInv` builds, for any chain coherence c and any 3-cells ι_e : e↓ ; e↑ ⇛ id at its edges, a pure CaTT 3-cell c↓ ; c↑ ⇛ id_{b_c} (by induction along DimOne's chain H_j, cancelling the middle pair repeatedly: fill pairs by coherences, the squares by c⁻ ◃ ι_e, the whiskered H's by the induction hypothesis); the certified pure checker types it for chains of length 0 to 3 and partial selections, and rejects it at the swapped type. `Binder/CylInv` substitutes it with ι_e := β's law β⁻ ; β ⇒ id (`BrepCoh`'s lawL at pBeta). `BrepInitCohComposite` checks that rec_y and uni have exactly INIT's type for z ⇒ z ; s, z ; s ⇒ z, f ; g ⇒ f, f ⇒ f ; g, f ; g ⇒ g ; f, id_X ⇒ f and f ⇒ id_X (examples only); over BREP alone the images are rejected. Not covered: cells of dimension ≥ 3 over corrected cells, uni_y (step 5, needs (C2)), operations into X-free targets, the strong-morphism condition (a mark), BinderLaws for BREP. *General diagrams and inverse laws* (S52(b2), (b5), thread "Encode BREP at general diagrams and its inverse laws"): `CaTTExp.Binder.BrepCoh` extends Brep's interface (Brep's formers are `old b`). A comparison of two cones over Θ is a naturality cylinder over the cone context Cone(Θ; c), computed by `Binder/Cyl` with the filler family K₁. The cylinder supplies the boundary corrections at the higher cone cells. One former per cone cell g gives the cylinder's component at p_g. **βG⁻** is the cylinder from c[σ] to π_σ with apex↑ := Λc, and **βG** is its componentwise reverse. **coneG** is the cylinder from π_σ to π_τ, with the apex fixed and the diagram entries that mention Δ moved by h's cylinder, and **coneG⁻** is its reverse. **uni** gives Λc ⇒ f, and uni⁻ the reverse, for f : W → ∀Δ.Φ and a cylinder γ from c to π_{X,Δ} with apex↑ := f. This is η in horn form. The note's η, Λ(π_{X,Δ} ∘ f) ≅ f, needs the precomposite cone π_{X,Δ} ∘ f as a Λ-body, and at a general Θ that has no term (its higher cells are boundary-corrected whiskers). At pt, Brep's η is the instance c := f ; π_X of uni (checked at f := suc). The converse, through Λ on the cell γ, is not checked. **Inverse laws**: for every pair (t, t⁻), Brep's β/η/cone included, the formers lawL : t⁻ ; t ⇒ id_v and lawR : t ; t⁻ ⇒ id_u have (DES)'s shape. `cohInv?` holds of every comparison and law, so under the mark judgment `HeadMark` at `cohInv?` each is inv and (DES) applies. The examples' checker uses `varMark`, so no (DES) derivation is run on these cells. **(C1) at pt**: natW : Λ(g ; c) ⇒ g ; Λc, and the β–η triangle tri : η_f ▹ π_σ ⇛ β_{f;π_X}, each with its reverse and laws. `BrepCohExamples` (certified checker) runs at the arrow diagram with θ = (⊤, X, z). It checks βG±, coneG± at all three cone cells (a 3-cell at the cell over z), uni with γ := βG⁻ at the variable model, and each law former at a selection of cone cells, all well formed. Loops and parallel arrows get the same checks. At pt it checks that βG⁻ and coneG have exactly the types of Brep's β⁻ and cone rule, and that uni at c := f ; π_X has exactly the type of Brep's η. Negatives: a cone cell out of range, a γ with its cells swapped, g mentioning Δ, and a diagram with a 2-cell, where the cone cell over the 2-cell needs a filler beyond K₁ and is rejected, not given an ill-formed type. *Coverage*: every diagram of dimension ≤ 1 (any graph) passes the coverage check. That an accepted occurrence has a well-formed result type is checked on examples, not proved in general. The kernel does not check it, and BinderLaws are open. Higher Θ needs a higher filler family (`Naturality.General`'s Kω is conditional on relative coherence). *Not covered*: (C1) at a general Θ and natW's own compatibilities; (C2) (cone cells as model-morphism cells: they need the generic model's structure cells as terms); (C3) (composites and identities of model morphisms: they need composition of model-morphism cylinders); (C4) (W ⊗ Dᵏ: Λ on cells at a general Θ); BinderLaws for this interface.

### Proposition B.2 (the cone rule is necessary) [sketch]

Without BREP-cone, INIT-J2 is not derivable, already for ℕ = ∀(X, z : ⊤ → X, s : X → X).X in the 1-truncated fragment.

*Countermodel.* Take the βη term model of System F with unit and products: objects are types, maps W → A are terms x : W ⊢ M : A up to βη, and cells are equalities. Interpret ∀Δ.X as ∀X. X → (X → X) → X, π_{(A, z, s)}(n) := n A z s, and Λ c := λw. ΛX. λz. λs. c. Then BREP-β and BREP-η are β and η, and Λ on cells is congruence. Let h := λn. n L zero suc : L → L, the iterator at the generic model. It is a model morphism from the generic model to itself up to βη: h zero = zero, and h (suc n) = suc (h n). id is another one. J2 would give n L zero suc =βη n for a variable n. Both sides have distinct β-normal η-long forms, so by confluence of βη they are not equal. ∎

This is the known fact that without parametricity, Church encodings are weakly initial but not initial (Reynolds; Plotkin–Abadi, *A logic for parametric polymorphism*, TLCA 1993; Awodey–Frey–Speight, arXiv:1802.02820) **[recall]**. It is also why spec §9.3's impredicative reading insists on strong (Barr) naturality. In BREP that naturality is not an extra principle. It is the cone condition on the legs, which REP states as `ucone`'s cells.

### Proposition B.3 (INIT derives the limit form) [spec §9.3]

∀Δ.X := μΔ, π_σ := rec_σ, BREP-cone := INIT-J2 (h ∘ rec_σ is a model morphism, so h ∘ rec_σ ≅ rec_τ), Λ_Δ c := c[μΔ/X, η], BREP-η := INIT-J2. BREP-β is naturality of an arbitrary open term along rec_σ. That needs the span translation (S46, with (HR) from r6 and SSC). **[proved, spec §9.3 status]**

So the two directions differ in cost. BREP ⇒ INIT is about ten lines and unconditional. INIT ⇒ BREP is the whole of S46.

## 3. The circularity question

The worry was this: "the span translation is derived from INIT, so taking the limit form as primitive may be circular." It conflates two uses of the translation.

- **Where the translation is used.** Only in B.3, to prove β for Λ c := c[μΔ/X, η]. With BREP primitive, β is a rule, and INIT comes from B.1, which does not use the translation. No derivation goes through the translation in a cycle.
- **What soundness needs.** BREP-β says that the interpretation of an open term over Δ is a natural family, so it is sound exactly when the semantic interpretation is parametric. That follows from INIT's soundness (proved) together with B.3 (proved given SSC, which is settled: RC_id(∞), `relative-coherence.md`). So BREP for Φ = X is sound, with no new hypothesis. For general Φ, ∀Δ.Φ := lim_Θ[θ](μΔ) is sound by the same argument applied to the cone c **[sketch]**.
- **The translation over a BREP kernel is still admissible.** Other items need it: Form D, S44 and the parametricity of DESC. This is Proposition B.4.

### Proposition B.4 (the R-translation of BREP's heads uses only BREP) [sketch]

Let P be a parameter span of Δ, and Δ^R the span-model context of `parametricity.md` §6.1, with sorts X⁻, X⁺, X_r and leg operations X_r → X^±. Δ^R is positive in its three sorts: the legs have targets X^±, and the cotensors by parameters become Reynolds'-arrow pullbacks, which are finite limits, as in §6.4. Translate:
- **(∀Δ.X)^R.** Ends: ∀Δ[P^±].X. Apex: ∀Δ^R.X_r, a several-sorted BREP. The legs from the apex to the ends are Λ_{Δ^±} of the leg at the span-model Ran(M) = (M ← M → ⊤). Ran(M) is a span-model because positive targets preserve ⊤ (§6.2).
- **(π_σ)^R** := π_{σ^R}. Its leg cells are BREP-cone along the legs of σ^R. Those legs are strong model morphisms, by the definition of a span-model.
- **(Λ c)^R** := Λ_{Δ^R}(c^R). Its leg cells come from BREP-β and BREP-η at the ends.
- **β^R, η^R, cone^R** are the same rules at the apex.
- **Identity extension.** For a constant span P = c(Q), ∀Δ^R.X_r ≅ ∀Δ.X. By B.1 relativized to Δ^R, the constant span on (L, η_L) is an initial span-model. Its apex map to M_r is rec_{M_r}, its leg cells are J2 at the ends, and uniqueness is J2 componentwise. So the two objects are equivalent.

- **Boundary corrections in (Λ c)^R.** The leg cells of (Λ c)^R must have boundary matching Λ c^± at the ends. They are built by the same composite as in B.1 step 1, from the BREP-β cells at the ends and (C1), with inverses supplied by (DES).
- **Spines.** For a composable pair of strong model morphisms, translate over the spine Λ ∘ Λ, two spans glued at an end. The ends of the glued apex are the apices of the two spans. Its apex is ∀ over the spine-model context, again a several-sorted BREP. The comparison between the composite graph and the graph of the composite is the cone-coherence (C3) at the apex. This is the argument of `conjectures/answered/diagram-parametricity-r2-2026-12-14.md` (9)–(10) with BREP's cone cells in place of INIT's fillers, since that argument uses INIT only through J1/J2 and the coherence of their cells.

Every clause uses BREP, BREP-cone and B.1, and never the translation itself. This is the same shape as `parametricity.md` §6.4, with the multisorted initial model in place of INIT over the base μ⁻ × μ⁺. The two are equivalent, because the initial span-model has ends μ^±. ∎ The remaining checks are routine but not written out: the boundary corrections in the Λ clause, and the all-level coherence over spines, which goes through as in r2 (10).

## 4. What the one schema covers, and what it does not

| Construction | Today | Under BREP |
|---|---|---|
| ⊤, ×, pullback, comma, hom, cotensor, weighted and lax limits | REP (chapter 6) | BREP, Δ empty |
| μΔ (ℕ, W-types, HITs, truncations, several sorts over bases) | INIT (§9.3) | BREP, Φ = X; INIT-J1/J2 by B.1 |
| ⟦Γ⟧, η, ⟨–⟩ | μ(Δ_Γ) (U4.2, `Binder/FreeAsInit`) | the same, through B.1 |
| colim_Γ[γ] | μ(Cocone) (U4.1; coTr_n derived in two-tier L for pasting Γ; uniform L needs `ord` on the apex, S37(e′)) | the same, with the same status |
| INIT-lax, dependent elimination, LIM-intro/β/η | derived from INIT | derived the same way: B.1 supplies J1/J2, and the limit form is now primitive |
| DESC, DESC-tr | separate (independent of INIT, F12) | separate: descent is an exactness property, not representability |
| final models, coinductive objects | not a rule (unsound in general) | not a rule; streams etc. stay derived (§9.3 semantics) |

The variance asymmetry does not disappear. It moves into one place: the positivity side condition on the bound part. Positivity is also what makes ∀Δ.X carry a model (U4.4 (b)).

*Is positivity still the right side condition for BREP?* By U4.4 (a), Δ = (X, t : ⊤ → ⊤ ⊔ ⊤) has lim U = ∅, which is the correct limit: a family natural over both components of Mod_Δ ≃ 𝒦 ⊔ 𝒦 is a pair of maps into lim id_𝒦 = ∅. So BREP itself may be sound beyond positive Δ. Only B.1, the construction of a generic model, needs positivity. Whether there is a useful, decidable class wider than positivity on which BREP is sound is open. It is ledger S52(a), owned by this thread (§7).

**Proposition A.1 (coproduct targets over a connected source) [proved here, sketch].** Let Δ = Δ₀ ∪ (t : C → T₁(X) ⊔ T₂(X)), where C is a connected constant object, Δ₀ is positive, and Δ_i := Δ₀ ∪ (t_i : C → T_i(X)) is positive for i = 1, 2. A map from a connected object into a coproduct in 𝒦 factors through exactly one summand. So Mod_Δ ≃ Mod_{Δ₁} ⊔ Mod_{Δ₂}, and strong model morphisms preserve the summand. Then lim U ≃ μΔ₁ × μΔ₂ exists. A definable cone over Δ restricts on each summand to a family natural along that summand's morphisms. Form R gives this: a span of Δ-models lies in one summand, and the translation of t is pointwise. So the cone factors through μΔ₁ × μΔ₂, and BREP holds at Δ with ∀Δ.X ≃ ∀Δ₁.X × ∀Δ₂.X. The example of U4.4 (a) is the case C = ⊤, Δ₀ = (X), T_i = ⊤. Mod_Δ has no initial object, so INIT does not apply, but BREP does. The decidable extension of positivity this suggests is to allow finite coproducts in a target whose source is a constant connected object. Connectedness of a constant is not decidable in general, but it is decidable for ⊤, for discs and for the free objects ⟦Γ⟧ of connected Γ. Whether non-connected or non-constant sources work is the remaining case of Q2(a) in the outbox prompt. It does not affect the answer above: every INIT instance the kernel has is positive.

## 5. Comparison of the two kernels (standard 3)

**Kernel I (today):** REP (chapter 6) and INIT (§9.3) as two schemata. Colim and ⟦Γ⟧ are INIT instances, and the limit form is derived.

**Kernel B:** BREP as the one schema. REP and the limit form are instances, and INIT-form/J1/J2 are derived (B.1).

| | Kernel I | Kernel B |
|---|---|---|
| Universal-construction schemata | 2 (REP maps in, INIT maps out) | 1 (maps in, with a binder) |
| Rules of the schema(ta) | REP: former, `ucone`, factorization, β/η cells. INIT: form, J1, J2 | former, legs, cone, Λ, β, η. The cone rule is REP's `ucone` cells, and it is INIT's J2 |
| INIT-J1/J2 | primitive | derived, unconditionally, by a short argument (B.1) |
| Limit form (LIM-intro/β/η) | derived through the span translation, (HR) and SSC | primitive |
| Soundness proof | INIT: researcher answer (verified). REP: Theorem A (strict); (∞,ω) general open (B17) | inherited: Φ = X by INIT soundness and B.3; Δ empty is REP; mixed Φ [sketch] |
| Span translation | needed to obtain the limit form | admissible metatheorem (B.4), needed for nothing on the critical path |
| Side condition | positivity for INIT; none for REP | positivity on the bound part (none when it is empty) |
| Decidability of checking | unchanged | unchanged: Λ's premise is a typing judgment, the same one LIM-intro already uses |
| Agda binder kernel | INIT formers (`Binder/Init`), REP formers (`Binder/LimHeads`) | BREP formers (`Binder/Brep`); INIT and the limit heads as its two instances by translation (`Binder/BrepInit`, `Binder/BrepLim`), checked on examples (S52(b)) |

**Worked example: ℕ and addition.**
- *Kernel I.* ℕ := μ(X, z, s), with zero, suc from η. add : ℕ × ℕ → ℕ is rec at the model (ℕ, n, suc), curried. To see that add is natural in an open model, use the translation.
- *Kernel B.* ℕ := ∀(X, z, s).X, zero := Λ(z), suc := Λ(s ∘ π_{X,Δ}). add := Λ((m, n) ↦ π_{(X, π_{X,Δ}(n), s)}(m)) with W := ℕ × ℕ. The leg is taken at a non-generic model, (X, π_X n, s), which is a model in context Δ. β then gives π_σ ∘ add ≅ the σ-iteration directly, with no translation. Uniqueness, add(zero, n) ≅ n and add(suc m, n) ≅ suc(add(m, n)) follow from B.1.

**Worked example: a product.** Kernel I: lim over (a, b : ⋆) by REP. Kernel B: the same rule, read as ∀().Φ with Φ(W) = Cone(a, b; W).

**What you cannot do in Kernel B that you can do in Kernel I:** nothing. The kernels are interderivable given SSC (B.1, B.3). Under a hypothetical failure of SSC, Kernel I loses the limit form, while Kernel B keeps INIT through B.1 and would lose only its soundness proof for β.

## 6. Decision (by the evidence)

Kernel B. It has one schema instead of two. It derives INIT with an unconditional ten-line argument, where Kernel I derives the limit form only through the whole of S46. It changes no side condition and no decidability result. Its soundness is inherited from results already proved. In the spec, §9.3 records BREP as the stated rule, and INIT-form/J1/J2 and REP as its instances (spec §9.3 "One schema: BREP"; §6.1 points there). The Agda binder kernel has BREP's formers (`Binder/Brep`), and its INIT and REP formers are read as BREP's two instances through checked translations (S52(b)).

## 7. Open items (ledger S52, owner this thread unless noted)

- **(a)** The widest sound and decidable side condition for BREP's bound part (§4). Positivity is sufficient. U4.4 (a) shows BREP can be sound where INIT is not. Status: open. Proposition A.1 (§4) handles coproduct targets over a connected constant source. Posed as the general question `conjectures/outbox/large-limits-of-model-forgetful-functors.md` (standard 12), in-house attempt continues.
- **(b)** BREP in the Agda binder kernel: a former ∀ with Λ, π and the cone rule as declared operations over the abstract model interface, with `Binder/Init` and `Binder/LimHeads` re-expressed as instances. This includes B.1 at the binder level (F10f). Status: **done for the core, 2026-12-15** (thread "Encode binder representability in Agda"): `Binder/Brep`, `BrepInit`, `BrepLim` and their examples, independent honesty review passed with nits (fixed). Open, owned by the same thread: (b1) BinderLaws (substitution stability) for BREP's interface; (b2) β, η and the cone rule at a general diagram Θ (cone comparisons); (b3) β on cells, hence J1/J2 at telescopes with cell variables, boundary corrections for composite boundaries, and uni_y (step 5, now on paper), owner thread "Encode BREP β on cells and telescopes": β on cells, J1/J2 with cell variables whose boundaries are entries, and the corrected generic cell for composite boundaries **done 2026-12-15** (§2 *Agda*); J1/J2 at composite-boundary cells **done 2026-12-15** (`BrepCoh`'s triangles and laws, and the cylinder inverse law derived in house, `Naturality/DimOneInv`, `Binder/CylInv`, checked in `BrepInitCohComposite`); open: uni_y (on (b5)'s (C2)) and cells of dimension ≥ 3 over corrected 2-cells; (b4) a proof, for every positive map-only telescope, that the translation is type-preserving (now examples); (b5) inverse laws of the β/η/cone pairs and the coherence clauses (C1)–(C4). **(b2) done 2026-12-15 for diagrams of dimension ≤ 1 (accepted for all, result types checked on examples), and (b5) done for the inverse laws and (C1) at pt** (thread "Encode BREP at general diagrams and its inverse laws", `Binder/BrepCoh`; η at a general Θ in horn form, see §2's *Agda* paragraph). Still open, owned by that thread: (b2′) Θ of dimension ≥ 2 (needs a higher naturality filler family); (b5′) (C1) at a general Θ and natW's compatibilities, (C2), (C3), (C4), and the precomposite of a cone with a map, which (C1) and the note's form of η need at a general Θ; (b1′) BinderLaws for `BrepCoh`'s interface.
- **(c)** B.1 step 5: **written out 2026-12-15** (coherence clauses (C1)–(C4), model-morphism cells, and all levels by the free-loop argument), at sketch level. Boundary corrections in B.1 step 1 and in B.4, and coherence over spines: **written out 2026-12-15**, at sketch level. Status: **done at sketch level.** No step uses more than (C1)–(C4), (DES) and r2's spine argument.
- **(d)** Independent honesty review of `CaTTExp.HIT.LimFormInit` (standard 8). **Passed 2026-12-15.** The reviewer type-checked it under `--safe` (and `--safe --without-K`), found no postulates or holes, and confirmed that the fields match §1 and that `nat` is stated for arbitrary strong morphisms between arbitrary models. Deleting `nat` breaks `π-gen`. Its wording fixes are applied: the field count, "no parametricity beyond the cone rule", the context Γ' and coherence clause in BREP-cone, and B.1 step 5 marked [sketch] with the coherence it needs.

## 8. Sources

`unified-engine.md` §5.5 (U4.4, the earlier comparison); spec §9.3 (INIT, limit form, impredicative reading); `parametricity.md` §6 (Form R, §6.4); `conjectures/answered/diagram-parametricity-r2-2026-12-14.md` (P_K for direct K), `-r6-2026-12-15.md` ((HR)); `simplification-blockers.md` §2 item 1.
