# Closure certificates with former applications: base change, groupoids, commas (F3 of the Fib finite-form check)

Status: in-house, argument level, 2026-12-22. Checked in `reviews/former-certificates-check-2026-12-22.md` (PR 2331): §§1–4 hold; R1, W1 and W2 applied below. This discharges F3 of `reviews/fib-finite-form-check-2026-12-22.md` and the "owed" sentence of spec §9.2. Owner: "Prove the whole kernel sound" (ledger E29).

## 1. The extension of S35's certificate theory

S35's certificates (`mark-schemes.md` §9.2, `Schemes/CertSyntax.agda`) have templates that are pastings of generic cells and coherences. The extension allows two more kinds of material in templates and recipes.

1. **Former applications.** A template may apply a limit former (pullback, cotensor [⟦W⟧, –] and its marked form, comma) to generic data and to template instances. A recipe may also apply such formers to clause cells of generic P-cells.
2. **Limit-comparison cells.** A *limit comparison* is the cell κ : L₁ → L₂ between two limit terms of the same diagram, given by the universal property of L₂ applied to L₁'s cone. Its inverse comes from the other universal property, and both composites are `inv` by uniqueness (the limit rules' (lim-uni)). Examples: [⟦D¹⟧, f*E]^♮ ≅ f*[⟦D¹⟧, E]^♮, Hom_{f*E}(x, y) ≅ Hom_Y(px, py) ×_{Hom_X} Hom_E(x, y), and [⟦D¹⟧, [⟦W⟧, E]] ≅ [⟦W⟧, [⟦D¹⟧, E]].

**Membership, extended.** A clause cell of a recipe must be one of the following:
- as before: a template instance (possibly suspended), a coherence-case cell, or a generic P-cell's own clause cell;
- *new:* a former application to such cells, conjugated by (S-conj) along limit comparisons.

Membership stays syntactic: it is checked up to a named comparison, which the certificate lists. *A certificate displays its types* (W1; spec ch. 1 §1.1, as for rows in `Kernel/Certificates.v`): the type of each template instance, and both ends L₁, L₂ of every named comparison κ : L₁ → L₂. So membership up to a named comparison is a syntactic test.

**Soundness.** The argument is the one for S35: the instances form a postfixed family, so they lie below the greatest fixed point. Two things are new.
- *Former applications preserve the family semantically.* Each former is interpreted by a limit in C, in D and in the marked gluing Gl (§§40, 48.1 of `kernel-soundness.md`). Limits are functorial on the cells they are applied to.
- *Conjugation along comparisons.* (S-conj) at a former scheme needs the formers to act on the `inv` sides of the cylinder (F7: (OP-inv) and (E-act)). Here every side is a limit comparison, an equivalence between two limits of one diagram. Limits act on equivalences of diagrams up to contractible choice, which is Lemma Tr for limit formers. So F7's requirement holds for every conjugation this extension uses, without (E-act) at general formers.

**Tower scope (§46).** The certificates below use `inv` marks only from limit comparisons, the `grpd_1` datum and (INV-fac). None of these is tower-sourced. So the evidence they produce is sound in C, not only in D and Gl. That is not the case for `inv` concluded by a certificate (§46.1).

## 2. Lemma G: `grpd_k` is closed under limits, so under commas and cotensors

In K_A, `grpd_k` is the cotensor datum (s_C, ε_C) (spec §3.9, PR 2294). Let L = lim_i C_i be a limit term whose vertices C_i carry data (s_i, ε_i).
- *Datum.* C_k L ≅ lim_i C_k C_i by a limit comparison, since cotensors commute with limits. Define s_L as the limit of the s_i, conjugated along that comparison.
- *Counit.* ε_L is the limit of the ε_i, conjugated the same way. It is `inv` because a limit of `inv` cells is `inv`, by the limit's action on `inv` cells (the (OP-inv) case of limit formers, Lemma Tr).

So `grpd_k` is closed under every limit term. The comma p ↓ X := E ×_X [⟦D¹⟧, X] is a limit, and so is the cotensor [⟦W⟧, E]. Both are `grpd_k` when E and X are. In the old kernel this is (T-lim) at `grpd_k`; in K_A it is a derivation, since the datum is a term.

## 3. The base-change certificate

𝒮_bc consists of two templates over generic p : E → X, generic f : Y → X:
- f*p : f*E → Y, with p cocart, concluding cocart;
- f*q, with q cart, concluding cart.

**Recipe.**
- ℓ^♮ for f*p: the pullback of ℓ^♮_p along f, conjugated along the comparison [⟦D¹⟧, f*E]^♮ ≅ f*[⟦D¹⟧, E]^♮ and (f*p ↓ Y)^♮ ≅ f*(p ↓ X)^♮.
- The unit, ε^♮, its naturality cells and τ_ℓ: pullbacks of p's, so `inv` where p's are, by the limit's action on `inv` cells.
- dist and dist-pres: property schemes. A cell of f*E is distinguished iff its image in E is, because the comparison with the lift is a pullback of p's comparison, and a cell of a pullback is `inv` iff both of its legs are; here the Y-leg is an identity. dist-pres for f*p is the pullback of dist-pres for p.
- *Hom maps.* The hom map of f*p at (x, y) is, up to the comparison Hom_{f*E}(x, y) ≅ Hom_Y(px, py) ×_{Hom_X} Hom_E(x, y), the base change of p's hom map, which is cart, along Hom_Y(px, py) → Hom_X(fpx, fpy). So it is an instance of the cart template of 𝒮_bc.

The cart template is dual. So 𝒮_bc is postfixed, and base change of cocart (cart) along any map is cocart (cart).

## 4. The groupoid certificate

𝒮_gpd consists of the template p : E → X with E and X `grpd_1`, concluding cocart, and the same template concluding cart.

**Recipe.**
- *r^♮ is an equivalence.* For a `grpd_1` object, the source evaluation [⟦D¹⟧, E] → E is `inv`: the datum gives s_E as an inverse up to ε_E, and the other composite is `inv` by the cotensor's universal property (Lemma U). The marked cotensor [⟦D¹⟧, E]^♮ is a limit of the same kind, so it is `inv` over it as well. Likewise (p ↓ X)^♮ → E is `inv`, because [⟦D¹⟧, X] → X is. So r^♮ is `inv` by (INV-fac) (two out of three).
- ℓ^♮ := r^♮'s inverse. The unit and ε^♮ are `inv` (they are the unit and counit of an inverse). τ_ℓ is `inv` after the half-adjoint improvement (`mark-schemes.md` §9.3), which is a term.
- dist: every cell of E is distinguished, since every cell is `inv` (the datum, with (OBJ-k) at k = 1). dist-pres is then the statement that `inv` cells go to `inv` cells, which is (INV-fac).
- *Hom maps.* Hom_E(x, y) and Hom_X(px, py) are limits of E, X and their cotensors, so they are `grpd_1` by Lemma G. So the hom maps are again instances of 𝒮_gpd, in the dual variance.

So 𝒮_gpd is postfixed. This is the place where F3 needed Lemma G.

## 5. The comma certificate (F3's option (a) for DJ-cocart_L)

𝒮_comma consists of two templates over a generic base T, a generic map G : D → B and a generic family b : T → B (R1). This form at a generic base is the most general one, and it is the one the recursion needs (W2). Commas are lax throughout.
- b ↓ G := T ×_B (B ↓ G) → T × D, read as a map over T, concluding cocart (equivalently for its projection to D at T = ⊤);
- G ↓ b → T × D over T, concluding cart.

The base has to be a family because the cocart scheme states its hom clause at the generic pair x, y : T → E with T := E × E (spec §9.2, (CF-hom)). So the hom objects of a comma are objects over a pair object, and the sections u′ there are maps out of it, not points.

**Recipe for b ↓ G.** Objects over T are (d, u : b → Gd), with u a cell over T.
- ℓ^♮ at ((d, u), v : d → d′) is (d′, Gv ∘ u), with the lift cell (v, the composition coherence). All of this is terms: G's action on cells (application), composition, and coherence.
- The unit and ε^♮ are `inv` because they are composites of coherences. τ_ℓ is a coherence.
- dist: a cell (v, φ) is distinguished iff φ : Gv ∘ u ⇒ u′ is `inv`. dist-pres holds because composites of `inv` cells are `inv`.
- *Hom maps.* At the generic pair ((d, u), (d′, u′)) over the pair object T′, Hom_{b↓G} ≅ H ↓ u′, where H : Hom_D(d, d′) → Hom_B(b, Gd′) is v ↦ Gv ∘ u and u′ : T′ → Hom_B(b, Gd′) is a family. The comparison is a limit comparison: both sides are limits of the same diagram, and its two ends are displayed (W1). So the hom map is the projection H ↓ u′ → Hom_D(d, d′) over T′, an instance of the G ↓ b template (cart) at base T′, with G := H and b := u′. Base change along T′ → T, where it is needed, is §3.

The G ↓ b template is dual: its hom maps are b′ ↓ H′ projections (cocart) at the next pair object. The two variances alternate as the cocart scheme's hom maps require (cocart at level 0, cart hom maps, and so on). So 𝒮_comma is postfixed.

**DJ-cocart_L is derived.** π_a : a ↓ C → C is the instance T := ⊤, G := 1_C, b := a. So DJ-cocart_L's conclusion is a certificate instance, and its primitive head (F3 (b), Env(a)) is retired (2026-12-22, after the check): spec §3.9 *Primitive heads*, §9.2 *Evidence*, §9.4 and the kernel sheet now derive it. Env(a) remains its semantics.

## 6. What this closes and what it needs

- Closes F3: the certificate theory for templates with formers and limit comparisons (§1), Lemma G (§2), and the comma certificate (§5).
- Uses: the limit rules' uniqueness, limit formers' action on `inv` cells (Lemma Tr), Lemma U, (INV-fac), and `mark-schemes.md` §9.3. Nothing in it uses SUB, so it holds in K_A.
- Checked (PR 2331), with R1, W1, W2 applied here.
- **One format.** Property certificates (S91, `property-certificates.md`) are closure certificates with one template, so the two kinds share one format (check §6). The format and its encoding are in Rocq (`Kernel/Certificates.v`), owner "Settle the kernel mark judgment".
- **Open:** F6, the mate citation, is separate.

## 7. Three more certificates: groupoidal bases, equivalences, `inv` families [2026-12-22, argument level; checked 2026-12-23, `reviews/small-certificates-collage-tr-lift-check-2026-12-23.md`, with C1 and C2 applied]

*By "Verify the repaired inner interchange proof". They are E1–E3 of `reviews/eq-pt-derivation-check-a-2026-12-22.md`: the derivation of (EQ-pt) uses them, and spec §9.2 does not list them.*

**Setting.** Everything is over a parameter object T, as in §5. For X over T, [⟦D¹⟧, X]_T is the object of vertical arrows, X's arrows over degenerate ones of T, and Hom_{X/T}(x, y) is the object of vertical arrows at a pair. X is *relatively* `grpd_1` over T if the source map [⟦D¹⟧, X]_T → X is `inv`. At T = ⊤ this is the `grpd_1` datum. Fibrations over T have their comma, cotensor and homs taken over T.

**7.1 Groupoidal bases.** 𝒮_rg: the template p : E → X over T, with X relatively `grpd_1` over T and E arbitrary, concluding `cocart`; and the same concluding `cart`. It contains Y → ⊤ for every Y. It does not contain §4, since E need not be `grpd_1`, but §4 is the case where E is.

*Recipe for `cocart`.*
- *The comma.* (p ↓ X)^♮ = E ×_X [⟦D¹⟧, X]_T^♮, and its projection π to E is `inv`, as a pullback of the source map of X. π is the source map of the marked cotensor, while the datum is about the lax one. They agree: X → [⟦D¹⟧, X]_T^♮ → [⟦D¹⟧, X]_T is `inv` by the datum, the second map is monic by (×-out), and a monic map with a section is `inv`. Up to π, r^♮ is the source map s : [⟦D¹⟧, E]_T^♮ → E.
- *ℓ^♮* := d ∘ π, with d the identity arrows, and the unit is the comparison of r^♮ d π with 1. It is `inv`, because π r^♮ d ≅ s d ≅ 1 and π is `inv`.
- *ε^♮* at an arrow f is the square (a, t) ↦ f(min(a, t)), from 1_{s f} to f. It is a map out of [⟦D¹⟧, E]_T^♮ × ⟦D¹⟧ × ⟦D¹⟧, a product, so its naturality cells are `inv`. It is vertical over T.
- *τ_ℓ.* At f = 1_e the square is constant, so τ_ℓ is a coherence.
- *Hom maps.* Over T′ := E ×_T E the hom map is Hom_{E/T}(x, y) → Hom_{X/T}(px, py). Its base is relatively `grpd_1` over T′. It is a limit of X, T and their cotensors, so Lemma G applies, read over T′. So this is an instance of the `cart` template.
- *dist.* A vertical arrow f is distinguished iff the square from 1_{s f} to f is `inv`, iff f is `inv`.
- *dist-pres.* Whiskering takes `inv` cells to `inv` cells, by (INV-fac).

The `cart` recipe is dual: identity arrows at the target, and max for min. So 𝒮_rg is postfixed.

**7.2 Equivalences.** 𝒮_eq: the template p : E → X over T with p `inv`, concluding `cocart`, and the same concluding `cart`.
- r^♮ is `inv`. The projection of (p ↓ X)^♮ to [⟦D¹⟧, X]_T^♮ is a pullback of p, and its composite with r^♮ is [⟦D¹⟧, p]^♮. Both are `inv`, so (INV-fac) applies.
- ℓ^♮ is its inverse. The unit and ε^♮ are `inv`, and τ_ℓ comes from the half-adjoint improvement, as in §4.
- The hom map is a pullback of the action of p on arrows, so it is `inv`, and it is an instance of the dual template.
- Every cell is distinguished, since ε^♮ is `inv`. So dist-pres is trivial.

**7.3 `inv` families are distinguished.** Let p be an instance of 𝒮_rg, and let θ be an `inv` cell between maps W → E, vertical over T. Then θ carries `dist`. This is an entailment certificate with one template, over the generic such p, W and θ.
- *Components.* At a generic point of W the component of θ is `inv`, so it is distinguished by 7.1.
- *Naturality cells.* Let β be a generic cell of W. The naturality cell of θ at β is `inv`, as a family. It is the interchange cell of θ with the universal arrow of W, over the parameter [⟦D¹⟧, W]. θ is `inv` as a cell between maps, so its restriction along the source of that parameter is `inv` as a family, and an interchange cell with an `inv` factor is `inv` by (INV-fac). No point of W is used. It is a family in the hom fibration, which is an instance of 𝒮_rg over T′. So it is an instance of the template.

*Where a product arrow comes in.* Let a : B × ⟦D¹⟧ → Y have `inv` components at points. Its naturality cells are `inv` families, since a factors through the product. So they are `dist` by 7.3, and the components are distinguished by 7.1. So a is `dist` over ⊤, and (tr-cc) applies. This does not assume that a is `inv` as a family, which is what is being proved.

**Tower scope.** 7.1 uses `inv` cells from limit comparisons, the relative datum and coherences only. 7.2 and 7.3 pass on the source of the `inv` in their premise. If that is a tower, the conclusion has the scope of `kernel-soundness.md` §46.

**What to check hardest.** In 7.1, that the hom level is read over T′ with vertical arrows, so that the base stays relatively `grpd_1`. In 7.3, that the naturality cell of an `inv` family is `inv` as a family over the hom object of W, and not only at its points.

## 8. Closure of `dist` and `cc` [2026-12-23, argument level; **checked** in `reviews/fib-tr-ghf-dist-closure-lemma-n-check-2026-12-23.md` §3, with S1 and the converse of 8.1 applied]

*By "Check the strict inner interchange proof" (W2 of `reviews/fixed-marks-kernel-check-2026-12-23.md`). Chapter 9 uses these facts in (tr-ps), (tr-nat), (tr-comp), (tr-lift) and (DESC_{k+1}) without stating them. They are certificates for the repaired (FIB-coind) of that review, §3.*

**Setting.** p : E → X is `cocart` over T, with evidence from the generic context. A family θ : f ⇒ g is a cell between maps W → E over T. It is `dist` when
- (component) for a point w, ε^♮ at the arrow θ_w is `inv`;
- (naturality) N_θ, its interchange cell with the universal arrow of W, is `dist` as a family over W₁ := [⟦D¹⟧, W]_T in the hom fibration.

Each template below has a dual for `cart`, with ε^♮ replaced by the unit of ρ^♮. The member for the naturality clause is an instance of the dual, so only the components and the shape of N need an argument.

**8.1 `inv` families are `dist`, for every fibration.** This removes the restriction to groupoidal bases in 7.3.
- *Components.* Let c : e → e′ be `inv`, l := ℓ^♮(e, p c) : e → e₁, and n the target part of ε^♮ at c, so n l ≅ c. Put m := l c⁻¹ : e′ → e₁. It lies over an identity. Then n m ≅ c c⁻¹ ≅ 1. Also m n l ≅ l c⁻¹ c ≅ l, so m n ≅ 1 by the universal property of l. So n is `inv`, and so is ε^♮ at c. (CYL-ind) is not used.
- *Naturality.* N_θ is an interchange cell with an `inv` factor, so it is an `inv` family, by (INV-fac). It is an instance of the dual.

In particular identity cells are `dist`.

*Converse: a distinguished arrow d : e → e′ over an `inv` u is `inv`.* The universal property of d, applied to 1_e and u⁻¹, gives r : e′ → e over u⁻¹ with r d ≅ 1. Then d r lies over the identity and (d r) d ≅ d, so d r ≅ 1 by uniqueness. (Lemma N of `reviews/dj-from-transport-check-2026-12-23.md` uses this.)

**8.2 Restriction and base change.**
- *Along h : W′ → W.* If θ is `dist`, so is θ ▹ h. The component at w′ is the one of θ at h w′. N_{θ ▹ h} is N_θ restricted along [⟦D¹⟧, h], an instance of the dual.
- *Along φ : X′ → X.* Let q : φ*E → E be the projection. A family θ in φ*E is `dist` iff q θ is. By §3 the comparison ε^♮ of φ*E is the pullback of that of p, and its X′-leg is an identity, so it is `inv` iff its image is. The hom fibration of φ*E is a base change of that of p, so N_θ is an instance of the dual, in each direction.

**8.3 Composites.** If θ : f ⇒ g and θ′ : g ⇒ h are `dist`, so is θ′ ∘ θ.
- *Components.* Let a : e → e′ and a′ : e′ → e″ be the two arrows over v and v′, and let l : e → e₁ be ℓ^♮(e, v′ v). Since ε^♮ is `inv` at a and at a′, both have the universal property of a lift. So l factors through a by a map k : e′ → e₁ over v′ with k a ≅ l, and k through a′ by m : e″ → e₁ over the identity with m a′ ≅ k. The target part of ε^♮ at a′ a is n : e₁ → e″ with n l ≅ a′ a. Then
  - m n l ≅ m a′ a ≅ l, so m n ≅ 1 by the universal property of l;
  - n m a′ a ≅ n l ≅ a′ a, so n m ≅ 1 by that of a and then of a′.

  So ε^♮ at a′ a is `inv`.
- *Naturality.* N_{θ′ ∘ θ} is the vertical composite of N_θ whiskered with θ′ at its target, and N_{θ′} whiskered with θ at its source. The pair of N_θ with the constant family at θ′ is `dist` in the product of the hom fibrations, by 8.1 and Lemma 3 of `k-core-inputs.md`. (CF-wh) for p then gives that the whiskered family is `dist`. The same holds for the other. So N is a composite of two `dist` families in the hom fibration, an instance of the dual.

**8.4 Cells of Fib(X).** Let α be a cell over X between maps of fibrations u, u′ : E → E′, with `cc`: its mixed cell with every `dist` family is `inv`, and the same for its action on homs.
- *`inv` cells and identities* carry `cc`: a mixed cell with an `inv` factor is `inv`.
- *Composites:* the mixed cell of α′ ∘ α with δ is pasted from those of α and α′ with δ, each whiskered.
- *Whiskering:* v ▹-after sends the mixed cell to its image under v. For v before α, the mixed cell of α ▹ v with δ is that of α with v δ, and v δ is `dist` because v is `dist-pres`.
- *Homs.* The action on homs of a composite or a whisker is again a composite of whiskers of the actions. So each is an instance of the same templates.

So the cells of Fib(X) are closed under the operations, and (DESC_{k+1}) may be applied to composites.

**Where they are used.** (tr-ps): 8.1 for the naturality cells. (tr-nat): 8.2. (tr-comp): 8.1 and 8.3. (tr-lift) at λ_c ▹ s: 8.2. (tr-cc) is not used in any of them, so there is no circle.

**Tower scope.** All `inv` evidence is finite, given that of the premises.

## 9. `dist` read from arbitrary evidence [2026-12-23, argument level; **checked** in `reviews/former-certificates-s9-check-2026-12-23.md`: P1–P3 applied; P4 is wording for spec §3.9]

*By "Verify the repaired inner interchange proof" (R1 of `reviews/s92-projection-rule-check-2026-12-23.md`). It is needed when projections of evidence are heads (S92), and it is right with either reading.*

**Why.** A `dist` judgment for θ in p : E → X contains the evidence e for p, because its component clause is about ε^♮ := π_ε(e). Write dist_e(θ). The templates above that build a fibration state `dist` for the evidence they build, and use that its projections *are* the recipe's cells. With heads they are not, and an instance of a template then does not conclude the clause as written. So the templates of stages 2 and 3 are read as follows.

**Convention.** `cocart` evidence is a pair (e₁, w) of stage-1 evidence and evidence for (CF-wh). w proves (CF-wh) for p and, recursively, for its hom maps, each read from the projections of e₁, because stage-1 evidence does not contain it (P1). ℓ^♮, η, ε^♮, τ_ℓ and the evidence for the hom maps are projections of e₁. Every `dist` and `dist-pres` below is read from stage-1 evidence, and every template of stage 2 or 3 takes **any** stage-1 evidence for each fibration in it, the constructed one included.

**9.1 The comparison at one level.** Let (ℓ, η, ε, τ) and (ℓ₀, η₀, ε₀, τ₀) be two sets of lift data for p at one level, with the marks of the clauses. The cells ζ_ℓ, ζ_ε of `property-certificates.md` §4.1 are finite terms in them, with ε ≅ ε₀ ∘ ζ_ℓ r and ζ_ℓ `inv`. So for an arrow θ_w, ε at θ_w is `inv` iff ε₀ at θ_w is, by (OP-inv) and cancellation of the `inv` factor (with its inverse from (DES-inv)). The next level is about p_{x,y}, which mentions none of these cells. So comparisons at different levels are independent of each other.

**9.2 Independence of evidence (EI).** Template: p, any stage-1 evidence e, e′ for p, and θ with dist_e(θ). Conclusion: dist_{e′}(θ).
- *Component.* 9.1.
- *Naturality.* N_θ does not mention the evidence. The hypothesis gives dist_{e_h}(N_θ), with e_h the projection of e at the hom map. The member is the dual instance at (e_h, e′_h, N_θ).

So `dist-pres`, (CF-wh) and `cc` do not depend on the evidence they are read from: use (EI) on the parameter and on the conclusion.

*Without marks (2026-12-23):* a context may have an entry of type Cocart(q) only for a variable q (sheet §7), so d below is not allowed as written. Restated, with r_D : R(D) → S(D) the constructed fibration on data D, the templates of 9.3 have the context

    D,   S : ⋆,   m : S ≡ S(D),   Q : ⋆,   q : Q → S,   k : Q ≡ R(D),   n : |m| ∘ q ≡ r_D ∘ |k|,
    d : Cocart¹(q),   θ a family in Q,   the hypothesis C(|k| ∘ θ)

and conclude Dist_{q,d}(θ), and conversely. Cocart¹ is Cocart without (CF-wh), at every level. q is a variable, so d is allowed. The target S varies too, because the member is at the hom level, where the hom map of q ends in Hom_S(q x, q y) and not in the target that the recipe gives. The member is the instance of the dual template at the hom data, with k_h, n_h, m_h built from k, n, m and the limit comparison κ. For Full(E; e. Π) the member is the hypothesis, moved by (ind). The rows with a groupoidal base, E and X `grpd_1`, or p invertible need no change, since q is the variable p there. The proof is in `derived-rules-without-marks.md` §3, and the variable target is repair D1 of its check, `reviews/derived-rules-without-marks-check-2026-12-23.md` §2.

**9.3 A constructed fibration.** Let q be a fibration built by one of the certificates, with explicit lift data (ℓ₀, …), and let d be any stage-1 evidence for q. Each criterion of the form "θ is distinguished for q iff C(θ)" is the pair of templates C(θ) ⟹ dist_d(θ) and its converse.
- *Component.* The recipe shows that ε₀ at θ_w is `inv` iff C(θ_w). By 9.1 the same holds for π_ε(d).
- *Naturality.* The hom map of q is, up to a displayed limit comparison κ, a fibration q′ built by the dual template. The clause asks for dist_{d_h}(N_θ). Moved along κ this is dist_{d′}(N_θ), where d′ is d_h moved along κ, some stage-1 evidence for q′. The member is κ · inst of the dual template at d′. The converse unfolds the hypothesis instead, and has the same members.
- *Where C(θ) is about `inv`* (P3). A certificate never concludes `inv`, so for commas and for a groupoidal base the converse is stated for the tower. For commas: dist_d(θ) ⟹ the P-part is `dist` for P → ⊤, and the filler is so at the hom level. For a groupoidal base: dist_d(θ) ⟹ θ is `dist` for E → ⊤. The family is then `inv` by (tr-cc), outside the certificate. The forward direction may take the family `inv` as its hypothesis.

| q | C(θ) | Evidence in the context |
|---|---|---|
| f*p (§3, §8.2) | the image in E is dist_e | e for p, d for f*p |
| b ↓ G, F ↓ G (§5; `k-core-inputs.md`, Lemma 1) | the filler, and the P-part, are `inv` | d |
| E → X with E, X `grpd_1` (§4); p `inv` (§7.2) | always | d |
| p over a groupoidal base (§7.1) | θ is `inv` at points, with `inv` naturality | d |
| E₁ ×_F E₂ (Lemma 3 there) | both projections are `dist` | e₁, e₂, evidence for F, `dist-pres` for the two legs, d (P2) |
| q p (Lemma 4) | dist_e(θ), and dist_{e′}(p θ) | e for p, e′ for q, d |
| Full(E; e. c(e) ms) (Lemma 5) | the image in E is dist_e | e, d. The hom maps are those of p, so the member is `plain`, by 9.2 |
| Π_K E (Lemma 6) | the corresponding family of E is `dist` | e, d |

The recipes and their hom maps are those already written; only the evidence in the contexts changes. Templates that conclude `dist-pres` change in the same way: (CF-wh) for q is stated for any d, and its member for the parameter δ is an instance of a `dist` template at d_h.

§§7.3, 8.1, 8.2 (restriction), 8.3 and 8.4 already take the evidence from the generic context. Their members are at its projections, so they do not change.

*Completeness goes by stages* (P4): evidence is complete at stage n when it contains no instance of a template of stage n or later. So the stage-1 templates form a block of their own, finished before the `dist` templates are checked. This is needed: at such an instance, d′ is d_h moved along κ, and it contains a stage-1 instance (`reviews/former-certificates-9-check-2026-12-23.md`, V1).
