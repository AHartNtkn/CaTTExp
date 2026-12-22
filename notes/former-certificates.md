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
