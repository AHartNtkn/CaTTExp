# The fibration lemmas under the k-core theorem

Status: in-house, argument level, 2026-12-22. **Checked by "Review the Rocq port"** (`reviews/k-core-inputs-check-2026-12-22.md`, CORRECT WITH FIXES). F1–F5 are applied below. Owner: "Check the strict inner interchange proof". Ledger S90.

`k-core-theorem.md` §6 listed inputs that existed only as sketches. This note proves them from the rules of the spec. All of them hold in the generality used. One of them, (LOC-fib) at a finite graph, is proved in a different form from the one that was claimed (§5).

| Input | Result | Main tools |
|---|---|---|
| commas F ↓ G are fibrations over their ends, for maps F and G | Lemma 1 | closure certificate |
| C_kS over its two ends, with fibres C_m(Hom_S(s, s′)) | Lemma 2 | Lemma 1, limits |
| Fib(S) is closed under pullback along preserving maps, and under composition and FULL | Lemmas 3, 4, 5 | closure certificates |
| K\(–) preserves fibrations, for K `grpd_1`, so ℕ\(–) does | Lemma 6 | closure certificate |
| finite graphs of preserving maps have colimits in Fib(A), computed at points | Theorem 7 | DESC₀, DESC_{k+1}, (FIB-tr), (×-out), (LOC-fib) |
| the iterates in X\X over T | Lemma 8 | ℕ-recursion and its uniqueness |

**Conventions.** I := ⟦D¹⟧, C_jS := [⟦Dʲ⟧, S], m = k − 1. *Fibration over S* means `cocart`, *preserving* means `dist-pres`. The certificates are those of `former-certificates.md` §1: templates with limit formers, and clause cells up to displayed limit comparisons. As there, a template is stated over a generic base T. All objects in it are objects over T, and cotensors, homs and commas are formed fibrewise: [I, E]_T := T ×_{[I, T]} [I, E], which is a limit. At T = ⊤ this is the plain notion. The cart templates are the total duals and are not written out.

**Improvement (I).** A certificate has to give η `inv`, ε^♮ with `inv` naturality cells, and τ_ℓ. It is enough to give η and ε^♮ and to show that e := ε^♮ℓ^♮ ∘ ℓ^♮η is `inv`. Replace ε^♮ by ε^♮ ∘ (e⁻ r^♮). Then ε^♮ℓ^♮ ∘ ℓ^♮η becomes ε^♮ℓ^♮ ∘ e⁻r^♮ℓ^♮ ∘ ℓ^♮η ≅ ε^♮ℓ^♮ ∘ ℓ^♮η ∘ e⁻ ≅ 1, by naturality of e⁻ at η. The naturality cells stay `inv`, since e⁻ is `inv`. So the triangle never needs a separate coherence between the pieces of a construction. (`mark-schemes.md` §9.3.)

## 1. Commas of two maps

> **Lemma 1.** Over a base T let F : P → B and G : D → B be any maps, and F ↓ G := (P × D) ×_{B × B} [I, B]. Then F ↓ G → D is `cocart` and F ↓ G → P is `cart`. A cell of F ↓ G is distinguished over D iff its P-part and its filler are `inv`. A map of commas given by P → P′, D → D′, B → B′ is preserving, and so is one given by P → P′, D → D′ and a lax cell θ : F′π ⇒ b F.

*Proof.* `former-certificates.md` §5 has the case where P is the base (a family b). The comma of a family is not enough for the free fibration p ↓ S on a map p, because there arrows of P count. The certificate has the two templates of the statement, over a generic T.
- *Lifts.* ℓ^♮((p, d, u), v : d → d′) := (p, d′, Gv ∘ u), with arrow (1_p, v, coherence). η and ε^♮ are built from coherences, with ε^♮ at (a, v, φ) equal to (a, 1, φ). ε^♮ is `inv` iff a and φ are, which is the description of the distinguished 1-cells.
- *Hom maps.* At the generic pair, over the pair object T′, let H : Hom_D(d, d′) → Hom_B(Fp, Gd′), v ↦ Gv ∘ u, and H′ : Hom_P(p, p′) → Hom_B(Fp, Gd′), a ↦ u′ ∘ Fa. Then Hom_{F↓G} ≅ H ↓ H′ by a limit comparison, since a cell of the comma is a pair (a, v) with a filler Gv ∘ u ⇒ u′ ∘ Fa. Its map to Hom_D(d, d′) is the projection of H ↓ H′ to its first input, an instance of the cart template at T′. So the templates call only each other, and the description of distinguished cells passes to every level.
- *(CF-wh).* Whiskering acts on the P-part by whiskering, and on the filler by whiskering and an interchange cell. That cell is `inv`, since composition is a map out of a cartesian product. So `inv` P-parts and fillers are kept.
- *Maps.* The new P-part is the image of the old one. The new filler is composed of the image of the old one and, for θ, the naturality cell of θ at the P-part. That is `inv` when the P-part is. ∎

For the cart statement the maps with a lax cell are read dually, with θ : b G ⇒ G′δ on the second input. That is the form in which θ appears on homs, where the comma is H ↓ H′ and the roles are exchanged.

The case θ covers the two maps used in `k-core-theorem.md`: composition (K° → A) ↓ A → Λ_A, and h : s ↓ S → h*(h s ↓ Z). (The same description of universal cells, at the cores line's commas, was checked in `reviews/invertibility-cores-r6-outgoing-absorption-check-2026-12-22.md` §1.)

## 2. Cells over their two ends

> **Lemma 2.** Let k ≥ 2 and m = k − 1. C_kS → S by the 0-target is `cocart`. At a fixed 0-target it is `cart` over the 0-source. Its fibre over (s, s′) is C_m(Hom_S(s, s′)). For h : S → Z the same holds for E := C_kS ×_{C_kZ} C_mZ, with fibre C_mH ×_{C_mH′} C_{m−1}H′ for H := Hom_S(s, s′), H′ := Hom_Z(h s, h s′), and E → C_kS is preserving in both cases.

*Proof.*
1. Dᵏ is ΣDᵐ, and it is also the pseudo pushout that collapses the two ends {0} ⊗ Dᵐ, {1} ⊗ Dᵐ of I ⊗ Dᵐ to points, up to a relabelling of the faces of Dᵐ. For each numeral k this is a finite computation with free shapes. So with M_S := C_mS and d : S → M_S the degenerate cells,

       C_kS ≃ (S × S) ×_{M_S × M_S} [I, M_S].

   This is d ↓ M_S pulled back along d in the target, so it is `cocart` over the 0-target by Lemma 1 and base change (`former-certificates.md` §3). At a fixed 0-target s′ it is d ↓ (d s′), which is `cart` over the 0-source by Lemma 1.
2. The fibre over (s, s′) is Hom_{M_S}(d s, d s′). A map W into it is a map W ⊗ ΣDᵐ → S with ends s and s′, up to the relabelling. That is a map W ⊗ Dᵐ → Hom_S(s, s′).
3. Let M′ := C_{m−1}Z and N := M_S ×_{M_Z} M′, with d′ : S → N, s ↦ (d s, d h s). By 1 at S and Z, and at m for Z (where M′ = Z if m = 1), and since [I, –] preserves limits, E ≃ (S × S) ×_{N × N} [I, N]. So 1 applies to d′ : S → N. The map E → C_kS is induced by N → M_S and the identities of S, so it is preserving by Lemma 1. Its fibre is computed as in 2. ∎

This is all that T1 of `k-core-theorem.md` uses. No fibration property of a pullback of fibrations is needed there.

## 3. Pullbacks, composites, full sub-objects

> **Lemma 3.** If f₁ : E₁ → F and f₂ : E₂ → F are preserving maps of fibrations over S, then L := E₁ ×_F E₂ → S is `cocart`. A cell of L is distinguished iff both its projections are. So a map into L is preserving iff its two legs are.

*Proof.* Certificate with one template for each variance.
- *Lifts.* A point of (L ↓ S)^♮ is (e₁, e₂, γ : f₁e₁ ≅ f₂e₂, v). For a preserving map f : E → F let α_f(e, v) : ℓ_F(f e, v) ≅ f ℓ_E(e, v) be ε_F at f ℓ_E, composed with ℓ_F(f η). It is `inv` because f ℓ_E(e, v) is distinguished. Put ℓ_L := (ℓ₁(e₁, v), ℓ₂(e₂, v), α_{f₂} ∘ ℓ_F(γ, v) ∘ α_{f₁}⁻).
- *η.* The pair (η₁, η₂), with a comparison over F. The comparison is r_F α_f ∘ η_F f ≅ f η, which is the derived triangle τ_r for F. So η is `inv`, as a cell of a pullback with `inv` legs.
- *ε^♮.* The pair (ε₁, ε₂), with a comparison ε_F f ≅ f ε_E ∘ α_f r_E. This is the pseudo naturality square of ε_F at the arrow f ε_E, with τ_r for E. Naturality cells are `inv` on both legs, so they are `inv`.
- *τ_ℓ.* The composite e has legs ε_iℓ_i ∘ ℓ_iη_i ≅ 1, so it is `inv`. Use (I). This is the step where a compatibility of triangles would otherwise be needed.
- *Distinguished cells.* ε^♮ at a cell is `inv` iff its two legs are.
- *Hom maps.* Hom_L(x, y) ≅ Hom_{E₁} ×_{Hom_F} Hom_{E₂} over Hom_S, by a limit comparison. The maps into Hom_F are preserving, because `dist-pres` holds at every level. So this is the cart template at the pair object. (CF-wh) holds on each leg. ∎

At F := S, where every cell of S is distinguished for 1_S, this gives products over S. So Fib(S), with preserving maps, has finite limits, computed on total objects.

> **Lemma 4.** If p : E → X and q : X → Y are `cocart`, so is q p. A cell of E is distinguished for q p iff it is so for p and its image is so for q.

*Proof.* (q p ↓ Y)^♮ ≅ E ×_X (q ↓ Y)^♮, and r_{qp} is r_p followed by the base change E ×_X r_q along the source. The components of ε_q at the source are `inv`, since r_q ε_q is, by τ_r. So ℓ_q, η_q and ε_q base-change along E → X, after conjugating by these `inv` cells. Put ℓ_{qp}(e, v) := ℓ_p(e, ℓ_q(p e, v)). A composite of two adjunctions with `inv` units has an `inv` unit and the composite counit, whose naturality cells are `inv`. Use (I) for τ_ℓ. The hom map of q p is the composite of the two hom maps, so it is the cart template. A cell is distinguished iff both comparisons in the composite counit are `inv`, and whiskering keeps this. ∎

> **Lemma 5.** Let p : E → S be `cocart`, and E′ := Full(E; e. c(e) ms). Suppose that for a generic point (e, v) of (p ↓ S)^♮ with c(e) ms, the target of ℓ^♮(e, v) also has the marks. Then E′ → S is `cocart`, the inclusion ι is preserving, and a cell of E′ is distinguished iff its image is.

*Proof.* By (FULL-uni) and the hypothesis, ℓ^♮ on (E′ ↓ S)^♮ lands in [I, E′]^♮: its source is in E′ up to η, and its target is by the hypothesis. By (FULL-lift), η, ε^♮ and τ_ℓ restrict. For x, y in E′ the map Hom_{E′}(x, y) → Hom_E(ιx, ιy) is `inv`, by (FULL-lift) at every level. So the hom maps are those of p, pulled back along E′ × E′ → E × E, and the whole (CF-hom) tower and (CF-wh) come from p by base change. ∎

## 4. Cotensors by a groupoid

> **Lemma 6.** Let K be `grpd_1` and p : E → S `cocart` over K × T. Let Π_K E be the object of sections over K, the limit T ×_{K\(K × T)} K\E. Then Π_K p : Π_K E → Π_K S is `cocart` over T, and a cell is distinguished iff the cell of E that corresponds to it is. In particular K\p : K\E → K\S is `cocart`, and K\f is preserving when f is.

*Proof.* Since K is `grpd_1`, the source clause gives K ⊗ W ≃ K × W ≃ W ⊗ K. So K\(–) acts on cells between maps, commutes with [I, –], [I, –]^♮, homs and commas by limit comparisons, and preserves limits. It takes `inv` cells to `inv` cells by (LAM-inv), and (LIFT-inv) gives the converse. So the image under Π_K of ℓ^♮, η, ε^♮, τ_ℓ is data of the same kind for Π_K p. The comparison cell ε^♮ of Π_K p at a cell corresponds to that of p at the corresponding cell, so one is `inv` iff the other is. At a generic pair x, y over T′,

    Hom_{Π_K E}(x, y) ≅ Π_K Hom_E(x(κ), y(κ)),    κ : K,

over T′. So the hom map is the template for cart fibrations, at the base K × T′. This is why the template has families over K × T, and not only constant ones. (CF-wh) holds pointwise. ∎

**The tuples of `k-core-theorem.md`, Lemma 2, item 4.** ℕ is `grpd_1`. The tuples (N, λ, σ : ℕ → Cyl over the constant λ) form ℕ × (Λ_A ×_{ℕ\Λ_A} ℕ\Cyl), read over A through A → ℕ\A. By Lemma 6, base change along A → ℕ\A and Lemma 3 this is `cocart` over A, and transport acts on each entry. Cyl → I × A is preserving (§5), so transport over A keeps the I-part of each entry up to an `inv` cell. The two marks that define Č read only the I-parts and N, so by (S-conj) they are stable, and Lemma 5 applies. So Č → A is `cocart` with its whole tower, and Č → Λ_A is preserving.

## 5. Finite graphs of preserving maps

Let Γ be a finite graph, and D a diagram over it of fibrations E_x → A and preserving maps f_e : E_x → E_y, for the edges e : x → y.

> **Theorem 7.** There are a fibration M → A × ⟦Γ⟧ and a fibration L → A, with the following properties.
> 1. M restricts to E_x at each vertex x, and its transport along each edge e is f_e.
> 2. L is the localisation of M at the distinguished lifts of the edges. It is the colimit of D in Fib(A): preserving maps L → F over A, with their `inv` cells, are families of preserving maps E_x → F with `inv` cells along the edges.
> 3. Both commute with base change along every a : X → A.
> 4. At a point a of A, L_a ≃ colim_Γ (E_x)_a, the pseudo colimit.

**What is not claimed.** That the total object of L is the pseudo colimit of the total objects E_x. (Argued since for pushouts, `localisation-from-descent.md` Corollary C. (LOC-fib) itself is derived there, without this section.) For general A that is the total-space formula, which the spec has by citation. `k-core-theorem.md` does not use it, once its colimits are read in Fib(A). See "Use" below. A second warning: marking only cocartesian *arrows* in the free fibration on colim E_x gives the wrong object, since distinguished 2-cells would not be inverted. So the route through that free fibration (`universe-classifiers-higher.md` §2.3) is not a proof with the rule (LOC-fib) as stated.

*Step 1: A × I is a finite pseudo pushout.* Let P := [I, A], and let n : P ⊗ ⟦D²⟧ → A ⊗ I be the naturality cell of the universal cell A ⊗ I at the generic arrow of A. A map t out of A ⊗ I has mix(A | I) iff it is a pseudo cell, iff t ∘ n is `inv`. (The second "iff" is shown at the end of this step.) A cell P ⊗ ⟦D²⟧ → X is `inv` iff it factors through the collapse P ⊗ σ : P ⊗ ⟦D²⟧ → P ⊗ I, and then it does so uniquely, because σ* is monic. By (×-out), maps A × I → X are the maps A ⊗ I → X with that mark, at every cell level. So

    A × I ≃ (A ⊗ I) ⊔_{P ⊗ ⟦D²⟧} (P ⊗ I).

*The mark needs only n.* [**Gap, 2026-12-23,** `reviews/derive-connections-check-2026-12-23.md` §5: (MIX-intro) takes b with a trailing parameter Y, and the object of arrows below is computed for the last gap only. Open. This section also rests on descent, which is leaving the kernel.] (MIX-intro) asks for its square at a generic arrow of A and a generic arrow b of I, and n is the case b = 1_I. The object of arrows of I is [2], the pushout of two intervals 0 → m → 1 at m, the identity arrow. Over a point of [2] the square is an identity or t ∘ n. Over each of the two intervals b is a connection I ⊗ I → I, and u ⊗ b has a degenerate top cell. So the family of squares there is a pasting of t ∘ n and coherences, and it is `inv`. (LIFT-inv) for the pushout joins the two. This is a finite computation with free shapes.

*Step 2: one edge.* Let f : E₀ → E₁ be preserving over A.
- DESC₀ at the one-arrow shape, unmarked, with datum (E₀, E₁, f), gives Ê → A ⊗ I. Its transport along the universal cell is f.
- Let E′ := n*Ê over P ⊗ ⟦D²⟧, which is the lax colimit of the constant P over (x, y, g, g′ : x → y, α : g ⇒ g′). Let u : P ⊗ I → A be the universal arrow of A, with ends u₀, u₁. By (tr-nat) and (tr-comp) the restriction of E′ along g is tr_u(E₁) ∘ u₀*f, and along g′ it is u₁*f ∘ tr_u(E₀). (In A ⊗ I the generating square at u : a → a′ runs from (a ⊗ e ; u ⊗ 1) to (u ⊗ 0 ; a′ ⊗ e).)
- *κ_α is `inv`.* The two composites lift the two sides of the square n. The naturality cell of λ at λ_u is distinguished by (tr-mark). It runs from f ▹ λ_u after λ, over g, to the lift through u₁*f ∘ tr_u(E₀), over g′. So κ_α is, up to LIFT₁ cells of (tr-lift), the filler that compares f ▹ λ_u with λ_u for E₁. That is the filler of (tr-map) at f. f preserves distinguished cells at every level, so f ▹ λ_u is distinguished, and the filler is `inv` by (tr-cc). This is the only place where "preserving" is used, and it needs all levels.
- So the restriction of E′ is a descent datum for the marking {α}, whose colimit is P ⊗ I. DESC₀ gives E″ → P ⊗ I. The restrictions of (P ⊗ σ)*E″ and of E′ to the unmarked shape agree by an `inv` cell. By DESC₁, whose filler at an `inv` cell is `inv`, (P ⊗ σ)*E″ ≃ E′.
- DESC₀ with all marked, over the pushout of step 1, glues Ê and E″ to M_f → A × I. Its restriction to A ⊗ I is Ê. So its ends are E₀ and E₁ and its transport is f.
- *Preserving maps over A × I and over A ⊗ I are the same,* by restriction. A map over A × I between fibrations is a morphism of descent data for the pushout of step 1. The cells θ for {α} marked and for nothing marked satisfy the same condition, since a cocartesian θ already has an `inv` component at α (`dj-over-l.md` §15.2, item 4). Steps 3 and 6 use this.

*Step 3: the graph.* A × ⟦Γ⟧ is the pseudo colimit of copies of A at the vertices and of A × I at the edges, since products preserve colimits (F8). DESC₀ with all marked glues the E_x and the M_{f_e} to M. This is 1.

*Step 4: M over A.* A × ⟦Γ⟧ → A is `cocart`, as the base change of ⟦Γ⟧ → ⊤ (over ⊤ every map is `cocart`, with the `inv` cells as distinguished cells). By Lemma 4 M → A is `cocart`. Its distinguished cells are those of M over cells with `inv` ⟦Γ⟧-part.

*Step 5: localise.* Let W := ∐_e E_x, x the source of e, and w : W → [I, M]^♮ the family ℓ^♮(z, (1_a, e)).
- *Product-indexed:* the family (a, e) factors through W × I, so (CF-1) applies and the target is the marked cotensor.
- *Vertical* over A, by construction.
- *Stable.* Transport of w(z) along v : a → a′ is the arrow b over (1_{a′}, e) with b ∘ ℓ(z, v) ≅ ℓ(f_e z, v) ∘ w(z). The right side is distinguished over A × ⟦Γ⟧, and so is ℓ(z, v). So b is distinguished, by cancellation, and it is w at the transport of z.

(LOC-fib) gives L := Loc_w(M) → A, `cocart`, with M → L preserving, and commuting with base change. M commutes with base change by (tr-nat) and DESC₁ at `inv` cells. This is 3.

*Step 6: the universal property.* Let F ∈ Fib(A), g_x : E_x → F preserving, and `inv` cells g_y f_e ≅ g_x. These are a cocartesian morphism of descent data from D to the constant diagram F, at each of the gluings above. So DESC₁ gives a preserving map M → F × ⟦Γ⟧ over A × ⟦Γ⟧. It sends w to distinguished arrows over (1_a, e), whose F-part is `inv`. So M → F factors through L. The map L → F is preserving by the functoriality clause of (LOC-fib), with the constant arrows of F as its marking. Two such maps with an `inv` cell between their restrictions to the E_x, compatible along the edges, agree by DESC₂ at `inv` cells and the universal property of the localisation. DESC₂ applies because, for h : L → F preserving over A, the map M → F × ⟦Γ⟧ is preserving over A × ⟦Γ⟧: a distinguished cell of M there is, up to an `inv` cell, a distinguished cell of some E_x whiskered with arrows w, h keeps the first, and h w is `inv`. This is 2.

*Step 7: at a point.* By 3 take A = ⊤. Let C := colim_Γ E_x, the pseudo colimit. Over ⊤ every object is a fibration and every map is preserving. So 2 holds with every object F in place of a fibration, and L and C have the same universal property. This is 4. ∎

**Use in `k-core-theorem.md`.** Colimits of preserving maps over a non-trivial base are read in Fib(A), as the L of Theorem 7.
- *Cyl* (Lemma 2, item 3) is M_g → A × I for the map g : G → Λ_A, with no localisation. Its parts over 0 and 1 are G and Λ_A by 1. The map to Λ_A that is g on G and 1 on Λ_A comes from step 6 before localising. A cell between two points over 0 is a cell of G, since Hom_I(0, 0) ≃ ⊤.
- *Q(L, τ)* (item 5) and *D̄ = Q(D, σ)* (§4, Step 1) are Theorem 7 at the graph with two arrows. Their fibres at points are pseudo coequalisers of the fibres by 4, and T3 is applied there. T3 also holds in Fib(A), by 2, and that is how i*D̄ ≃ D̄ is obtained over X. The maps to Λ_A and to q x ↓ T are preserving by 2.
- *The family 𝒲* of item 5 is product-indexed too. Its arrows are the lifts ℓ^♮ of ℕ\Cyl → ℕ\(I × A) at arrows of ℕ\I with the A-part constant, restricted by FULL to the tuples of Č at both ends. It is vertical over A, since N, λ and the A-part are constant along these arrows. It is stable: in ℕ\Cyl by the cancellation of step 5, and in Č because the marks that define Č are stable.
- *Everything else* that is glued there (K, D^T) is glued by DESC₀ with all marked.

## 6. The iterates over T

> **Lemma 8.** Let i : X → X, q : X → T and an `inv` cell γ : q i ≅ q be given. There is a map ℕ → M_q, n ↦ (iⁿ, γⁿ), into M_q := X\X ×_{X\T} {q}, with `inv` cells (i⁰, γ⁰) ≅ (1, 1), i^{n+1} ≅ i iⁿ, and iⁿ i ≅ i iⁿ and i^{n+n′} ≅ iⁿ i^{n′}, all in M_q. If X lies over ℕ and i over the successor, then |iⁿx| = n + |x|.

*Proof.* M_q is a limit. A map W → M_q is a map g : W ⊗ X → X with an `inv` cell q g ≅ q. Let L_i, R_i : M_q → M_q be g ↦ i g, with cell q i g ≅ q g ≅ q, and g ↦ g i, with cell q g i ≅ q i ≅ q. They are maps, since X\(–) acts on i, q and γ, and precomposition does too.
- *Recursion.* ℕ is initial with a point and an endomap (INIT). The point (1, 1) and the endomap L_i give ℕ → M_q with the first two cells. They lie in M_q, so they include the cells over T.
- *L_i R_i ≅ R_i L_i.* On X\X this is the associativity cell. The two cells over T are pastings of γ, the cell of g and one interchange, and they agree by a coherence. So the cell lies in M_q, and it is `inv`.
- *iⁿ i ≅ i iⁿ.* Both n ↦ R_i(iⁿ) and n ↦ i^{n+1} start at i and commute with L_i, the first by the last item. Uniqueness of recursion gives an `inv` cell between them in M_q.
- *Sums.* For fixed n′ the maps n ↦ i^{n+n′} and n ↦ iⁿ i^{n′} are both the recursion from i^{n′} by L_i.
- *Grades.* n ↦ |iⁿ x| and n ↦ n + |x| are the same recursion in ℕ. ℕ is `trunc 0`, so there is nothing more to compare. ∎

ℕ is `grpd_1`, so ℕ → M_q is a map ℕ × X → X. It can be used at an exponent that is itself a map to ℕ, such as i^{n+|y|} x with y a variable. That is the form used in `k-core-theorem.md` §4.

## 7. What this leaves

- Lemmas 1–6 rest on the certificate format of `former-certificates.md` §1, which is checked. Its soundness is that of the closure certificates.
- Theorem 7 rests on the rules it names: DESC₀, DESC₁ and DESC₂ on cocartesian maps, (FIB-tr) with (tr-mark), (tr-lift) and (tr-cc), (×-out), F8 and (LOC-fib). Step 2 also repairs Lemma L of `dj-over-l.md` §15.2 for this use: the presentation that was "still owed" there is step 1.
- The check looked hardest at step 2 (κ_α is the filler of (tr-map)), Lemma 3's lifts and step 5's cancellation, and found them right. Nothing in this note is open.
