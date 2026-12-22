# R222 beyond pure two-tier L: congruence under heads (ledger S66(c))

*Thread "Extend R222 conservativity to the full kernel", 2026-12-16. Starting point: `reviews/r222-two-tier-2026-12-16.md` §3.3 (Lemma 3.3, opaque heads). Agda: `CaTTExp.Surface.HeadCongruence` (Agda 2.7.0.1, `--safe`, no postulates; independent honesty review in §5). Outbox prompt: `conjectures/answered/semistrict-surface-heads-2026-12-22.md`.*

## 0. Summary

| Point | Status |
|---|---|
| The question, stated for the whole kernel (§1) | ≈ᴷ := ≈_{A,U} (raw-parallel clause (i)) closed under **every** former: head arguments, binder bodies and cone targets, marks. Is K_≈ conservative over K (inhabitation form)? |
| Theorem 2.1: for a **generic head** (no rules beyond (op)), head congruence is **not conservative** | **Agda-checked** for every side condition with head-free endpoints and every mark judgment (`Invariant.no-inhabitant`). The one paper step is the definition of ≈ (w₀ ≈ w₁ gives h[σ₀] ≈ h[σ₁]) |
| Consequence: S66(c) is not a consequence of R222 plus Lemma 3.3. It holds, if it holds, because of the universal properties of the kernel's particular heads | proved (from Theorem 2.1) |
| Proposition 2.3: the existing reduction (`surface-conservativity.md` §2–3, `Surface/Conservativity.agda`, hypothesis (KC): converted terms stay ≈ to the original) **cannot** be met as soon as a type mentions a head at ≈-related arguments | argued |
| Proposition 3.1: a **necessary** condition, invertible cylinder action of each head at ≈-related arguments | proved from conservativity (two lines) |
| §3.2: the necessary condition per former (BREP/limits, DES, Trunc, ⊗ and the closed structure, colim, DESC) | argued at the level of the comparison 1-cell and its inverse; for DES every level at once by fibre uniqueness (§3.4, sketch, independently checked), via Lemma G (Gray form of FHM's whiskering theorem, checked, forward-cell proof); for BREP (Nᴸ_inv) at sketch level for every globular diagram with variable faces (§3.5, checked); functoriality of the actions (§4.2): DES sketch, checked; BREP's invariance under `inv` modifications open from diagram dimension 2 |
| Sufficiency (Conjecture 4.1): R222 + invertible cylinder action of every head ⇒ conservativity for the full kernel | **degenerate as stated** (answered 2026-12-22, `conjectures/answered/semistrict-surface-heads-2026-12-22.md`): its identity condition (C2) does not type at an arrow; with object-valued heads C1 forces nullary heads; free-parameter actions do not suffice for binders. The general Conjecture 4.1′ (§4) is [refuted for closed binders](conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md#researcher-response-filed-2026-12-22) |
| Side finding (the head-free coherence-types item, thread "Forbid heads in coherence types"): the binder kernel's `cattSide` accepted coherences whose endpoints mention heads, which is unsound (a 2-cell π₁ ⇒ π₂ : X × X → X for every X) | Agda-checked; **repaired 2026-12-16** (ledger S69: `cattSide` now has a head-free premise, spec §1.4) |
| Inherited dependence | Everything here that uses R222 in the variable form also needs S66(d) (`reviews/r222-inputs-2026-12-16.md` §8: the raw model-structure input is proved only for the full-support Gray rule) |

## 1. The question

K is the kernel of spec chapters 1–3 and 6–9: two-tier L (chapter 2) with the signature heads of §1.6 (DES and Trunc projections, colimits, ⊗ and the closed structure, the corollas, DESC), the binding former BREP (∀, π, Λ, β, η, cone and their inverses; limits and INIT are notation for it), and the mark judgment of chapter 3.

≈ᴷ is the smallest congruence on raw terms and types that is stable under substitution and contains R222's clauses: (i) w ≈ w′ for raw-parallel words equal in the free {A, U}-algebra, and (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for such pairs. "Congruence" now covers every former: h[σ] ≈ h[σ′] when σ ≈ σ′, and likewise inside binders β, cone targets Φ, bodies of Λ, and the arguments of the comparison cells. K_≈ is K with the conversion rule (t : A, A ≈ B ⊢ t : B), the mark judgment read on ≈-classes.

**S66(c):** for every K-context Γ and K-type B over Γ, if B is inhabited in K_≈, is it inhabited in K?

R222 (with review §3.1 and S66(d)) answers yes when Γ and B are head-free. Review Lemma 3.3 answers yes when every head occurrence is used opaquely: no certificate step is a congruence step inside a head's arguments or a binder body. The open case is a congruence step under a head.

## 2. Congruence under a generic head fails

**Theorem 2.1 [Agda-checked].** Let K_h be the binder kernel with exactly one head h, of arity Γ_h = (x, y : ⋆, f : x → y) and type ⋆, and no rule for h beyond (op). Let the coherence side condition be any one whose accepted endpoints are head-free (hypothesis (HF)), and let the mark judgment be arbitrary. Over
  Γ₀ = (a, b : ⋆, f : a → b, c : ⋆, g : b → c, d : ⋆, k : c → d)
take w₀ = (f;g);k, w₁ = f;(g;k), σᵢ = (a, d, wᵢ) and B = h[σ₀] → h[σ₁]. Then:
1. w₀ and w₁ are raw-parallel (both literally a → d). So w₀ ≈ w₁ by clause (i), h[σ₀] ≈ h[σ₁] by congruence, and 1_{h[σ₀]} : h[σ₀] → h[σ₀] inhabits B in K_≈.
2. B is a K_h-type over Γ₀.
3. No K_h-term has type B over Γ₀.

*Proof of 3.* Colour object terms: h[σ₀] ↦ P, h[τ] ↦ Q for τ ≠ σ₀, every other object term ↦ base. By induction on derivations, every derivable 1-cell between objects has endpoints of the same colour, given a context whose declared 1-cells do. Variables: by hypothesis on the context. Heads: h has type ⋆, so it is never a 1-cell. Coherences: by (HF), a coherence's 0-dimensional endpoints are head-free terms of type ⋆ over a pasting context, hence variables. Pasting contexts are connected, so the substitution sends all their objects to terms of one colour, by induction on the 1-cell components of the substitution. Γ₀ is consistently coloured, and B's endpoints are coloured P and Q. ∎

In Agda (`CaTTExp.Surface.HeadCongruence`): items 1–2 are `Checks` (`w₀-ty`, `w₁-ty`, `h₀-ty`, `h₁-ty`, `id-ty`, `B-ty`, by refl through the certified checker, over `hfSide` = head-free ∧ `cattSide`). Item 3 is `Invariant.no-inhabitant`, which is parametric in the side condition (assuming (HF)) and in the mark judgment. The connectivity lemma is `ps-conn`. Only the definition of ≈ in item 1 is on paper.

**Why (HF) is assumed.** Without it, the binder kernel's variable check accepts coh_{Γ₀, h[w₀] → h[w₁]}, since both endpoints use every variable (`Unsound.unsound-var`; the repaired `cattSide` rejects it, `Unsound.rejected-catt`). Such a coherence is unsound for a generic head (interpret h by any function on 1-cells). Over limits the same check gives π₁ ⇒ π₂ : X × X → X (checked separately, 2026-12-16), false in 𝒦 for X a two-element set. This was ledger S69, repaired 2026-12-16 (spec §1.4 "Head-free types"). Spec §2.2's side condition reads 𝔉-images, which head terms do not have, so the intended L side satisfies (HF), and so does the planned repair of `cattSide`.

**Corollary 2.2.** Conservativity under head congruence is not a formal consequence of R222, (op) and substitution. A proof of S66(c) has to use properties specific to K's heads. The candidates are their universal properties (BREP's Λ, β, η; uniqueness of inverses for DES; the multimap representability of ⊗; contractibility for Trunc). The same colouring refutes S66(c) for any head of K, if one exists, whose kernel rules give no 1-cell h[σ] → h[σ′] for some ≈-related σ, σ′.

**Proposition 2.3 (the existing reduction does not apply) [argued].** `surface-conservativity.md` §2–3 and `Surface/Conservativity.agda` reduce conservativity to (KC): a K-term t : A and a K-type A′ ≈ A give a K-term t′ : A′ with **t′ ≈ t**. Take Γ ∋ z : X → lim_Θ[θ], θ ≈ θ′ with θ ≠ θ′, and A′ = X → lim_Θ[θ′]. Every term ≈ z is z, a word built from z and identities, or a clause-(ii) coherence over such words. Each such term that is K-typable has, literally, the same 0-target lim_Θ[θ] as z: a K-typed word's 0-target is that of its last factor, the identities that can follow z are on lim_Θ[θ], and clause-(ii) coherences have endpoints w[σ], w′[σ] with the same 0-boundary. So (KC) fails. A proof must translate surface terms to kernel terms that are *not* ≈ to them. Those translations differ by comparison cells (Λ of a transported cone, …), and the translation of every dependent type has to carry them along. This is the shape of Winterhalter–Sozeau–Tabareau's elimination of reflection (CPP 2019) and of Hofmann's conservativity of extensional over intensional type theory, here without UIP. So all higher coherence is needed.

## 3. A necessary condition, and where each former stands

**Invertible cylinders.** For a context Δ, write Cyl(Δ) for the context of invertible cylinders on Δ. It contains two copies Δ⁰, Δ¹ of Δ and, for each variable x : A of Δ, a cell x̃ from x⁰ to x¹, "whiskered by the lower cylinder cells", marked `inv`. For an object x, x̃ : x⁰ → x¹. For f : x → y, f̃ : f⁰ ; ỹ ⇒ x̃ ; f¹. Higher levels are conjugated in the standard way (Markakis, *Naturality for higher-dimensional path types*, arXiv:2501.11620; the project's cylinder construction, `specified-cones.md`, `CaTTExp.Binder.Cyl*`). A substitution C : Γ → Cyl(Δ) is an invertible cylinder between its two ends σ⁰, σ¹ : Γ → Δ.

**Proposition 3.1 (necessary) [proved, given conservativity].** If K_≈ is conservative over K at Γ, then for every head h and all K-substitutions σ ≈ σ′ : Γ → Γ_h there is an invertible cylinder from h[σ] to h[σ′] in K: a 1-cell between them if h is an object former, and in general a cylinder cell whose boundary cylinders come from the ≈-related boundaries.
*Proof.* Each cylinder type between h[σ] and h[σ′], with the lower cells chosen as identities in K_≈, is ≈ to a type inhabited by an identity, an identity-of-identity or a unitor. Apply conservativity level by level, and choose K-terms. Invertibility data (inverses and the inverse-law cells) are types of the same kind. ∎

So S66(c) can only hold if every head has an invertible cylinder action at ≈-related arguments. Conjecture 4.1 says this is also enough.

### 3.2 The necessary condition, former by former [argued; level 1 only]

At level 1 the condition asks for a comparison c : h[σ] → h[σ′] with an inverse up to invertible 2-cells. The pure part is available. For raw-parallel w ≈ w′ there are invertible coherence-clause heads w → w′ in K directly (variable form: equal 𝔉-images, full support), marked `inv` by (COH). So σ ≈ σ′ gives an invertible cylinder between σ and σ′ built from coherences, wherever the ≈-steps are at the top of a component. Where a component is itself a head term, the cylinder comes from that head's own cylinder, by induction on head depth.

- **BREP, hence lim, INIT and free objects.** Take the cone π over θ of ∀Δ.Φ(θ). Transport it along the cylinder θ ⇒ θ′ into a cone over θ′, and set c := Λ(β; Φ(θ′); ∀Δ.Φ(θ), transported cone). Build the reverse map the same way. The cells c ; c′ ⇒ 1 and c′ ; c ⇒ 1 come from η (uniqueness of factorizations up to invertible cells) and β (the transported cone of the transported cone is the original up to the cylinder's inverse-law cells). Transport of cones along an invertible cylinder on the diagram is naturality of the coherences that make up cone contexts. That naturality is Conjecture N, settled at every depth for strong-Steiner contexts (ledger C1, S9), together with marks for invertibility. *Which naturality is needed (item (b) of §4, settled 2026-12-16 for strongly loop-free diagrams).* Transporting a cone along a cylinder on θ, with W fixed, is naturality of the cone context's coherences in every variable except the apex. In the join c ⋆ Θ, the set Y of all non-apex cells is up-closed: every cell whose boundary contains a non-apex cell is itself non-apex. For Θ whose free strict ω-category has a strongly loop-free Steiner basis (pasting contexts in particular), Cone(Θ; c) presents ν(c ⋆ λΘ), which is strong Steiner (`specified-cones.md` Prop. 2.5). Conjecture N therefore holds on (c ⋆ Θ)↑Y at every depth (S9; `specified-cones.md` §8 says the same for the lift caps). For diagrams Θ outside that class (non-loop-free computads) this is open, and so is BREP at diagrams of dimension ≥ 2 (S52(b2′)). Only existence is settled: an executable construction is the open RC-oracle item.
- **DES (t⁻ˡ, t⁻ʳ, λ_t, ρ_t).** For t ≈ t′, both marked `inv`, with the coherence e : t → t′ invertible: t⁻ˡ ⇒ t⁻ˡ ; (t′ ; t′⁻ʳ) ≅ (t⁻ˡ ; t) ; t′⁻ʳ ⇒ t′⁻ʳ, which uses ρ_{t′}⁻¹, an associator and λ_t ▷ e. Composing with the comparison between t′⁻ʳ and t′⁻ˡ (the standard two-inverses argument) gives t⁻ˡ ⇒ t′⁻ˡ. It is invertible because every step is. λ_t against λ_{t′} is the next cylinder level, not done.
- **Trunc_n (fill, ctr).** Two fillers of ≈-related parallel pairs in an n-truncated object are compared by fill itself, after conjugating by the coherences. Every level is closed by fill again, so this former satisfies the condition at every level [argued].
- **⊗, \, /, \ᵐ and the corollas.** The arguments are objects. For an invertible A → A′, cut it into the corolla m_{A′,B} and factor through ⊗'s representability (chapter 8 multimap cut): this gives A ⊗ B → A′ ⊗ B, and similarly for the closed structure, contravariantly in one place. Invertibility comes from functoriality of cut up to the multimap cells (S40, open in chapter 8).
- **colim and couni.** Dual to BREP once colim is read as μ(Cocone) (S37(e′)). Until then, couni's coTr premise gives the comparison the same way.
- **DESC (glue, gp, LIFT fillers).** The comparison of glue at ≈-related descent data comes from gp's cocartesian structure and the LIFT fillers. Not worked out.
- **Marks.** Nothing is needed for inhabitation. A K-type that mentions t′⁻ˡ is a K-type only if `t′ inv` is K-derivable. Inside K_≈, mark judgments on ≈-related K-terms agree, because (COH) reads 𝔉-images and ≈-related words have equal images.

### 3.3 DES at higher cylinder levels (item (a) of §4) [argued, sketch]

Level 2 for DES asks for a 3-cell filling the cylinder square of λ: from λ_t to (c ∗ e) ; λ_{t′}, both 2-cells t⁻ˡ ; t ⇒ 1_v. Here e : t ⇒ t′ is the coherence and c : t⁻ˡ ⇒ t′⁻ˡ is the level-1 comparison of §3.2. Semantically such a cell exists because the space of left-inverse data (s, l : s ; t ⇒ 1) of an invertible t is contractible: precomposition with t is an equivalence of homs, and this is its fibre over 1_v. Syntactically, precomposition with t has a quasi-inverse on homs built from t⁻ʳ and ρ_t. Its unit and counit cells are coherences conjugated by λ_t, ρ_t and their DES inverses, which (DES-inv) makes available and `inv`. The required 3-cell is then the image of a coherence under that equivalence, transported back. Level k uses the DES destructors of the level-(k−1) cells λ, ρ, which exist because they are marked `inv`. So the construction is a recursion in which each level calls DES one dimension up, never a circular appeal to the same level. Not written out beyond level 2. Agda encoding not started; the natural home is next to `Binder/DesLaws*.agda`.

For BREP the higher levels follow the same pattern. The level-k comparison of factorizations is Λ on cells applied to the transported level-(k−1) cylinder of cones, and its invertibility data come from η at level k (BREP's comparison cells exist at cell bodies of every level, spec §9.3). This depends on BREP at general diagrams (S52(b2′), (b5′)).

### 3.4 Every cylinder level at once: fibre uniqueness (2026-12-22; revised after the independent check) [DES: sketch, checked; BREP: conditional]

*Independent check: `reviews/r222-fibre-uniqueness-2026-12-22.md`. FHM is Fujii–Hoshino–Maehara, arXiv 2406.13240, **version 3** (2 June 2025), whose numbers are used below. The first draft of this section used numbers two lower, and its proof of Lemma G had a gap, described below.*

§3.3 builds the levels one at a time. Both formers have the same shape, and that gives all levels at once. Each is the fibre, over a fixed cell, of a whiskering or a cone-composition map between homs. Write x ~ y for "joined by an `inv` term". A map of homs that is essentially ω-surjective and essentially ω-injective (FHM Def. 3.1.1–3.1.2) has contractible fibres in the coinductive sense. A contractible fibre is exactly an invertible cylinder action at every level, (C2′) included.

**Lemma G (whiskering by an invertible 1-cell; Gray form) [argument level, checked].** Let u : x → y be `inv` in K over any context, with DES inverse ǔ and witness q : ǔ ; u ⇒ 1. Then u ; − : K(y, z) → K(x, z), and dually − ; u, are essentially ω-surjective and essentially ω-injective. The witnesses are terms.

Each hom of K is a CaTT model, because on one hom L is CaTT (Benjamin–Finster–Mimram, arXiv 2106.04475). So FHM applies inside a single hom. The proof applies it only there and uses **forward Gray cells only**. Put P = (ǔ ; u) ▷ − and E = 1 ▷ − on K(y, z).
- *The key equivalence (∗).* For a cell x of K(y, z) of dimension m ≥ 2, the Gray cell q ⊗ x is an operation head. Its source is C⁻[P x] and its target is C⁺[E x]. Here C^± are nests of whiskerings by q ◁ (0-face) and by cells q ⊗ (lower faces of x), and they depend only on the faces of x. Every whiskering cell is `inv` by (INV-fac), since q is an `inv` factor of positive hom-dimension, and so is q ⊗ x. All of this lies in the single hom K(x, z). So C⁻[P x] ~ C⁺[E x]. For a 1-cell x, q ◁ x : P x ⇒ E x plays this role.
- Whiskering by an `inv` cell inside a hom is essentially injective and surjective (FHM 3.2.7, 3.2.14). So C⁻ and C⁺ are too, layer by layer.
- *Injective.* From u ; x ~ u ; x′, whisker by ǔ and rebracket. The pads are associators within one column, so FHM's padding applies as it stands, and P x ~ P x′. By (∗), C⁺[E x] ~ C⁺[E x′], hence E x ~ E x′, and x ~ x′ by FHM 3.2.6.
- *Surjective.* Given w : u ; v₁ → u ; v₂, whisker by ǔ and pad to w̃ : P v₁ → P v₂. Surjectivity of C⁺ and of E (FHM 3.2.13) gives w̄ : v₁ → v₂ with C⁺[E w̄] ~ C⁻[w̃]. Then (∗) gives C⁻[P w̄] ~ C⁻[w̃], so P w̄ ~ w̃ by injectivity of C⁻. Finally u ; w̄ ~ w by the injective half for ǔ, which is `inv` by (DES-inv).
- Postcomposition is the mirror image, with x ⊗ p for a witness p in the later hom; (INV-fac) is symmetric.

*What was wrong with the first draft.* It replaced each FHM coherence step by "an L coherence composed with `inv` interchangers and their DES inverses". That makes each single generator invertible. It does not make two parallel composites containing such inverses joined by a cell, and FHM's padding needs exactly that, natural in the moved cell. The proof above never forms an inverse interchanger. Its one Gray-specific input is the observation, which was correct, that every mixed generator involved has an `inv` factor.

**Proposition 3.4 (DES, every level) [sketch level, checked].** Let t ≈ t′ be `inv`, with the invertible cylinder (ũ, ṽ, e) between their boundaries and cells, built as in §3.2. Then DES has an invertible cylinder action from (t⁻ˡ, λ_t) to (t′⁻ˡ, λ_{t′}) at every level, and likewise for (t⁻ʳ, ρ_t). At the reflexivity cylinder this action is joined to the reflexivity cylinder by an invertible cell (C2′).
*Proof sketch.*
1. *Reduce to fixed boundary.* Conjugate t′ along ũ, ṽ to t″ : u → v, with an invertible e″ : t ⇒ t″. Conjugation uses whiskering by `inv` cells and interchangers with an `inv` factor only. It is undone at the end in the same way.
2. *Change the base point.* l := (t″⁻ˡ ◁ e″) ; λ_{t″} : t″⁻ˡ ; t ⇒ 1_v is `inv`. Now (t⁻ˡ, λ_t) and (t″⁻ˡ, l) lie in the fibre over 1_v of F := − ; t : K(v, u) → K(v, v).
3. *Fibre uniqueness.* The **surjective** half of Lemma G, on the hom from t⁻ˡ to t″⁻ˡ, applied to λ_t ; l⁻¹ : F(t⁻ˡ) ⇒ F(t″⁻ˡ), gives c : t⁻ˡ ⇒ t″⁻ˡ with F c ~ λ_t ; l⁻¹. That is the level-2 square. The injective half makes c unique up to ~. The two halves alternate at higher levels. c is invertible because F reflects invertible cells: FHM Prop. 3.1.7, from surjectivity, given that F preserves units and composites up to ~, which holds by coherence-case cells inside a hom.
4. *(C2′).* At the reflexivity cylinder, the constructed comparison and the reflexivity one fill the same fibre problem. Comparing them compatibly with their fillers is a lift along F one dimension up (surjective half). ∎

**Proposition 3.5 (BREP, every level) [not established; conditional].** *Claim:* if Φ(θ) ≈ Φ(θ′), with an invertible cylinder between θ and θ′, then BREP has an invertible body action from ∀Δ.Φ(θ) to ∀Δ.Φ(θ′) at every level, with (C2′).
*Argument, given condition (Nᴸ_inv) below.* Write P_θ := π_θ ∘ − : K(X, ∀Δ.Φ(θ)) → Cone(X; θ). Λ at every level gives the surjective half of P_θ, and η at every level gives the injective half (spec §9.3). Transport along the cylinder, T : Cone(X; θ) → Cone(X; θ′), is essentially ω-surjective and injective **if (Nᴸ_inv) holds**. Then c := Λ(T π_θ) and its symmetric c′ satisfy c′ ∘ c ~ 1 and all higher levels by step 3 of Proposition 3.4, with P_θ in place of F. The inverse-law cells of T are coherences composed with the DES data of the cylinder cells.

**(Nᴸ_inv), open.** Over **L**, the coherences of the cone context Cone(Θ; c) are natural along every `inv` cylinder on the diagram, at every depth.
- The first draft cited Conjecture N as "settled for strongly loop-free diagrams". That claims too much. C1/S9 settle N for **plain CaTT**, over pasting contexts and up-closed Y. Over L, spec §5.0 accepts N with objects in Y only with marks.
- The draft's route, "Cone(Θ; c) presents ν(c ⋆ λΘ), which is strong Steiner", is about the **strict quotient**. Over L a strong Steiner strict quotient does not give coherence: the 25-variable context and its cone and cocone cylinders fail ELid₆ (`conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md` §6).
- What is true: for pasting Θ the cone contexts are homwise strong Steiner, so coherence on the cone context itself holds. This does not cover the `inv` cylinder.
- *A candidate proof.* Every mixed generator involving a cylinder cell has an `inv` factor. So the method of Lemma G may apply: forward Gray cells with an `inv` factor, then cancellation inside a hom. This thread works on it; see §3.5.

**What this changes.** DES's part of Conjecture 4.1′ is settled at sketch level, for every level at once, given Lemma G. BREP's part, for every diagram of positive dimension, is conditional on (Nᴸ_inv). §3.5 sketches (Nᴸ_inv) for pasting diagrams; other diagrams are open with S52(b2′). The level-by-level recursion of §3.3 is no longer needed for DES. Agda: Lemma G's levels 1 and 2 in the forward-cell form (level 1 is q ◁ x, level 2 is one interchanger), next to `Binder/DesLaws*.agda`. Owned by this thread; not started.

### 3.5 (Nᴸ_inv): transport of cones along an `inv` cylinder (2026-12-22; rewritten after two independent checks) [sketch, checked]

*Checks: `reviews/brep-transport-2026-12-22.md` (the repair below, and the extension to globular Θ) and `reviews/r222-square-law-2026-12-22.md` §5. The first draft matched the faces of h by "a coherence over the cone context, by ELid". That was the wrong reason. The comparisons chosen at the faces come from Lemma G, so they are not terms over the cone context, and ELid there cannot match them.*

Write T for transport of cones along an `inv` cylinder on the diagram θ. It uses the cylinder cells forward only: T(p)_v = p_v ; ṽ, and T(p)_f = (p_f ◁ ỹ) ; (p_x ▷ f̃), and so on upwards.

**Claim.** T is essentially ω-surjective and essentially ω-injective for every finite globular Θ whose generators have variable faces.
1. *T is a term, one disk at a time.* J_n(k) is the n-transfor cone shape on D^k with the forward cylinder on D^k glued at end 0. Its one new hom has complex Dⁿ ⊗ K, where K is [0,2] ⊗ H with 0 ⊗ H collapsed to a point. K is strongly loop-free and unital, so J_n(k) is homwise strong Steiner. Theorem HSS then gives FULL and ELid on J_n(k). So T at a k-cell is a term with the prescribed faces, unique up to `inv`. Finite test: `tools/researcher-checks/brep-transport-2026-12-22/transport_hom.py`, k ≤ 6, n ≤ 4.
2. *One component.* On a fixed boundary, T is − ◁ ỹ followed by whiskerings by `inv` cells inside one hom, `inv` by (INV-fac). So it is essentially bijective by Lemma G and FHM 3.2.7, 3.2.14.
3. *Changing faces.* This replaces the faulty step. Forgetting the top component is an isofibration on cones: a component can be moved along an `inv` comparison of its faces, by FHM 3.2.14.
4. *Induction.* Add the cells of Θ in order of dimension. This gives a map between towers of isofibrations that is an equivalence on each stage and on each fibre.

Step 1 also closes the dimension-3 gap named in `reviews/r222-square-law-2026-12-22.md` §5. That check asked for ELid on the cone glued to a cylinder, and J_n(k) is exactly that context, one disk at a time, in every dimension. Generators with **compound** faces need T on composite cones, which is naturality of the operations P(coh). That part stays with S52(b2′).

**Every finite Θ, compound faces included (2026-12-22) [sketch, checked by two readers].** `reviews/brep-compound-faces-2026-12-22.md` §§4–5 removes the globular restriction, and my second reading of those sections (below) passes them.
- Let J be the cone at end 0 glued to the `inv` cylinder. Adding the pairs (h¹, h̃) in order of dimension contracts A(J) onto A(Cone(Θ; c)), so ι is a weak equivalence with a retraction r.
- T is a map of algebras φ : A(Cone(Θ; c)) → A(J) with r φ ~ id, built one generator at a time by lifting through r. The faces P_φ(s) are right from the start, because P commutes with substitution.
- The cone at end 1 glued to the same cylinder also contracts. By two out of three, precomposition is an equivalence from cones on θ to cones on θ′ under a fixed cylinder.
- ELid is used only over pasting contexts. The note's old Lemma N step (a), false over the Gray kernel, is not used.

*Second reading (this thread).* I re-derived Steps 1–3 and passed them at sketch level, with two precisions.
- The retraction r needs no explicit formula. ι is a trivial cofibration and every algebra is fibrant, so r exists by lifting id against A(Cone) → 1. The explicit description by reflexivities and ELid over pasting contexts is needed only to see that r preserves the `inv` marks and that (C2′) holds.
- Step 3 reads "cones on θ under a fixed cylinder" as the fibre of the restriction from maps A(J) → B to maps A(Cyl(Θ)) → B. A(Cyl(Θ)) → A(J) and A(Cyl(Θ)) → A(J₁) are cofibrations and B is fibrant, so a weak equivalence A(J₁) → A(J) under A(Cyl(Θ)) induces an equivalence of these fibres.

Both readings rest on the model structure on marked algebras used in `reviews/brep-modification-2026-12-22.md` §3.

**Proposition 3.5, shortened.** Put c := Λ(T π_θ). By β, P_{θ′}(c ∘ −) ~ T ∘ P_θ, using (a) below. P_θ, P_{θ′} and T are essentially bijective on every hom, so c ∘ − is too, and c is `inv`. No c′ is needed. (C2′): T along the reflexivity cylinder is compared with the identity by coherences over the cone shape of one disk, so ELid on that shape gives it. A nonempty bound context Δ is fine for changes of the body, because Lemma G holds over any context. **Changes of Δ itself are not treated** (open; this thread).

**(a) Apex naturality.** x ; T(q) ~ T(x ; q) for x : X′ → X, coherently, and likewise for cells x. Componentwise it is an equal-image coherence, since whiskering by a 1-cell is a strict functor of homs in 𝔉. It needs coherence on J_n(k) with an apex arrow attached. [sketch]

### 3.6 Changes of the bound context Δ (2026-12-22; rewritten after the independent check) [sketch, checked by two readers]

*Check: `reviews/brep-bound-context-2026-12-22.md`. The first draft used (N_Δ), the action of terms over Δ on strong model morphisms, in its step 2. Steps 3 and 4 never used it. Step 4 also gave the wrong reason: T changes θ, but does not compare p[e⁻e] with p. The argument below is the review's. It uses only BREP's own rules and one explicit strong morphism.*

*Third reading (`reviews/brep-transport-lemma-second-reading-2026-12-22.md`): holds at sketch level at every depth.* Its precisions are folded in here:
- At depth ≥ 2 the σ's chosen for N_h may involve lower components N_e of the same layer. So the copy must be ∂N′_h := ∂N_h[N′_e/N_e], σ's included. Only then is r(∂N′_h) = r(∂N_h) literal.
- The copy-side inclusion is also a weak equivalence, so the towers are path objects. That is what "towers model the mapping cells" needs.
- Only σ and N need to be `inv`; M may be directed. With directed modifications the mapping object is a hom ω-category, not a space, and precomposition still acts on it.
- The direction is right: precomposition by φ sends a map out of A(J(Θ)) (a cone at end 0 with a cylinder) to a map out of A(Cone(Θ)) (the transported cone).
- "Lying over" means up to ~, and "up to unitors" means up to whiskering by coherences.
- Whiskering along a general cut j uses FHM. `CaTTExp.Surface.LemmaGLevel1` covers only whiskering by a 1-cell, at the first level.
- Independence of the choices follows from r being essentially injective on homs; ELid is not needed for it.

*Second reading (this thread, 2026-12-22, as an independent reader of the review's §§2–3).* The argument holds at sketch level. I re-derived each step of Lemma 2's chain: β at the identity model, naturality of Q in the apex, β at r with π_s[r] = π_{s∘r}, Q R[r] ~ id, and BREP-cone along m, followed by η and Λ on cells. The left-inverse trick then makes c `inv`. Two points the review leaves implicit, neither of which blocks the argument:
- In Lemma 1, a declared **cell** of Δ needs a component of m that is a cell one level up, compatible with the components already chosen. It comes from the surjective half of Lemma G one dimension up, as for operations.
- Q must be stable under substitution, so that the trick can be applied a second time to c_{r,Q}. It is: R[r] is stable, and the action Φ₁(m) is stable because BREP-cone is a rule in every context.

§3.5 changes the cone target along a cylinder on θ, with the bound part Δ fixed. Here a declaration of Δ changes. Δ and Δ′ have the same sorts and the same declarations in the same order. The type A_d of each declaration may differ from A′_d by ≈. ∀Δ′.Φ′ is assumed well formed.

**Claim.** If every head in the types of Δ and in θ has an invertible cylinder action ((C1), the induction hypothesis), then there is an `inv` comparison c : ∀Δ.Φ → ∀Δ′.Φ′.

1. *Transport of declarations.* Induct along Δ. Replacing an earlier declaration d₀ by e(d₀) in A′_d does not give a type ≈ A_d. Use instead the `inv` cylinder with ends d₀ and e(d₀), which exists because e(d₀) is d₀ conjugated by `inv` cells. The heads' actions on that cylinder and on the ≈-steps give κ_d : A_d → A′_d[e]. This is a substitution e of **conjugation type**: it fixes Γ and the sorts, and sends each declaration to a conjugate of the corresponding one by `inv` cells.
2. *Sections (review Lemma 1).* Every s of conjugation type has a section s⁻ of conjugation type, with an `inv` strong model morphism m : s ∘ s⁻ ≅ id over identity carriers. s⁻ and m are built together along the declarations, by the surjective half of Lemma G and FHM 3.2.14. This avoids building e⁻ from the inverses κ_d⁻, which would need (C3) and (C4).
3. *The comparison.* For s : Δ₂ → Δ₁ of conjugation type, and an essentially bijective R : Cone(W; θ₁[s]) → Cone(W; θ₂) that is natural in W and stable under substitution (T of §3.5 is one), put c_{s,R} := Λ_{Δ₂}(R π_s).
4. *Invertibility (review Lemma 2).* c_{s,R} has a left inverse of the same form, c_{r,Q}, with r := s⁻ and Q := Φ₁(m) ∘ R[r]⁻¹. The proof is π ∘ c_{r,Q} ∘ c_{s,R} ~ Q(π_r ∘ c_{s,R}) ~ Q(R[r](π_{s∘r})) ~ Φ₁(m)(π_{s∘r}) ~ π. The steps use BREP-β, naturality of Q, BREP-β at r, and **BREP-cone along m**, and then BREP-η. Applying this twice makes the left inverse `inv`, so c is `inv`. Higher levels are the same, with W ⊗ Dᵏ in place of W.

**What it depends on.** Lemma G, §3.5 with apex naturality, (C1) for the heads in the types of Δ and in θ, and BREP's own rules. It does not depend on (N_Δ) or on (F2).

**(F1) and (F2) for changes of Δ (2026-12-22) [sketch, checked: the chains are right; add the link from cylinders to (s, R), (C2′), and the corrected coherence reason, `reviews/r222-further-steps-check-2026-12-22.md` §3].**
- *(F1).* Take changes (s, R) : Δ₂ → Δ₁ and (s′, R′) : Δ₃ → Δ₂. Their composite is (s ∘ s′, R′ ∘ R[s′]). It is again of conjugation type, and R′ ∘ R[s′] is natural in W, stable under substitution and essentially bijective. For a model t of Δ₃, this chain joins π_t ∘ c_{s′,R′} ∘ c_{s,R} to π_t ∘ c_{s∘s′, R′∘R[s′]}:

  π_t ∘ c_{s′,R′} ∘ c_{s,R} ~ R′[t](π_{s′∘t}) ∘ c_{s,R} ~ R′[t](π_{s′∘t} ∘ c_{s,R}) ~ R′[t](R[s′∘t](π_{s∘s′∘t})) ~ π_t ∘ c_{s∘s′, R′∘R[s′]}.

  The steps use BREP-β for c′, naturality of R′ in the apex, BREP-β for c, and BREP-β for the composite. At the generic model, BREP-η and Λ on cells then give an `inv` cell between the two maps.
- *(F2).* A cell between changes (s, R) ⇒ (s₁, R₁) consists of an `inv` strong model morphism m : s ⇒ s₁ and an `inv` modification R ⇒ R₁ over the cone action of m. Together with BREP-cone along m, it gives an `inv` cell R π_s ⇒ R₁ π_{s₁}. Λ on cells (W ⊗ D¹ for W) turns this into c_{s,R} ⇒ c_{s₁,R₁}. Higher cells are the same with W ⊗ Dᵏ.
- *Coherence.* In mapping-space form, BREP's universal property says that maps W → ∀Δ.Φ are equivalent to cones at the generic model, by Λ with β and η, at every level. All comparisons above are chosen in such mapping spaces, between maps whose cones are joined by `inv` cells. So the space of choices is contractible, and the associativity, unit and higher coherences of (C3)–(C5) follow as in §4.3.
- *Uses.* BREP's rules, §3.5's T (for R), Lemma 1 (sections), and stability of the R's under substitution. It does not use (N_Δ).

**(N_Δ), for the record (review §4).** It is proved from BREP-β and BREP-cone for cones out of an object over Γ. It is also proved for κ : S → S′ when S and S′ satisfy the target condition, via the bound context Δ, w : Y → S(X). For other sources (coproducts, X ⊗ X), it would need a span translation of every head. Nothing in S66 needs it.

**Agda.** `CaTTExp.Surface.BREPBoundContext` (`--safe`, no postulates) checks Lemma 2's chain from BREP's rules taken as an interface, 1-truncated: c′ ∘ c ~ 1. It also checks the conclusion, that two left inverses in a row give an inverse. Lemma 1, the essential bijectivity of R, and the fact that c′ is again of the form c_{s,R} are hypotheses. Independent honesty review passed (PR 1284).

**Open.** (F1) and (F2) for changes of Δ (this thread).

## 4. The open statement

**Conjecture 4.1 (sufficiency).** Let T be CaTT_G (variable form, with `inv` marks and DES) extended by heads, each of which has an invertible cylinder action: a term h̃ over Cyl(Γ_h) whose type is the cylinder from h[ι⁰] to h[ι¹], marked `inv`, and which is the identity cylinder up to invertible cells on degenerate cylinders. Then ≈_{A,U} (raw-parallel), closed under all formers, is conservative over T in every finite context and degree, given R222 for the head-free part.

By Theorem 2.1 some hypothesis on heads is needed, and by Proposition 3.1 the level-wise version at ≈-related arguments is necessary. So Conjecture 4.1 is the natural sufficiency statement. It would give S66(c) once each former's cylinder action is constructed at all levels (§3.2 does level 1). The prompt `conjectures/answered/semistrict-surface-heads-2026-12-22.md` asks for Conjecture 4.1 in this generality, or for a counterexample with cylinder-functorial heads. Its fallback is the same statement with the identity condition strengthened to a full coherent functor structure on cylinders.

**Conjecture 4.1′ (restated 2026-12-22 after `conjectures/answered/semistrict-surface-heads-2026-12-22.md`).** As 4.1, with three changes. (C2′): h̃ composed with the reflexivity cylinder ρ_{Γ_h} (built from coherences: unitor comparisons f ; 1 → 1 ; f, and so on upwards) is joined to the reflexivity cylinder at h by an invertible cell. The literal all-identity tuple does not type. Binders: an action on changes of the **body**, not only on free parameters. Signature: closed under actions, so that the heads used in actions also have actions, which by the dimension-raising lemma forces unbounded dimensions. The kernel's formers are of this kind: BREP's Λ on transported cones is a body action (§3.2), and its comparisons exist at every level. Owner: thread "Settle what the surface may identify".

**Round 2 (2026-12-22).** The [square of closed bodies](conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md#researcher-response-filed-2026-12-22) refutes 4.1′ as a general sufficiency claim for both relations. Actions on the four sides admit different transports around the square. In the empty context three corner 2-cells paste by conversion, while a weight invariant excludes a raw 2-cell at the fourth corner. This uses the per-comparison body action in the [question](conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md). The specific BREP and DES rules are analysed in §4.2.

### 4.2 Successive changes: functoriality of the actions (2026-12-22; corrected after the independent checks) [DES and BREP: sketch, checked; higher forms of BREP open]

Round 2 (`conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md`) shows that one comparison for each change of body is not enough. **Corrected statement** (`reviews/r222-square-law-2026-12-22.md` §2). The first draft said that any two composites of changes with the same ends give joined comparisons. That is false: for DES, c_e ~ c_{e′} holds exactly when e ~ e′. What the actions must satisfy is:
- (F1) composition: c_{e₁} ; c_{e₂} ~ c_{e₁ ; e₂};
- (F2) cells between changes: e ~ e′ implies c_e ~ c_{e′};
- the higher forms of both, coherently.

Then, if e₁ ; e₂ ~ e₃ ; e₄, the two composite comparisons are joined. That is the square law, with its hypothesis. The hypothesis is free in the round-2 example and wherever the changes come from conversion: there the changes are coherences between ≈-related words, and two such composites with the same ends are joined by a coherence.

**Proposition 4.2 (DES) [sketch, checked].** DES's comparisons satisfy (F1), (F2) and their higher forms. *Sketch.*
- c₂ : t′⁻ˡ ⇒ t″⁻ˡ is a lift along − ; t′, while c₁ and c₁₂ are lifts along − ; t. The step relating them, which the first draft omitted, is the interchanger of c₂ with e₁: c₂ ▷ t ~ (t′⁻ˡ ◁ e₁) ; (c₂ ▷ t′) ; (t″⁻ˡ ◁ e₁)⁻¹. It is `inv` because both factors are.
- With the defining equation (1) of each comparison, (c₁ ; c₂) ▷ t is the right side of (1) for e₁ ; e₂. The injective half of Lemma G then gives c₁ ; c₂ ~ c₁₂.
- (F2): if c_e ~ c_{e′}, cancelling in (1) and Lemma G give e ~ e′, and conversely.
- Higher levels: take lifts together with their witnesses. Every sphere in the fibre of − ; t then has a filler, by the surjective half one dimension up, so the comparisons form a coherent functor.

**Proposition 4.3 (BREP) [sketch, checked, every dimension; every finite diagram by §3.5's last paragraph].**
- *(F1)* holds at sketch level (`reviews/brep-transport-2026-12-22.md` §5). Both c_D ∘ c_C and c_{C·D} are Λ of transported cones. T_D T_C ~ T_{C·D} by ELid on the cone glued to two stacked cylinders. That context is homwise strong Steiner by step 1 of §3.5, with [0,3] in place of [0,2]. The proof also uses (a) of §3.5 and β (`reviews/r222-square-law-2026-12-22.md` §4).
- *Apex naturality (a)* holds at sketch level in every dimension, for cells x too (`reviews/brep-square-law-2026-12-22.md` §3). An apex m-cell tensors the homs with D^{m−1}, so the context stays homwise strong Steiner.
- *(F2)* holds at sketch level in every dimension, for every finite globular diagram (`reviews/brep-square-law-2026-12-22.md` §4, checked in `reviews/brep-modification-2026-12-22.md`). It needs T_C ~ T_{C′} for parallel cylinders joined by an `inv` modification M. Theorem HSS cannot be used here: from dimension 2 the context with M is not strongly loop-free (`tools/researcher-checks/brep-transport-2026-12-22/modification_hom.py`). The argument uses instead that M is `inv`.
  - Every whisker around C′_h is by a component M_e or by the Gray cell e · M_y. This is proved for every k, with closed formulas, so (INV-fac) applies.
  - Each pair (C′_h, M_h) is therefore added by a weak equivalence. The algebra deformation-retracts onto J_n(k), with C′ sent to C and M to the reflexivity modification.
  - So the comparison needs ELid only on J_n(k).
- **The higher forms are open.** From disk dimension 3, cells between two modifications have no directed faces, in either lax direction (`reviews/brep-modification-2026-12-22.md` §5, all sign choices checked). So the forms must be stated with inverse cells. The review proposes a form whose contraction works at every level: N_h : M_h ~ tr(M′_h), with tr the transport between the homs of M_h and M′_h. That proposal is not checked. What remains is to show that the cells between comparisons arising from (F1), (F2) and (C2′) have this form (this thread). A reduction is sketched in §4.3.

### 4.3 Higher forms of BREP's (F1) and (F2) (2026-12-22; rewritten after the independent check) [sketch, checked by two readers]

*Check: `reviews/brep-higher-forms-2026-12-22.md`. The first draft's step 2 said that the only whiskers around M′_h are components of N. That is false. Gray cells e · N_y occur, and from disk dimension 3 so do inverses of N and coherences. What the argument needs is that every whisker is `inv`. The review proves this at every depth by a transport lemma that does not list the whiskers. The first draft's step 1 is right as a definition of N, not as a consequence of its typing. Its step 4 needed two repairs.*

**Transport lemma (review §2).** Let r : A → A₀ be a weak equivalence of algebras that is the identity on objects and preserves and reflects `inv`. Let S and S′ be spheres in A with r(S) = r(S′). Then there is a map tr from fillers of S′ to fillers of S. It is a nest of whiskerings by `inv` cells, so it is essentially bijective (FHM 3.2.7, 3.2.14), and r(tr x) ~ r(x) up to unitors. *Proof:* by induction on the face dimension j. Lift the unitors joining r(S_j^±) and r(tr_j S′_j^±) to `inv` cells σ_j^±, and conjugate at cut j.

**The higher cells.** Let the tower built so far retract onto the stack. Add a second copy M′ of the last layer M. At each h, ∂M_h and ∂M′_h have literally the same image under the retraction. So the lemma gives tr. **Define** N_h : M_h ~ tr(M′_h). The pair (M′_h, N_h) is then added by a deformation retract, by `reviews/brep-modification-2026-12-22.md` §3 with W = tr. This does not depend on the disk dimension, the lax direction or the depth. For disks of dimension ≤ 2, the directed formulas give the same notion of N up to `inv`. In general, any other choice of the σ's is joined to this one by ELid on a stack.

**Mapping-space form (review §3).** Assemble T over the whole diagram as one map of algebras φ : A(Cone(Θ)) → A(J(Θ)). The review built it one disk at a time, which needs Θ globular. Since 2026-12-22, §3.5's Step 2 builds φ for every finite Θ, compound faces included, by lifting through the retraction (`reviews/brep-compound-faces-2026-12-22.md` §5). Cylinders, modifications and all cells between them in an algebra X are the cells of the space of maps A(Cyl(Θ)) → X with fixed ends. (F2) and all its higher forms then say that T is a map of these spaces, which holds by precomposition with φ.
- (F1), the bracketings and the mixed cases come from contractibility of the space of maps from A(Cone(Θ)) into the algebra of a stack, with fixed restriction to Θ and fixed 𝔉-image. That space is contractible by FULL and ELid, one disk at a time.
- Apex naturality: attaching apex arrows or cells tensors the homs, so they stay strong Steiner.
- (C2′): the reflexivity cylinder is a substitution J_n(k) → Cone(D^k), not a retraction. So the comparison uses ELid on the **cone shape of the disk**, or on the shorter stack when some cylinders are reflexivities.
- Every comparison chosen so far goes to a cell with identity image: the N because r(N) is a coherence, and the σ's by construction.

**Conclusion [sketch].** BREP has a coherent action on cylinders for every finite diagram (globular since the first readings; every finite Θ since `reviews/brep-compound-faces-2026-12-22.md` §§4–5, checked by two readers, §3.5). With Proposition 4.2, DES and BREP both satisfy the hypothesis of Conjecture 4.1″, for bodies changed over a fixed bound context. Not covered: (F1) and (F2) for changes of Δ (§3.6). Compound faces are covered since the extension in §3.5.

*Third reading (`reviews/brep-transport-lemma-second-reading-2026-12-22.md`): holds at sketch level at every depth.* Its precisions are folded in here:
- At depth ≥ 2 the σ's chosen for N_h may involve lower components N_e of the same layer. So the copy must be ∂N′_h := ∂N_h[N′_e/N_e], σ's included. Only then is r(∂N′_h) = r(∂N_h) literal.
- The copy-side inclusion is also a weak equivalence, so the towers are path objects. That is what "towers model the mapping cells" needs.
- Only σ and N need to be `inv`; M may be directed. With directed modifications the mapping object is a hom ω-category, not a space, and precomposition still acts on it.
- The direction is right: precomposition by φ sends a map out of A(J(Θ)) (a cone at end 0 with a cylinder) to a map out of A(Cone(Θ)) (the transported cone).
- "Lying over" means up to ~, and "up to unitors" means up to whiskering by coherences.
- Whiskering along a general cut j uses FHM. `CaTTExp.Surface.LemmaGLevel1` covers only whiskering by a 1-cell, at the first level.
- Independence of the choices follows from r being essentially injective on homs; ELid is not needed for it.

*Second reading (this thread, 2026-12-22, as an independent reader of the review's §§2–3).* The transport lemma holds at sketch level. The induction starts because r is the identity on objects, so spheres with equal images have equal objects. Each σ_j^± exists because r is a weak equivalence between fibrant algebras, so cells between images of parallel cells lift up to ~, and the lift is `inv` because r reflects `inv`. At j = 0 the σ's are 1-cells, so the cut-0 composites are whiskerings, which the Gray kernel allows. The mapping-space form is precomposition by a map of cofibrant algebras into fibrant ones, so it acts on cells of every dimension.

**Conjecture 4.1″ (coherent actions).** As 4.1′, with every action a coherent functor on cylinders, body changes included. In mapping-space form (`reviews/brep-higher-forms-2026-12-22.md` §3), each head's action is precomposition with one map of algebras from its cone shape to its cylinder-glued shape, so it is a map of the spaces of cylinders, modifications and higher cells. That means (F1), (F2) and their higher forms, together with (C2′) for degenerate cylinders. Round 2's §7 shows this is not necessary for conservativity. The [round 3 answer](conjectures/answered/semistrict-surface-heads-r3-2026-12-22.md) (filed and verified 2026-12-22; second check pending) refutes sufficiency for binders with computed result types. A path in the bound scope permutes two parameters. Every raw loop fixes them, while a loop typed by conversion exchanges them. This works even with contractible action choices. Sufficiency for result types built solely by instantiating a fixed expression in the body, and for the particular kernel, remains open. The answer's §6 gives a sufficient criterion by labels. For the kernel, condition 1 holds. Condition 2 holds for the template binders (FULL, SUB, BREP for a fixed bound context), and is open for the computed shapes Cone, Tr and Desc^μ, whose chosen fillers on join contexts must be label-equal (`reviews/semistrict-surface-heads-r3-2026-12-22.md` §4). Condition 3 is open: raw comparisons with identity label between any two label-equal raw parallels. The verification section of the filed answer gives the two missing steps, normal forms for labels and labels coarse enough to absorb the action cells. Proposition 4.2 says DES has such an action. BREP has (F1), (F2), apex naturality and their higher forms at sketch level for every finite globular diagram (§4.3).

**Agda (standard 9).** `CaTTExp.Surface.ClosedBodySquare` (`--safe`, no postulates, Agda 2.6.3) encodes the round-2 counterexample:
- the weights;
- the row and column rules for every pair of bodies, including other loops and line coherences;
- separation for a syntax of closed 2-terms (action squares, the d's, equiweight generators, the unmarked heads (5), whiskering, vertical composition, inverses), hence no term at L₀(a₀) ⇒ R₀(a₀);
- the weights of U and W, which differ;
- the surface chain.

Paper steps: that this syntax contains every closed 2-term of the answer's T, and equal weight for the generators that `eqw` admits (for the marked heads (4), the induction over their arguments). Independent honesty review passed 2026-12-22 (PR 1247). `CaTTExp.Surface.LemmaGLevel1` (`--safe`, no postulates) checks Lemma G at the first level, for arbitrary 2-cells. The setting is a category of 2-cells up to ~ in which only α, ρ, η and λ need to be invertible, and interchange is assumed only with an invertible factor. For t with tˡ, η : 1 ⇒ t ; tˡ and λ : tˡ ; t ⇒ 1, right whiskering − ▷ t is then injective and surjective on 2-cells up to ~. No triangle identity is used. The levels above the first and the mirror case are not encoded. The general form was written by the reviewer of the first version, and it passed an independent honesty review (PR 1284). `CaTTExp.Surface.DESComposition` (`--safe`, no postulates) checks the first level of Proposition 4.2: (F1) c₁ ; c₂ ~ c₁₂ from the three defining equations (1) and the interchanger of c₂ with e₁, and (F2) in both directions. The 2-cells are a groupoid up to ~, whiskering is functorial and interchange holds up to ~, and Lemma G's injective halves are parameters. Only (tˡ, λ) is treated (not the mirror (tʳ, ρ)), and the comparisons are assumed to exist (existence is the surjective half of Lemma G). Higher levels and changes that move u and v are not encoded. Independent honesty review passed 2026-12-22 (PR 1260).

**In-house next steps (this thread):**
- (a) the higher cylinder levels: DES done at sketch level by fibre uniqueness (§3.4, checked); BREP's (Nᴸ_inv) at sketch level for every finite diagram (§3.5, checked by two readers); open: the higher forms of BREP's (F1) and (F2) (§4.2); changes of the bound context Δ at sketch level (§3.6, checked by two readers); Agda for Lemma G levels 1–2 and for DES's (F1);
- (b) ~~check that the chapter 5 cone contexts are strong-Steiner~~ done for strongly loop-free diagrams (§3.2); open for other diagrams;
- (c) try the WST-style translation of §2.3, with heterogeneous cylinder witnesses in place of ≈, using R222 only at pasting-context level.

### 4.4 The label criterion for the kernel's formers (2026-12-22) [sketch, unchecked]

Round 3's §6 (`conjectures/answered/semistrict-surface-heads-r3-2026-12-22.md`) proves conservativity from three conditions on a relation of labels. The independent check (`reviews/semistrict-surface-heads-r3-2026-12-22.md` §4) adds 2′: side conditions of rules depend only on labels. Here is where each condition stands for the kernel's formers: DES, BREP and its instances INIT and the limit rules, DESC, FULL and SUB.

**Which labels.** Condition 1 forces the labels to identify pure expressions on a tree with equal 𝔉-image. Condition 3 forbids them from identifying anything that has no marked comparison. In the Gray kernel, the interchanger of cells in adjacent homs is a non-invertible generator, and an `inv` cell in the free strict ω-category on a Steiner complex is an identity. So labels taken from strict ω-images (as in RC, spec §5.1) are too coarse. The labels must be read off Gray images. The candidate is L_G, the least congruence stable under substitution that contains:
- ≈;
- pure expressions on strong-Steiner contexts with equal Gray image;
- the action cell of each former at a cylinder of identity label, identified with the identity (the reviewer's §5 relation);
- the heads H_{Q,B,l} of coTr_n chosen for coherences with equal Gray image (below).

**Condition 2 for templates: holds.** FULL, SUB and BREP for a fixed bound context use the body only by substitution, and DES has no binder (verification section of the filed round-3 answer).

**Condition 2 for Cone(Γ; c): reduced to one lemma.** P (spec §5.4.2) commutes with substitution literally: P(s[σ]) = P(s)[Cone(σ)], by induction on s, since Cone(γ ∘ σ) = Cone(γ) ∘ Cone(σ) on each generator. So a congruence step of L_G is carried by congruence. A generic step s[σ] ~ s′[σ], with s, s′ pure on a strong-Steiner Σ and equal Gray image, reduces to P(s) ~ P(s′) on Cone(Σ; c). This is a strong-Steiner context, as a join of strong-Steiner complexes (Ara–Maltsiniotis). P(s) and P(s′) are pure. Their types have equal labels by induction on dimension. So what is needed is that their Gray images agree.
- *Strict ω version: holds.* π(P(t)) = c ⋆ π(t), the join cell, by induction on t. For a variable this is the definition. Π(Q, B) is a cell of c ⋆ Q of dimension dim B + 1. If dim B = dim Q, this is the top dimension, where the chain complex of the join of two contractible complexes has no cycles, so a cell is fixed by its boundary, and c ⋆ π(c₀) has that boundary. If dim B > dim Q, both are identities. Then substitution: the strict functor induced by Cone(γ) agrees with c ⋆ π(γ) on generators.
- *Gray version: holds (checked 2026-12-22, `reviews/semistrict-surface-heads-r4-prompt-2026-12-22.md` §2).* In two-tier L the heads of coTr_n are chosen with prescribed canonical 𝔉-image (`unified-engine.md` §5.3, 'Definition of coTr_n(Γ; c) in two-tier L'), and Cone is the odd dual at n = 0. So J_G holds by definition for pasting Q. The image is also determined by the boundary, by acyclicity of the hom complexes. The earlier text follows. *Lemma J_G, as first stated.* The Gray image of P(t) is the component at ⟦t⟧ of the generic lax cone in 𝔉_G(Cone(Σ; c)). The same steps go through once the Gray image of Π(Q, B) is shown to be determined by its boundary, that is, once Hom(c, y) in 𝔉_G(Cone(Q; c)) has no two parallel distinct cells in the dimension of Π.

**Tr_n and Desc^μ.** Both are computed from Γ by the same pattern. Tr_n iterates the cylinder of the cone. Desc^μ starts from the Gray cylinder Γ ⊗ D¹ (spec §5.3, literally functorial in substitutions), then substitutes γ and adds marks and the cocartesian structure. So condition 2 reduces to J_G and its analogue for templates on Q ⊗ D¹. The image of a cylinder component is π(t) ⊗ e, and the same top-dimension argument applies. **Condition 2 for Desc^μ (2026-12-22) [sketch].** It holds by the first of the two reasons for J_G in `reviews/semistrict-surface-heads-r4-prompt-2026-12-22.md` §2. The cells of Γ ⊗ D¹ over a coherence are chosen with the canonical 𝔉-image, and the Gray functor induced by a substitution carries the generic cylinder over Q to the one over its target. So the image of the cylinder component of t is the component at ⟦t⟧, which depends on ⟦t⟧ alone. Steps 2–4 then preserve labels. Substituting γ is a congruence. The marks sit at variable positions of the shape. The cocartesian structure is a template, made of heads applied to variables of the shape. The second reason (uniqueness for any choice) would need the homs of Q ⊗ D¹ to be acyclic, with the cylinder cell of an operation in top degree. The degrees match: that cell has hom degree 1 + Σ dim T_i, which is the top degree. Acyclicity is not computed. It is not needed for the kernel, whose choices are canonical. The cocartesian structure is given by heads applied to variables of the shape, so it is a template. In two-tier L, coTr_n is a decoration by heads H_{Q,B,l} chosen once by prescribed-boundary FULL. Two coherences with equal Gray image get distinct heads. So L_G identifies them, and condition 3 at that point is a comparison between two FULL choices with the same boundary. FULL's uniqueness cells supply it.

**Condition 2′, rule by rule [sketch].**
- *Positivity and the cone-target condition (BREP).* These are conditions on which object formers surround X. Since 2026-12-22 they include the INIT repair (`kernel-soundness.md` §34.5): the source of an `inv`-marked operation satisfies the target condition. That condition is of the same kind. Object terms on a tree are variables, so L_G identifies objects only by congruence through the same formers. The conditions are therefore label-invariant.
- *Correction (2026-12-22, same review §3): FULL-mark and SUB's term hook are not label-invariant.* They match a composite ending in ι. With p = u ; ι, the equally labelled p ; 1_L does not match, so c(p) is `inv` and c(p ; 1_L) need not be. 2′ for them needs the second alternative (preserved by the translation), or a rule closed under ≈. Boundary correction in the criterion's proof whiskers points in exactly this way. **Repaired 2026-12-22:** the shared matcher now skips an identity last factor. It already read only the last factor, so every bracketing was accepted, for SUB too (its hook calls the same matcher after the whisker). So both rules are invariant under A and U on composites of maps (spec §6.8, Agda `Binder/Comprehension`, stability in `Binder/ComprehensionLaws`).
- *Marks.* Coherence marks are read off 𝔉-images. Declared marks are fixed. Actions of `inv` cylinders are `inv` by (C1). So the `inv` premises of DES and DESC (θ cocartesian), and BREP-mark, are label-invariant.
- *DESC-univ.* A condition on μ alone.
- *Admissible diagram shapes.* The spec admits every finite Γ for cones. The checkers accept narrower classes that are syntactic (S77(r)). That is a checker restriction, not a rule, and it does not enter 2′.

**Condition 3: open, and it is the remaining content.** Stated for the kernel, it is a **cylinder lemma**: two raw substitutions σ, σ′ into any raw context whose components have equal labels are joined by a raw `inv` cylinder of identity label. Componentwise comparisons are not enough, since a cylinder needs its cells to fit the squares over the comparisons of their boundaries. The natural proof is by induction on the context and on terms:
- pure parts by (H0);
- heads by their actions on the cylinder of their arguments;
- binders by their body actions;
- the fit of squares by (F1), (F2) and their higher forms (§§4.2–4.3).
The steps not yet available are (F1) and (F2) for changes of Δ (§3.6), the higher forms over Desc^μ, and the induction itself. The round-4 prompt asks for this lemma, or for conservativity directly, over exactly the kernel's signature or the largest class of formers that contains it.

### 4.5 Toward condition 3: induction on label normal forms (2026-12-22) [checked: fails for these labels; see §4.6]

> **Check (2026-12-22, `reviews/r222-further-steps-check-2026-12-22.md`).** Condition 3 is false for the semantic labels, and for any labels satisfying condition 1. With α : 1_f ⇒ 1_f, the self-braiding of α is a raw loop with identity label, and no cell joins it to the identity (Hopf element of π₃(S²)). R222 needs p ≈ q, not equal image. The labels have to be finer. Also: removing collapsed action cells needs (C3) and (C4), and DESC's action is not derivably `inv` at a partial μ. Conservativity itself is not refuted.

Condition 3 asks for a marked raw comparison of identity label between any two literally parallel raw terms p, q with p ~ q in L_G.

**Why the naive induction fails.** An induction on the generation of p ~ q passes through intermediate terms that need not be raw-typed, or parallel to p. That is the typing-by-conversion problem the criterion was meant to remove. So the induction has to run on a normal form of the label, not on a chain.

**The cylinder lemma is equivalent, not a reduction.** Let σ, σ′ be raw substitutions with componentwise equal labels. Build the cylinder between them variable by variable, in declaration order. At a variable x, the two sides of the cylinder type are σ(x) and σ′(x) whiskered by the cylinder cells already built. Those cells have identity label, so the two sides have equal labels, and condition 3 one dimension up gives C_x. Conversely, condition 3 is the cylinder lemma on a disk. So the two are proved together, by induction on dimension and on the size of terms.

**The plan.** Assume condition 3 below dimension n, and take n-terms p, q.
1. *(N1) Normal forms.* Orient the generators of L_G:
   - A, U and D₀ on words: confluent and terminating up to size 7, `tools/researcher-checks/whisker-distribution-2026-12-22/confluence.py`;
   - pure expressions on strong-Steiner contexts to a canonical representative of their Gray image;
   - action cells at label-trivial cylinders to identities;
   - FULL-chosen coTr heads to one representative.

   The normal form of a term is then a word over **atoms** h[σ] (heads, binders, destructors) whose arguments are in normal form. Needed: confluence and termination of the union. Not done. The four parts interact only where an atom's argument contains a word, which is where congruence acts.
2. *(N2) Same atoms.* If p and q are words over the same atoms with equal normal form, abstract the atoms as variables. Clause (ii) of ≈ gives an `inv` coherence of identity label when the abstracted context is a pasting context. For other contexts it needs (H0) in a strong form: label-equal raw-parallel pure terms over any finite context are joined by a **marked comparison of identity label**, not only by some inhabitant. There is evidence for this strong form. `conjectures/answered/semistrict-surface-conservativity-r2-2026-11-25.md`, Response 5, property 2, proves it for tags, the strict E-values on positional trees, for S ⊆ {A, U} and the variable rule: "literal parallel raw terms with equal tags have raw comparisons both ways whose tags are those of the respective identities". Those tags play the role of labels, and its property 1 is condition 2 for heads with generic types. To check: that the Gray proof of record (R222) gives the same with Gray images in place of E-values, and with D₀ added.
3. *(N3) Atoms with equal labels.* For atoms h[σ], h[σ′] with σ ~ σ′, use h's action on the cylinder σ ⇒ σ′. That cylinder comes from the cylinder lemma, by induction on size, since σ is smaller. Its cells have identity label, so the action has identity label by the definition of L_G. Binders use their body action, and condition 2 makes the bound telescopes match.
4. *(N4) Words with changed atoms.* Given comparisons a_i → a′_i of the atoms, a word w gives w[a] → w[a′] by the naturality of coherences (spec §5.2, N), which is a coherent action of a pure term. Its label is the identity by the second generator of L_G.
5. *(N5) Boundaries.* Each step's comparison has the right boundary only up to label. Correct it with condition 3 below dimension n, by whiskering, as in the proof of the criterion.

**Status.**
- Steps 3–5 use only what §§4.2–4.4 give: coherent actions of DES and BREP for every finite diagram, and naturality N.
- Still open there: (F1) and (F2) for changes of Δ (§3.6), DESC's actions, and FULL's and SUB's actions, which follow from their universal properties.
- The open ingredients are (N1), the union being confluent, and the strong form of (H0) in (N2).

These are what the round-4 prompt asks for in a different form. If they hold, condition 3 follows for the kernel.

**Update (2026-12-22): (N1) without confluence, and the strong form of (H0) [sketch, unchecked].**
- *Semantic labels instead of a rewriting system.* Define the label of a term as its image in a free Gray-enriched computad. Build it by induction on dimension.
  - The generators are the variables of the context and the **atoms**.
  - An atom is a head, destructor or binder application, identified by its head and the labels of its arguments and bodies.
  - The action cell of a former at a cylinder whose cells all have identity label is sent to the identity on the label of h[ι⁰C].
  - A pure term goes to its image in the free Gray-enriched category on these generators.

  This is an equivalence by construction, so no confluence is needed. It is a congruence and stable under substitution, because evaluation in a free Gray-enriched category is functorial. It contains A, U and D₀, since whiskering by a 1-cell is a strict functor of homs. It identifies pure expressions on trees with equal 𝔉-image. On the strong-Steiner contexts used for Cone and Desc^μ it agrees with L_G, because the chosen cells have their canonical images there (§4.4). So these labels can replace L_G in conditions 1–3. The rewriting check of (N1) is then needed only for a decision procedure, not for the proof.
- *The strong form of (H0) for {A, U}.* R222 (`conjectures/answered/semistrict-surface-conservativity-2026-11-24.md`, Response 222) returns a raw inhabitant k of p → q by prescribed-boundary lifting of the surface value. For p ~ q that value is the converted identity, so k has identity image in 𝔉 of the context, with atoms abstracted as variables.
  - *Corrected after the check (`reviews/r222-labels-strong-h0-2026-12-22.md`, F1–F4).* The homs of a free Gray-enriched category on a computad are free strict ω-categories (Ara–Lucas 2020), and a cell there is an identity iff its top generator content is zero. Content is additive under composition. So in a composite with identity image, every **top-dimensional** factor has zero content. This does not hold for whiskers: 1_α ∗₀ g is an identity for any g.
  - *"Identity image ⇒ `inv`", by induction on size.* In the coherence case this is (COH-inv). In the operation case, for example an interchanger with an identity argument, each top factor g[γ] has zero content, by additivity. On Gray atoms content is multiplicative, so some positive-dimensional factor has zero content. That factor is `inv` by induction, so (INV-fac) and then (OP-inv) apply. Collapsed action cells are `inv` by (C1). Whiskering preserves `inv`. So k is `inv`.
  - *Label.* The label is the image by definition, so k has identity label without further argument.
  - *Collapsed action cells first (F3).* R222 treats atoms as generators, but the labels collapse action cells at identity-label cylinders. So before (N2) applies R222, each collapsed action cell in p and q is replaced by an identity, through the (C2′) cell of its former. That needs (C2′) for DES (§3.4), BREP (§§3.5, 4.3), and DESC, FULL and SUB. For the last three, (C2′) is the reflexivity case of the contractibility arguments in "Further steps" below: the action at the reflexivity cylinder and the identity are both maps whose composite with ι, or whose restriction R_μ, is joined to the same map, so ε/η or the essential injectivity of R_μ joins them by an `inv` cell.

  So (N2) holds for {A, U} in every finite context. For D₀: the wide {A, U, D₀} argument (`reviews/whisker-distribution-wide-2026-12-22.md`) is the AU construction of `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md` with one factor changed. AU also returns by lifting at prescribed faces, cell by cell, with the strict value preserved (review §§2–3: "its lifting step … applies cell by cell"). So the positivity argument applies unchanged, and (N2) holds for {A, U, D₀} at the same sketch level as that review.
- *What remains for condition 3.* Steps (N3)–(N5) with these labels:
  - the actions of DESC, FULL and SUB, from their universal properties;
  - (F1) and (F2) for changes of Δ;
  - the check that the naturality cells of (N4), taken at cylinders of identity label, have identity label. They do if the reflexivity substitution sends N's image to an identity, which is the (C2′) statement for coherences.

**Further steps (2026-12-22) [sketch, unchecked].**
- *Naturality cells at identity-label cylinders.* N(w; C), for a pure word w over a pasting context Q, is a coherence over Cyl(Q). Its label at C is its 𝔉-image in Cyl(Q), pushed along the strict functor that sends each cylinder cell to the identity, because C's cells have identity label. That image is a cell from the label of w to itself in 𝔉(Q). Q is a pasting context, so its homs are loop-free Steiner, and an endo-cell there is an identity. Substitution then carries this to the actual context. So (N4)'s cells have identity label.
- *FULL's and SUB's actions.* These are given by the universal property, as for BREP.
  - For an `inv` cylinder L̃ : L⁰ → L¹ with bodies c⁰, c¹ joined by a body change, the action on Full is ⟨ι ; L̃⟩. Its premise c¹(w ; ι ; L̃) is `inv`, by transport of the mark along the body change, which (C1) makes `inv`.
  - Coherence: two choices are compared by ε and η, which are `inv`, and the higher clauses (ι full on cells, in horn form) give the comparisons in every dimension.
  - SUB is the same with ⟨–⟩ at Sub. Its premise is transported cell by cell, since whiskering by `inv` cells preserves `inv`.
  - Contractibility of the choices is the universal property itself: maps into Full or Sub with a fixed composite with ι form a contractible space, because ι is a monomorphism up to `inv` cells, being full on cells and wide respectively.
- *DESC's actions.* For a cylinder of descent data e⁰ ⇒ e¹, the action is the lift v : glue(e⁰) → glue(e¹) over S given by DESC_{k+1} at θ := the transported comparison R glue(e⁰) ≅ e⁰ ⇒ e¹ ≅ R glue(e¹). Coherence: R_μ is an equivalence on the relevant data (DESC_{k+1} at every k gives essential surjectivity and injectivity on cells). So any two lifts with the same restriction are joined by an `inv` cell, and so on upwards. This is the same mapping-space argument as §4.3, with R_μ in place of the retraction r. When μ leaves a variable unmarked, the cocartesian condition on θ is a mark condition, and it is met because transport preserves cocartesian lifts.
- Left for condition 3: (F1) and (F2) for changes of Δ (§3.6), and an independent check of all of §4.5.

### 4.6 Plain labellings: the two obvious ones fail, a candidate between is open (2026-12-22, corrected after the prompt check) [argued]

*Thread "Settle what the surface may identify", after `reviews/r222-further-steps-check-2026-12-22.md` (PR 1526). Corrected after `reviews/semistrict-surface-heads-r5-prompt-2026-12-22.md` §3 (PR 1537). The first version said that no plain labelling works, which the obstructions do not show. Its example for labels = ≈ was also wrong.*

**The braiding loop is not a counterexample.** ℓ lives in the context (X, C : ⋆, f : X → C, α : 1_f ⇒ 1_f) and uses no heads. (H0) holds for head-free terms in every finite context (R222 for {A, U}, the AU construction for D₀). So T_≈ inhabits no head-free type over that context that T does not. In particular it inhabits no type that only a contraction of ℓ would inhabit. Directly: ≈ does not contain interchange inside a hom, so ℓ is ≈ at most to the interchange coherence at σ, which is not ≈ 1. A counterexample in 𝒦 would need a congruence step inside a head or a binder body. None is known.

**The two obvious labellings fail condition 3.**
- *Image labels are too coarse.* They identify ℓ with 1 (the check, §1).
- *≈ is too fine.* Let d be the unary composite on the 1-disc. Over a point x, put a = (1_x ; 1_x) ; 1_x and b = 1_x ; (1_x ; 1_x). Then d(a) ≈ d(b), but no raw cell d(a) → d(b) is ≈ to an identity (`conjectures/answered/semistrict-surface-conservativity-2026-11-24.md`, Response 43). The associator a → b itself *is* ≈ 1, by clause (ii). The invariant is the multiset of literal arguments of the unary disc heads, read at top positions.
  - *D₀ keeps this invariant.* D₀ rewrites f ∗₀ (a ∗ₖ b) with k ≥ 1, so the term has rank ≥ 2. It duplicates only the 1-cell f, which sits at no top position. The clause-(ii) coherences for D₀ pairs are on arities that are not discs. So the multiset is unchanged, and Response 43's argument holds with D₀, as the prompt check says.

**A candidate between them (from the prompt check).** L* is the least labelling that contains ≈ and gives coh_{Δ, p → q} the label of 1_p whenever p and q are parallel pure terms on a pasting context Δ that already have equal labels. It is stable under substitution because the clause is stated at the tree. It joins d(a) to d(b) as condition 3 asks.
- *ℓ.* Its interchange factor is the coherence of a tree whose two ends are not label-equal there. The ends become ≈-equal only after substitution, so the clause does not apply, and nothing visible makes the factor ~ 1. To prove that ℓ stays apart one needs a model that is strict for A, U and D₀, sends coherences with label-equal ends to identities, and keeps interchange inside a hom weak. 𝔉 does not qualify, because its homs are strict. In low dimensions Gray-groupoids are such models (strict associativity and units, weak interchange). They model all homotopy 3-types, and in them the self-braiding of a 2-cell on an identity is not an identity. This is evidence, not a proof.
- *Condition 3 for L* on pure terms is a known open problem in the literature.* The pure part of L* is the Gray and D₀ analogue of Catt_sua's equality restricted to endo-coherence removal. For Catt_sua, Rice's thesis (arXiv:2502.17068, §4.5.2, "Towards generalised rehydration") states exactly this property: the globular set of Catt terms equal to t, with cells equal to identities, is contractible. Rice proves it over pasting contexts, by single coherences, and leaves it open in general contexts. Rice's obstruction is the scalar case, α : 1_x → 1_x with α ∗₀ 1_x reducing to the unary composite of α, which is where Eckmann–Hilton arises. So condition 3 for L* in general contexts is at least as hard as an open problem stated there, and it would give general rehydration for that equality.
- *Condition 2 for Cone* needs P(s) ~ P(s′) for s ≈ s′, which L* does not contain. Adding those pairs and their coherences is the open part named in the check of PR 1526, §1.

**The proof-relevant alternative.** R222 does not label. It lifts the surface value at prescribed faces, cell by cell, and carries the comparison cell along. In that form ℓ and Response 43 are both harmless, since no comparison is asked to be ≈ 1 or ~ 1. Rice's contractibility is the labelled form of the same induction, so the two routes meet in the same open step. The ingredients in place are: the actions with (C1)–(C5) where established (§§3.4–4.3); the cancellation lemma (r4 response §§3–4, both sides at every cut, for an `inv` (i+1)-cell); the (C2′) table of the check of PR 1526, §4.

**DESC at a partial μ: settled.** The action on an `inv` cylinder θ is derivably `inv` at every μ. This is the R_μ instance of (LIFT-inv) (spec §9.2, `marks-soundness.md` §11.2 (i)), which uses that R_μ is mono, so no tower arises. (DESC-cc) gives the mates at a cocartesian θ that is not invertible.

**Decision.** This is not clearly progressing in house. The step left on both routes is the general-context contractibility, which is open in the literature already for plain Catt_sua. Under rule 12 it goes to the outbox as round 5 (`conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md`, checked and corrected in PR 1537). In house the items of the PR 1526 check's §6 continue: removing action cells with (C3) and (C4); DES's composite action; the three additions to §3.6 and the change of Θ; the FULL and SUB reasons; DESC for changes of γ.

### 4.7 What round 5's 𝒦 leaves out, and whether a yes to Q1 extends (2026-12-22) [argued; checked with fixes, `reviews/r222-omitted-rules-check-2026-12-22.md`]

*Thread "Settle what the surface may identify", at the coordinator's request after the second collapse test (PR 1555).* `conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md` asks Q1 for a signature 𝒦 smaller than the kernel. Below is what it leaves out, and whether a proof of Q1 would carry over. The tests are the ones a proof of Q1 has to pass anyway:
- the former needs an action (C1)–(C5) on its arguments;
- its side conditions must be invariant under ≈, or met by evidence along the comparison cells that the proof produces (condition 2′ in the prompt's item 5);
- any computed result type needs condition 2.

Two facts are used throughout.
- *(O) The object skeleton is ≈-invariant.* The generators of ≈ (A, U, D₀, clause (ii)) relate cells. An object position (an object argument of a former, or an object variable at such a position) is changed only by congruence, which keeps the tree of object formers and object variables. A unit law such as 1_x ; f ≈ f removes an object from an *arrow* term, never from an object position. So side conditions that read only object positions are ≈-invariant: positivity, `acc`, purity, "groupoid" read off `grpd_k`.
- *(E) Mark premises that accept evidence transfer.* If a premise "t `inv`" may be met by evidence, and the proof of Q1 gives an `inv` comparison between t and its replacement t′, then conjugation gives evidence for t′. Mark premises that only accept the bare judgment do not transfer in general, because the judgment is read off syntax. FULL-mark before its repair is the example.

| Left out of 𝒦 | Extends from a yes to Q1? | Why |
|---|---|---|
| (DESC-tr): base change along Y → ‖Y‖_{n+1} is an equivalence, for Y a groupoid, with n-truncated fibres | **easily** (corrected, F1) | Its result type is a template. Both premises are data: "Y groupoid" is the `grpd_1` retract datum (S78), and "n-truncated" is a telescope (S74). The actions transport data. DESC-tr's action is its own map clause applied to the transported family. It is not truncation plus DESC, since DESC's action is only for a fixed γ. |
| (LOC-fib), fibrewise localisation | **with two additions** (F2) | The localisation is a finite pushout, a BREP instance (spec §9.7). The premises ν, τ, σ are `inv` cells, which the actions transport only as evidence. Spec §9.2 now accepts evidence there (added 2026-12-22; sound, since evidence denotes an invertible cell). The clause also concludes Fib(C)-data (ℓ^♮, unit, ε^♮, the CF-hom tower), and those need actions. These should come from the clause's own functoriality clause applied to the transport, together with uniqueness of adjoint data. **Open, SID:** write this out. |
| Entry marks `grpd_k` on sorts | **easily**, with a check (F3) | `grpd_k` on an object is a datum, a retract s_C : C → C^{≃k} with ε_C `inv` (spec §3.10, ledger S78), which the actions transport as data. On a unary OP the premise is the relative judgment p♭ grpd_k on a map term (spec §3.10). It is closed under composites with `inv` maps, hence under identity factors and rebracketing, and (BASE) accepts evidence. **To check:** that closure under `inv` factors is stated, not only for declared maps. |
| Entry marks `ps` | **easily** (update below) | `ps` is syntactic and not closed under conjugation, but every premise that reads `ps` accepts the evidence form `t ps by conj(θ; e_θ, e′)`: (PS-fac), (OP-ps), FULL's mark premises at ms ∋ ps (spec §3.7), and (BASE)'s base part (spec §9.3). So (E) applies. |
| Gap marks mix(P\|Q) | **with multimaps** | They mark multimap entries only (spec §9.3), so they go with the last row. |
| Nested signatures (PAR): μΔ in the sources of Δ′ | **needs BREP at changes of Δ** (F4) | The side condition `acc` reads object positions (O). But the computed types use S(h) = rec, so they need rec's coherence in h, and BREP's coherent action at changes of Δ, which Q1 does not yet have (§3.6: (C1), (C2′) and the comparison for composites only). |
| Sorts over bases, with (BASE) | **own argument** | (BASE) asks that t_Δ satisfy the marks of Δ, by the judgment *or with evidence*, so (E) covers the premise. What is new is the companion data. Every operation into a based target carries a companion cell over T♭, and leg and cone types are taken over the base. These are **computed** result types, from T and the p_i, so condition 2 is needed for them, as for Cone. The candidate: T♭ and T(p) are built from object positions (O), so they depend only on the skeleton, and the companion's type is a template in T(p). This looks routine, but it has not been written. |
| Multimap entries (E2), list apices (E1), ⊗ of objects | **own argument** | A second judgment, with planar substitution as a term former and slot laws as cells. The proof needs actions for the slot action ⟪L, g, R⟫, for ⊗ and for the residuals, and those actions use the slot laws' coherence. That coherence is open (ledger S40). ≈ also has to be extended to multimaps, and the prompt's ≈ does not say how. |

**Update (same day): sorts over bases [argued].** The entries are (SORT) X, p : X → B; (OP) d : S → T with d° : d ; T(!) ≅ s; and (CELL) r with r° : r ▹ T(!) ≅ β (spec §9.3).
- *The computed part is T(!).* It is the action of the limit-type object T on the map ! from the generic model to t_Δ, computed by recursion on T. By (O), T's skeleton is ≈-invariant. What ≈ can change are the arrow terms of T's limit diagrams, which are parameters θ of BREP instances. So T(!) and T′(!) for T ≈ T′ are joined by BREP's action at a change of θ with Δ and Θ fixed. That action is coherent (§§3.5, 4.2, 4.3).
- *Corrected by the check (F5): three more changes move T(!).* (i) The base-model terms d♭, β♭ change under ≈, and with them ! and T(!). Comparing those needs the coherence of BREP's cone rule in the model morphism, not a change of θ. (ii) Fixed objects inside T change through their own heads' actions. (iii) Leg and cone types over B, through the cotensor over B, are not treated. (iv) The companion side-condition cells ε : s[t] ≅ d♭ (spec §9.3, PR 1578) are part of the signature's data and enter T(!) for later entries. So BREP's action must also cover a change of ε, an equivalence of base models that is unique up to a contractible choice (`reviews/companion-and-loc-evidence-check-2026-12-22.md`). **Open, SID.**
- *s.* Spec §9.3 asked for s[t] = d♭ literally, which its own example S(!) ; d♭ does not meet (F6). Corrected 2026-12-22: an `inv` cell s[t] ≅ d♭, bare or by evidence, with S(!) ; d♭ as the canonical choice.
- *Marks.* The base-part premises accept evidence, so (E) applies.

So the extension to sorts over bases is not done. Besides BREP's action at changes of θ, it needs (i)–(iii) above. The collapse-relevant conditions, purity and (BASE), read object positions or accept evidence.

**Multimaps, after (SLOT-coh) (PRs 1472, 1524).** Planar substitution is a term former whose laws are instances of one coherence former. ⟪L, α, R⟫ for an `inv` α in any slot is an instance, together with its functoriality and the naturality of the laws in α, and every higher coherence between them is an instance too. This gives the slot action on an `inv` cell in one slot, with its coherences. It is not yet the full (C1)–(C5) (F7). Varying all slots at once needs interchange instances. (C2′) at ρ is a separate instance. Multimap cylinders are not defined yet, see (d). What remains:
- (a) BREP's action with a list apex (E1). Λ must be natural in each slot of the apex with `inv` comparisons in all dimensions. The fixed-Δ argument of §4.3 carries over if (higher) holds slotwise.
- (b) Whether the gap-mark premises mix(P|Q) accept evidence.
- (c) That ⊗ and the residuals are BREP instances, so that their actions are BREP's.
- (d) The surface ≈ for multimaps. I would keep ≈ as it is, with slot actions as heads, so no new generator is needed.

(a)–(c) were asked of the chapter 8 thread. Its answers (2026-12-22):
- (c) is **settled**. U ⊗ V := μ(X, m : (U, V ▸ X)) and I are initial models, and the residuals are BREP with an empty bound part and a list apex (spec §8.0). Their actions are BREP's.
- (a) is **open**. The actions need Λ only at `inv` cylinders. The lax Λ on cells, which exists for A\C only, is not needed. Λ's naturality at `inv` cells in each apex slot is not stated anywhere. Chapter 8's owner expects it to follow from BREP's (higher) clause read with (SLOT-coh)'s `inv`-cell action, but has not checked this (ledger S40(e4), S52(b)).
- (b) is **settled** (spec §8.1, PR 1587; `reviews/mix-evidence-2026-12-22.md`). A mix(P|Q) premise may be met by evidence `!`, intro(e), conj(θ; e_θ; m) or cut(m; s), with the same forms one level up. A rule whose mix premise is met by evidence then concludes by evidence. So (E) applies, with conj carrying the mark.

So multimaps extend once (a) is written and multimap cylinders are defined (F7).

**Working order while round 5 is out.**
1. Sorts over bases: (i)–(iii) above.
2. (LOC-fib)'s Fib(C)-data actions.
3. (PAR) and sorts over bases both need BREP's coherent action at changes of Δ (§3.6's missing (C3)–(C5)).
4. Multimaps: (a), (b) and multimap cylinders, with the chapter 8 and groupoid-core threads.
5. ~~`ps`~~ (evidence form accepted everywhere).

### 4.8 BREP's action at a change of the diagram context Θ (2026-12-22) [sketch, unchecked]

*Item 6 of the r5/r6 prompts lists this as not established, and the r6 reading names it as the likeliest place for 𝒦 to fail (e). The rules are spec §9.3 as of PR 1731: η, naturality in W and the (cone) cells for Φ ≠ X_i are derived.*

**What a change of Θ is.** BREP's cone target is Φ = (Θ, θ). Congruence of ≈ in context parameters gives ∀Δ.(Θ, θ) ≈ ∀Δ.(Θ′, θ′) when Θ ≈ Θ′ and θ ≈ θ′. Here Θ and Θ′ have the same variables and marks, and their boundary terms are pure and ≈. They are rewritten by instances of A, U and D₀. Since the boundary terms differ, the identity on variables is no substitution between Θ and Θ′.

**Claim.** BREP has a coherent action (C1)–(C5) at changes of Θ, indexed as follows. A *weak identity* σ : Θ ⇝ Θ′ is a substitution Θ′ ⊢ σ : Θ that sends each variable t to K⁺_t ; t′ ; K⁻_t, where t′ is the variable of Θ′, and the K's are `inv` composites of coherences joining σ applied to t's boundary to t′'s boundary. The action is indexed by weak identities and the `inv` cells between them, just as BREP's action at a change of θ is indexed by `inv` cylinders.

**Construction.**
1. *Weak identities exist.* Each rewrite step u ≈ u′ is an instance, at some subterm, of an axiom whose pattern lives on a pasting context Q: three composable cells for A, a cell and an identity for U, a whiskering for D₀. Its two sides have the same image in 𝔉(Q). So they are joined by an `inv` coherence on Q, substituted. Congruence inside the subterm uses the cylinder action of coherences. Composing along a derivation of u ≈ u′ and working in order of dimension gives the K's. A weak identity σ′ : Θ′ ⇝ Θ is built the same way, and σ ∘ σ′ and σ′ ∘ σ are joined to the identities by `inv` cylinders, by (DES)'s laws on the K's.
2. *Restriction along a substitution is literal.* P commutes with substitution (item 6), so σ induces a substitution Cone(σ) : Cone(Θ; c) → Cone(Θ′; c) over c. It sends p_t to P(σ(t)), and P(K) for a coherence K with identity image is joined to an identity on Cone(Q; c), which the prompt's fullness on cone shapes over pasting contexts allows. The cone π_X ∘ Cone(σ) is a cone over σ[θ′] with shape Θ, so R_σ := Λ_Δ(π_X ∘ Cone(σ)) : ∀Δ.(Θ′, θ′) → ∀Δ.(Θ, σ[θ′]).
3. *The change of θ that remains is the checked case.* σ[θ′] and θ are substitutions into the same Θ. They are joined by an `inv` cylinder whose cell at t is the conjugate, by the K's, of a cell θ(t) → θ′(t). That cell is supplied by the induction hypothesis of a conservativity proof (≈-related arguments are joined by `inv` cells), as for every other congruence step. Transport along it is §3.5 (Nᴸ_inv), checked for every finite Θ, compound faces included.
4. *The action.* J_σ := (transport of step 3) ∘ R_σ, from ∀Δ.(Θ′, θ′) to ∀Δ.(Θ, θ). It is `inv` with evidence: J_{σ′} is a two-sided inverse up to Λ on cells applied to the transfors of step 1, whose components are P of `inv` cylinders. That gives (C1), and (C2′) is the case σ = the identity, where every K is an identity.
5. *(C3)–(C5).* Composition: Cone(σ₂ ∘ σ₁) = Cone(σ₂) ∘ Cone(σ₁) literally, and the transports compose by §4.2. A cell Ξ : σ ⇒ σ̃ between weak identities is an `inv` cylinder on Θ′ at fixed shape, and it acts by §3.5 again. The higher forms are §4.3's precomposition with φ, run at the shape Θ. No new contractibility is used beyond §4.3's, which rests on FULL and ELid one disk at a time.

**What is not shown: the choice of σ.** Two derivations of Θ ≈ Θ′ give two weak identities σ, σ̃. The action is coherent *given* a cell Ξ between them. Such a Ξ exists when the K's of the two derivations are joined. They are parallel `inv` composites of coherences over Θ′ with the same 𝔉-image. When Θ′ is not a pasting context, that is the general-context contractibility of §4.6, open already for Catt_sua (Rice, thesis §4.5.2, with a scalar α : 1_x → 1_x as the obstruction). Two consequences:
- (e) as the r6 prompt states it holds for BREP at changes of Θ. The prompt indexes actions by cylinders, and here weak identities with their cells play that role. Coherence across *different* σ for one pair Θ ≈ Θ′ is not part of (e).
- A conservativity proof that picks one σ per ≈-pair needs the choice to be well defined up to cells. That is condition 3 of §4.5 again, applied to the boundary terms of Θ. So the change of Θ adds **no new obstruction**. It meets the same general-context contractibility that every route has met (§4.6, Decision).

**No counterexample from a free choice here.** The r5 mechanism needs a chosen cell with no relation to a second one (item 9). Every cell in steps 1–5 is a lift with its comparison, a coherence, or (DES). A loop of ≈-rewrites of Θ gives, through J, an automorphism of ∀Δ.Φ. That automorphism is the image under Λ of the corresponding loop of K's, so it is trivial exactly when that loop is joined to the identity. In 𝒦 no rule or result type reads J, since by (c) result types depend on pure terms only through their image. So a non-trivial loop of this kind would not give an inhabited T_≈ type without a T inhabitant: T_≈ identifies the *objects*, and T has J.

*Owner:* this thread (SID). An independent check is wanted.

### 4.9 DESC's action at changes of γ and of Γ (2026-12-22) [sketch, unchecked]

*The other gap of item 6: "any action for changes of … γ", and by the same token of the index context Γ. The rules are spec §9.2 as of PRs 1639, 1644 and 1671.*

**Change of γ (fixed Γ, μ).** Take γ ≈ γ′, with an `inv` cylinder C : γ ⇒ γ′ supplied by the induction hypothesis.
1. *Bases.* S := colim^μ_Γ[γ] is BREP at the cocone target, so C gives an equivalence s_C : S → S′ by §3.5.
2. *Fibrations.* Base change along s_C⁻ˡ sends Fib(S) to Fib(S′). The total space is a pullback, and ℓ^♮, η, ε^♮, τ_ℓ and the CF-hom data of the pullback are lifts through pullback's universal property, with their comparisons. *Assumed, to be checked:* this base change is derivable for the half-adjoint data at every CF-hom level. A cocartesian fibration pulled back along any map is cocartesian semantically, and the data are lifts, so I expect it to be.
3. *Descent data.* Desc^μ(Γ; γ) and Desc^μ(Γ; γ′) differ by substitution at the end Γ × {1} (step 2 of the construction). So C acts on descent data by transport along C at that end, and keeps every mark, since marks are `inv` and transport preserves `inv`. Write e_C for the transport of e.
4. *The action.* glue(e_C) and the base change of glue(e) are two objects of Fib(S′) whose restrictions R_μ are joined to e_C by `inv` cells. DESC_{k+1} at k = 0, applied to the composite `inv` θ, gives an `inv` cell v between them. This is legitimate at every μ: θ is `inv`, so it is cocartesian. So the action is a lift with its comparison, and (C1) and (C2′) hold.
5. *(C3)–(C5).* Two lifts of one θ are joined by the lift one dimension up (r6 (b)). So composites, cells between cylinders and all higher forms come from DESC_{k+1} at higher k, with §4.2 and §4.3 for the base part. These are the same arguments as for gp(e) itself.

**Change of Γ.** Take Γ ≈ Γ′, with the marks equal. As in §4.8, choose a weak identity σ : Γ ⇝ Γ′. The Gray cylinder Γ ⊗ D¹ and steps 1–5 of Desc^μ commute literally with substitution (step 1). So σ induces a substitution Desc(σ) from Desc^μ(Γ′; γ′) to Desc^μ(Γ; σ[γ′]). Over a conjugated variable σ(v) = K⁺ ; v′ ; K⁻, the datum is E_{v′} composed with the data over the coherences K, which step 1 chooses on Q ⊗ D¹. Over d ≥ 2, the single boundary identification of PR 1671 is carried along, because Desc(σ) is a substitution. The colimits change by BREP's action at a change of Θ (§4.8), since the cocone context is computed from Γ. What remains is a change of γ, as above. The choice of σ is the same open point as in §4.8.

**Conclusion.** With §4.8, every item that item 6 lists as "not established" reduces to the following:
- §3.5's transport (checked);
- lifts with their comparisons, which give the coherence by r6 (b);
- the base-change assumption of step 2;
- and, for well-definedness across choices of weak identity, the general-context contractibility of §4.6.

The last of these is the one obstruction every route has met, and r6 asks it as Q1/Q2. No free choice appears, so the r5 mechanism has nothing to act on. *Owner:* SID. An independent check is wanted, together with §4.8.

## 5. Agda and its review

`src/CaTTExp/Surface/HeadCongruence.agda`, in `Everything.agda`. It type-checks with Agda 2.7.0.1 under the library's `--safe`, about 2 s. An independent reviewer (2026-12-16) found it **honest**: no postulates or pragmas; `no-inhabitant` quantifies over all derivations with the side condition and marks as real parameters; (HF) is the only hypothesis and is satisfied by `hfSide`; the Checks run in the same kernel and certify derivations through the certified checker; the signature is exactly one generic head (`HeadSpec` with `Pure.∅`). Non-blocking points, all fixed: a check that was labelled as B's well-formedness was really the identity's (renamed `id-wf`, B's is `B-ty`); the header now says the conclusion uses the paper step; the instance with fixed `varMark` is no longer described as "every mark judgment"; and the header records that (HF) is a design choice, not forced by soundness.

The head-free repair of `cattSide` landed (ledger S69): `Unsound` now checks that the variable check alone accepts the term (`unsound-var`) and the repaired `cattSide` rejects it (`rejected-catt`).
