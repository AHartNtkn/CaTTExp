# R222 beyond pure two-tier L: congruence under heads (ledger S66(c))

*Thread "Extend R222 conservativity to the full kernel", 2026-12-16. Starting point: `reviews/r222-two-tier-2026-12-16.md` §3.3 (Lemma 3.3, opaque heads). Agda: `CaTTExp.Surface.HeadCongruence` (Agda 2.7.0.1, `--safe`, no postulates; independent honesty review in §5). Outbox prompt: `conjectures/outbox/semistrict-surface-heads.md`.*

## 0. Summary

| Point | Status |
|---|---|
| The question, stated for the whole kernel (§1) | ≈ᴷ := ≈_{A,U} (raw-parallel clause (i)) closed under **every** former: head arguments, binder bodies and cone targets, marks. Is K_≈ conservative over K (inhabitation form)? |
| Theorem 2.1: for a **generic head** (no rules beyond (op)), head congruence is **not conservative** | **Agda-checked** for every side condition with head-free endpoints and every mark judgment (`Invariant.no-inhabitant`). The one paper step is the definition of ≈ (w₀ ≈ w₁ gives h[σ₀] ≈ h[σ₁]) |
| Consequence: S66(c) is not a consequence of R222 plus Lemma 3.3. It holds, if it holds, because of the universal properties of the kernel's particular heads | proved (from Theorem 2.1) |
| Proposition 2.3: the existing reduction (`surface-conservativity.md` §2–3, `Surface/Conservativity.agda`, hypothesis (KC): converted terms stay ≈ to the original) **cannot** be met as soon as a type mentions a head at ≈-related arguments | argued |
| Proposition 3.1: a **necessary** condition, invertible cylinder action of each head at ≈-related arguments | proved from conservativity (two lines) |
| §3.2: the necessary condition per former (BREP/limits, DES, Trunc, ⊗ and the closed structure, colim, DESC) | argued at the level of the comparison 1-cell and its inverse; higher cylinder levels not done |
| Sufficiency (Conjecture 4.1): R222 + invertible cylinder action of every head ⇒ conservativity for the full kernel | **open**; outbox prompt ready to send: `conjectures/outbox/semistrict-surface-heads.md` |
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

## 4. The open statement

**Conjecture 4.1 (sufficiency).** Let T be CaTT_G (variable form, with `inv` marks and DES) extended by heads, each of which has an invertible cylinder action: a term h̃ over Cyl(Γ_h) whose type is the cylinder from h[ι⁰] to h[ι¹], marked `inv`, and which is the identity cylinder up to invertible cells on degenerate cylinders. Then ≈_{A,U} (raw-parallel), closed under all formers, is conservative over T in every finite context and degree, given R222 for the head-free part.

By Theorem 2.1 some hypothesis on heads is needed, and by Proposition 3.1 the level-wise version at ≈-related arguments is necessary. So Conjecture 4.1 is the natural sufficiency statement. It would give S66(c) once each former's cylinder action is constructed at all levels (§3.2 does level 1). The prompt `conjectures/outbox/semistrict-surface-heads.md` asks for Conjecture 4.1 in this generality, or for a counterexample with cylinder-functorial heads. Its fallback is the same statement with the identity condition strengthened to a full coherent functor structure on cylinders.

**In-house next steps (this thread):**
- (a) the higher cylinder levels for DES and BREP: recursion sketched in §3.3, not written out past level 2;
- (b) ~~check that the chapter 5 cone contexts are strong-Steiner~~ done for strongly loop-free diagrams (§3.2); open for other diagrams;
- (c) try the WST-style translation of §2.3, with heterogeneous cylinder witnesses in place of ≈, using R222 only at pasting-context level.

## 5. Agda and its review

`src/CaTTExp/Surface/HeadCongruence.agda`, in `Everything.agda`. It type-checks with Agda 2.7.0.1 under the library's `--safe`, about 2 s. An independent reviewer (2026-12-16) found it **honest**: no postulates or pragmas; `no-inhabitant` quantifies over all derivations with the side condition and marks as real parameters; (HF) is the only hypothesis and is satisfied by `hfSide`; the Checks run in the same kernel and certify derivations through the certified checker; the signature is exactly one generic head (`HeadSpec` with `Pure.∅`). Non-blocking points, all fixed: a check that was labelled as B's well-formedness was really the identity's (renamed `id-wf`, B's is `B-ty`); the header now says the conclusion uses the paper step; the instance with fixed `varMark` is no longer described as "every mark judgment"; and the header records that (HF) is a design choice, not forced by soundness.

The head-free repair of `cattSide` landed (ledger S69): `Unsound` now checks that the variable check alone accepts the term (`unsound-var`) and the repaired `cattSide` rejects it (`rejected-catt`).
