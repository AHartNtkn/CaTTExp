# The collapse lemma: Lemma 9.0 without marks on identity summands (ledger S60(c))

*Thread "Close Lemma 9.0 and non-ord lax functor gaps", 2026-12-16. Closes the open step of spec §9.0's Lemma 9.0 found by `notes/reviews/ch9-uniform-L-2026-12-16.md` §1. Status: **proved on paper (sketch level, every step written out below)**; Lemma 3.1 checked by evaluation on instances (§6).*

## 0. Result

The review's open step: the translation tr of Theorem 3.5.2 emits joining terms J⁺_{Δ,A} over a pasting context Δ, and these may contain heads coh_{Δ′,B}[σ′] that send a hom-target object b₁, …, b_j of Δ′ to the source object a₀ of Δ through identity 1-cells. (COH-ord) then needs a₀ marked, and a₀ is usually the generic domain W.

**Answer: option 2 of the review holds, in a stronger form.** Every such head can be replaced, on the nose and with the same type after the replacement is applied everywhere, by a head over the context with the identity summands removed. The replacement is a syntactic map R on L⁺ terms (§2). Its heads are accepted by (COH-ord), because every hom-target object that survives the collapse is the target of a summand that is not sent to identities. As a consequence Lemma 9.0 holds under a hypothesis **weaker** than the one stated in spec §9.0:

> **Lemma 9.0 (repaired).** Let a P derivation satisfy (H): for every head coh_{Δ,A}[σ] occurring in it, and every summand ΣΘᵢ of Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, either σ(aᵢ) is `ord` and `grpd_2`, or σ sends the whole summand to identity-like data (§1). Then R ∘ tr sends it to a uniform-L derivation with the same strict images (given SSC, as Theorem 3.5.2).

The old hypothesis (every σ(aᵢ), i ≥ 1, `ord` ∧ `grpd_2`) is the special case with no identity summands. The new one also admits, with W unmarked, the heads that chapter 9 actually emits around a generic domain: unitors λ_f : 1_W ; f ⇒ f, whiskerings by 1_W, and every composite padded with identities on W. The old hypothesis, read literally, already excluded those (the composite f ∘ 1_W has a₁ ↦ W), so the repair matters for the uses, not only for the internal joining terms.

What still needs the mark: a genuine endo-cell of W (a variable g : W → W, or a 2-cell θ : 1_W ⇒ 1_W) used as a summand makes W a hom-target, and then W must be `ord` ∧ `grpd_2`. That is correct and not a defect: there W is a real hom-target, and inner interchange in it is directed.

## 1. Definitions

Fix a marked context Γ^μ. Write M(X) for "Γ^μ ⊢ X ord and Γ^μ ⊢ X grpd_2" on an object term X.

- **Identity-like.** A term e over Γ is *identity-like at X* if X is an object and Var(e : A) ⊆ {X}, with Var Finster–Mimram's syntactic set of variables of a term and its type (chapter 1, §1.4). So e and its type mention no variable of positive dimension. Examples: 1_X, 1_X ; 1_X, the unitor 1_X ; 1_X ⇒ 1_X, inverses of these.
- **Facts.** (F1) If e is identity-like at X and τ is a substitution, e[τ] is identity-like at τ(X) (Var(e[τ]) ⊆ ⋃_{v ∈ Var e} Var(τ v)). (F2) Over a pasting context Δ with objects a₀, …, aₙ, a term is identity-like iff its two 0-dimensional endpoints are equal. *Proof.* 1-terms over Δ go forward (their image in ν(λΔ) is a path, and an L⁺ term of dimension 1 is inv only if its image is an identity, chapter 3 Theorem 6.3 of the r1 mixed-cells answer, so destructors do not reverse 1-cells). A head whose type has both endpoints aₚ sends every object of its own context to aₚ (objects are sent monotonically), so all its substitution components have endpoints aₚ, and by induction they use no positive-dimensional variable; no variable of Δ other than aₚ has both endpoints aₚ; (DES) keeps Var. ∎
- **Collapsible summand.** For a head e = coh_{Δ′,B}[σ′] over Γ, Δ′ = ΣΘ₁ ∨ … ∨ ΣΘ_m with objects b₀, …, b_m, summand i is *collapsible* if σ′(b_{i−1}) = σ′(bᵢ) = X with ¬M(X), and σ′ sends every variable of ΣΘᵢ (its cells, which lie in the hom from b_{i−1} to bᵢ) to a term identity-like at X. Let D ⊆ {1, …, m} be the collapsible summands.
- **Collapsed context.** Δ′_D is the wedge of the summands not in D, with the endpoints of each collapsed summand identified. It is a pasting context. ρ_D : Δ′ → Δ′_D is the substitution that is the identity on the surviving summands and sends every variable of a collapsed summand of dimension k to the canonical iterated identity 1^k on the identified object (1^0 is the object itself). σ′_D : Δ′_D → Γ is the restriction of σ′. It is well defined since the identified objects all go to the same X.
- **Hypothesis (H) on a term over Γ^μ.** For every head coh_{Δ′,B}[σ′] occurring in it and every i, M(σ′(bᵢ)) or summand i is identity-like (sent to terms identity-like at σ′(bᵢ)). Equivalently: every summand that is not collapsible has an M target.
- **Pullback marking.** For τ : Ξ → Γ^μ, Ξ^τ marks b `ord` ∧ `grpd_2` iff M(τ b). Substitution respects it by construction (a marked variable may go to any object with the mark derivable, chapter 3 §3.2).

**Lemma 1.1 (contexts after collapse).** If coh_{Δ′,B}[σ′] satisfies (H), then every hom-target object of Δ′_D is marked in (Δ′_D)^{σ′_D}. Every term over a pasting context all of whose hom-target objects are marked satisfies (H) relative to that marking. *Proof.* A hom-target of Δ′_D is the target of a surviving summand, which is not collapsible, so its image is M by (H). For the second claim, a summand of an inner head over Ξ goes to objects c_p → c_q of Ξ. If p = q its data are identity-like by (F2). If p < q, c_q is a hom-target, hence marked. ∎

So (H) is automatic over the collapsed contexts on which R recurses. This is what makes the recursion close.

## 2. The map R

R is defined on L⁺ terms and types over any marked context Γ^μ, by recursion on dimension and then on term size:
1. **Identity-like terms.** If e : s → t is identity-like at an object X with ¬M(X), R(e) := 1^k_X, the canonical k-fold identity (k = dim e). For k = 0, R(X) := X.
2. **Variables.** R(x) := x.
3. **Destructors.** R(t⁻ˡ) := R(t)⁻ˡ, R(t⁻ʳ) := R(t)⁻ʳ, R(λ_t) := λ_{R t}, R(ρ_t) := ρ_{R t}, unless clause 1 applies.
4. **Heads.** If e = coh_{Δ′,B}[σ′] and clause 1 does not apply, let D be its collapsible summands. Then
   ```
   R(e) := coh_{Δ′_D, R_{Δ′_D}(B[ρ_D])} [ R ∘ σ′_D ]
   ```
   where R_{Δ′_D} is R over (Δ′_D)^{σ′_D}. With D = ∅ this is coh_{Δ′, R_{Δ′}(B)}[R ∘ σ′]. B[ρ_D] has smaller dimension than e, and the components of σ′_D are subterms of e, so the recursion is well founded. If every summand were collapsible, every object of Δ′ would go to X and e would be identity-like at X, so clause 1 would have applied; hence Δ′_D has at least one summand.

**Lemma 2.1 (independence of the identity-like parts).** If τ₁, τ₂ : Ξ → Γ agree except on variables that both send to terms identity-like at non-M objects, then R(x[τ₁]) = R(x[τ₂]) for every term x over Ξ. *Proof.* Induction on x. A variable on which they differ goes to identity-like terms at the same non-M object (the endpoints agree, since the lower variables agree or are identity-like at that object), so clause 1 gives the same canonical identity. For x identity-like after substitution, clause 1 again. For a head coh_{Θ,C}[ν], the collapsible summands of ν;τ₁ and ν;τ₂ are the same (identity-likeness of ν(y)[τ] depends only on Var(ν(y)[τ]) ⊆ {X}, which (F1) reads through the τ-images, identity-like at X in both or neither), so both sides are coh_{Θ_D, R(C[ρ_D])} with components R(ν_D(y)[τ₁]) = R(ν_D(y)[τ₂]) by induction. ∎

**Lemma 2.2 (substitution along a collapse-free map).** Let τ : Ξ → Γ^μ be a substitution from a pasting context, satisfying (H) and with no collapsible summand, so that every hom-target of Ξ is marked in Ξ^τ (Lemma 1.1). Then R_Γ(x[τ]) = R_{Ξ^τ}(x)[R ∘ τ] for every term x over Ξ.

*Proof.* Induction on x. Variables: R(τ y) on both sides. If x is identity-like at c in Ξ with c unmarked, then x[τ] is identity-like at τ(c), not M, and both sides are 1^k_{τ c}. Destructors commute. Let x = coh_{Θ,C}[ν]. The key claim: **a summand of Θ is collapsible for ν;τ iff it is collapsible for ν** (in Ξ^τ).
- ⇐: identity-like at an unmarked c of Ξ, so identity-like at τ(c), and τ(c) is not M by the pullback marking (F1).
- ⇒: suppose the summand goes to c_p, c_q in Ξ with τ(c_p) = τ(c_q) = X not M, and identity-like data after τ. If p < q, then c_q is a hom-target of Ξ, so it is marked in Ξ^τ, so M(τ c_q) = M(X), a contradiction. So p = q, the data are identity-like in Ξ by (F2), and c_p is unmarked since X is not M.

(Here the marking matters. Without it, a summand of Ξ sent to f, g ↦ 1_X and α ↦ θ, with θ : 1_X ⇒ 1_X a genuine 2-cell, makes a subterm f of x identity-like after τ but not in Ξ. Such a summand is not collapsible because θ is genuine, so by (H) X is M, and then neither side collapses at X.)

With the same collapsible set D, both sides are coh_{Θ_D, R(C[ρ_D])} applied to R(ν_D(y)[τ]) and R(ν_D(y))[R ∘ τ] respectively, which agree by induction. Clause 1 applies to x[τ] iff to x, by the same dichotomy applied to the endpoints of x. ∎

**Lemma 2.3 (typing).** If e : s → t, then R(e) : R(s) → R(t). *Proof.* Clause 1: s and t are identity-like at X, so R(s) = R(t) = 1^{k−1}_X. Clause 3: as for (DES). Clause 4: the type of R(e) is R_{Δ′_D}(B[ρ_D])[R ∘ σ′_D]. By Lemma 2.2 (σ′_D satisfies (H), has no collapsible summand by construction) this is R_Γ(B[ρ_D][σ′_D]) = R_Γ(B[ρ_D ; σ′_D]). The substitutions ρ_D ; σ′_D and σ′ agree except on variables of collapsed summands, which both send to identity-like terms at non-M objects, so by Lemma 2.1 this is R_Γ(B[σ′]) = R(s) → R(t). The substitution R ∘ σ′_D is well typed by induction (variables of a pasting context have variable boundaries). ∎

## 3. Acceptance and marks

**Lemma 3.1 (collapse preserves the two-tier side condition).** If SC_𝔉(Δ′, s → t), then SC_𝔉(Δ′_D, s[ρ_D] → t[ρ_D]).

*Proof.* ρ_D induces the map of free Gray-enriched categories ρ_* : 𝔉(Δ′) → 𝔉(Δ′_D) that sends the generators of the collapsed summands to identities (requirement 5; 𝔉 is strictly unital). Images are transported: ⟦s[ρ_D]⟧ = ρ_*⟦s⟧.
- *Coherence case.* ⟦s⟧ = ⟦t⟧ gives ⟦s[ρ_D]⟧ = ⟦t[ρ_D]⟧. Var(s[ρ_D]) contains every surviving variable, since Var(s) = Var(Δ′) and ρ_D is the identity on the surviving summands. So the coherence clause holds over Δ′_D.
- *Operation case* (Lemma 2.2.1: ⟦s⟧ = ∂⁻τ_{Δ′}, ⟦t⟧ = ∂⁺τ_{Δ′}). The total cell is the composite of ⟨Θ₁⟩ ⊗ … ⊗ ⟨Θ_m⟩ in the hom 𝔉(Δ′)(b₀, b_m) = ν(λΘ₁ ⊗ … ⊗ λΘ_m). ρ_* sends each collapsed factor λΘᵢ to the unit ν(λD⁰) and a cell of dimension d of the unit, tensored with y, to the d-fold identity on y. So ρ_*(τ_{Δ′}) = 1^E(τ_{Δ′_D}), with E the sum of the dimensions of the collapsed ⟨Θᵢ⟩. If E = 0 (every collapsed summand is a single 1-cell), ⟦s[ρ_D]⟧ = ∂⁻τ_{Δ′_D} and ⟦t[ρ_D]⟧ = ∂⁺τ_{Δ′_D}: the operation case over Δ′_D. If E ≥ 1, ⟦s[ρ_D]⟧ = ⟦t[ρ_D]⟧ = 1^{E−1}(τ_{Δ′_D}), which uses every generator of Δ′_D, so the coherence case holds over Δ′_D. ∎

Example: the interchanger χ_{α,β} over ΣD¹ ∨ ΣD¹ with the first summand collapsible becomes the identity coherence β → β over ΣD¹ (E = 1). The unitor 1_x ; f ⇒ f over (b₀ → b₁ → b₂), first summand collapsible, becomes coh_{(b₁ → b₂), f → f}, the identity on f (E = 0, coherence case since both sides are f).

**Lemma 3.2 (R preserves images over pasting contexts).** Over a pasting context Ξ with every hom-target marked, ⟦R x⟧ = ⟦x⟧ in 𝔉(Ξ) (and in ν(λΞ)) for every L⁺ term x. *Proof.* Clause 1: identity-like terms have identity images (F2: the hom 𝔉(Ξ)(c, c) is the unit). Clause 4: the value of the R-head is (R ∘ σ′_D)_*(c_{Δ′_D}), and c_{Δ′_D} = ρ_*(c_{Δ′}) by the proof of Lemma 3.1 (the unique filler of the transported boundary, by support-determines-cells). By induction and Lemma 2.1 (identity-like components have identity images, so ρ_D ; σ′_D and σ′ induce the same map on images) this is σ′_*(c_{Δ′}) = ⟦x⟧. Destructors: the image device for L⁺ (𝔉 with the mixed atoms inverted, chapter 3 §3.5) is functorial in the same way. ∎ Var is the closed support of the image on derivable terms over a pasting context (`lax-sc-completeness.md` Lemma 4.2), so Var(R x) = Var(x).

**Theorem 3.3 (collapse).** Let e be an L⁺ term over Γ^μ satisfying (H). Then R(e) is a derivable uniform-L term over Γ^μ, R(e) : R(s) → R(t), and every `inv` judgment on a subterm of e derivable in L⁺ holds for its R-image in uniform L.

*Proof.* Induction along the recursion of §2.
- *Clause 1.* 1^k_X is a head over D⁰, which has no hom-target object; F(D⁰, μ) is the unit in every row (V is strictly unital), so it is accepted with no marks. It is inv in positive dimension (coherence case, (COH-inv)), which covers every inv judgment on an identity-like term.
- *Clause 4.* The context (Δ′_D)^{σ′_D} has every hom-target marked `ord` (Lemma 1.1), so the head is in the 𝔉 row of spec §2.3's table, i.e. (COH-ord) (a₀'s mark irrelevant). The type R(B[ρ_D]) is well formed over it by induction (B[ρ_D] is an L⁺ type over Δ′_D, of lower dimension, satisfying (H) by Lemma 1.1). SC_𝔉 holds for B[ρ_D] by Lemma 3.1, hence for R(B[ρ_D]) by Lemma 3.2 (same images, same Var). R ∘ σ′_D respects the marking by (H). Typing is Lemma 2.3.
- *Marks.* L⁺ is two-tier L with every mixed Gray cell inv (`invertibility-markings.md` §3.2). Heads accepted by (COH-ord) take the two-tier mark rules (spec §3.6). A mixed Gray cell g of the R-head has hom-dimension ≥ 2 and lands in the target of its last factor, a hom-target of Δ′_D, so g[R ∘ σ′_D] lands in an M object and is inv by (OBJ-k) from `grpd_2`. So every rule application of the L⁺ inv derivation has an instance for the R-head: the factor rules read Gray cells of the surviving summands only (a collapsed factor is an identity and drops out of the Gray cell), and (COH-inv) holds in the coherence case of Lemma 3.1. (DES), (DES-inv) commute with R by clause 3. ∎

**Corollary 3.4.** For every pasting context Δ with a₀ unmarked and a₁, …, aₙ marked `ord` ∧ `grpd_2`, R maps the L⁺ syntax over Δ onto uniform-L syntax over Δ preserving types (up to R), strict images and inv. In particular parallel uniform terms over Δ with equal strict image are joined by an inv uniform term: apply the r5 contractibility in L⁺ and then R (R fixes terms with no identity-like part at a₀, and over Δ the only identity-like parts are at a₀ by (F2) and the marking). So the strict interpretation of this uniform syntax on each hom (aᵢ, aⱼ), j ≥ 1, is a globular trivial fibration, as for L⁺.

(The last step needs R(x) = x for the given uniform endpoints. That holds when the endpoints have no subterm identity-like at a₀ other than the canonical identities, which is true of R-images; in general one first replaces the endpoints by their R-images, which have the same type after R and the same strict image.)

## 4. Lemma 9.0, repaired

**Proof of Lemma 9.0 (repaired) from Theorem 3.3.** The translation tr of Theorem 3.5.2 is head by head (`invertibility-markings.md` §3.2, r2 point (3)): tr(coh_{Δ,A}[σ]) = J⁺_{Δ,A}[tr σ], with J⁺_{Δ,A} an L⁺ term over Δ of type tr(A). It suffices that every head occurring in tr(e) satisfies (H) when e does; then R(tr e) is a uniform derivation by Theorem 3.3, of type R(tr A), with the strict image of e.
- Heads of tr(σ)'s components: by induction.
- Heads inside J⁺_{Δ,A}[tr σ]: such a head is coh_{Δ′,B}[σ′ ; tr σ] with σ′ into Δ. A summand of Δ′ goes to aₚ → a_q. If p = q, its data are identity-like in Δ (F2), hence after tr σ (F1). If p < q, let q′ ≤ q be the largest index in (p, q] whose Δ-summand is not sent to identity-like data by σ. If q′ exists, σ(a_q) = σ(a_{q′}) (identity summands have equal endpoints) and M(σ a_{q′}) by (H) for e's head. If not, every Δ-summand p+1, …, q is identity-like under σ; the summand's data use only variables of those summands and objects a_p, …, a_q (homs of a pasting context), so they are identity-like after tr σ (F1).
- Heads inside types of heads are over pasting contexts with every hom-target marked, where (H) is automatic (Lemma 1.1). ∎

The argument of spec §9.0 (mixed cells land in `grpd_2` objects, so (OBJ-k) replaces the ps marks; reversed interchangers from (DES)) is the marks part of Theorem 3.3. The only addition is R.

**Gloss.** "P and uniform L agree on derivations in which every hom-target object of every head has `trunc n`, n ≤ 1" is now exact as stated with "hom-target object" read as "target of a summand that is not sent to identities". The final target alone is still not enough (the review's W → Y → C example: Y is the target of a genuine summand).

## 5. What R does not do

- R is not a substitution-compatible map in general: R(x)[τ] need not even be well formed, since τ may send a marked hom-target to an unmarked object. Lemma 2.2 is the form that holds (τ collapse-free and satisfying (H)). Lemma 9.0 only needs R on whole terms.
- R does not touch heads that are accepted in uniform L without marks (interchange-free H1 heads, the forward elementary interchanger) any differently: it collapses identity summands of every head whose target is unmarked, accepted or not. That is harmless (the collapsed head is accepted as well, by Lemma 3.1 or directly) and keeps Lemma 2.2 uniform.
- Nothing here concerns heads whose summands are genuine at an unmarked object. Those are outside Lemma 9.0 and inside uniform L proper.

## 6. Status and checks

- Theorem 3.3, Lemmas 1.1–3.2, Corollary 3.4 and the repaired Lemma 9.0: **proved on paper**, given SSC (through Theorem 3.5.2) and Lemma 4.2 of `lax-sc-completeness.md`.
- Inputs used as cited: requirement 5 (free objects functorial in substitutions of cells for generators), strict unitality of V and 𝔉, (F2)'s positivity fact (L⁺ terms of dimension 1 are inv only with identity strict image), the head-by-head form of tr.
- **Agda, by evaluation only** (`archive/agda/src/CaTTExp/Gray/Collapse.agda`, `--safe`, no postulates; independent honesty review passed 2026-12-16 with wording fixes, applied): `collapseCtx`/`rho` compute Δ_D and ρ_D from the pasting tree; `collapseOK` tests Lemma 3.1 with the two-tier side condition `graySideV` for every proper D, and is `true` on the interchanger and its coherence-case padding over ΣD¹ ∨ ΣD¹, both whiskerings, the binary composite and the Gray cube over ΣD¹ ∨ ΣD¹ ∨ ΣD¹ (operation case, 4-cell; all six proper D). `rhoTyped`: ρ_D is a well-typed substitution for every proper D on ΣD¹ ∨ ΣD¹ and on the cube. Every collapsed summand there is ΣD¹ or a 1-cell (identities of dimension ≤ 2). Controls: the reverse interchanger is rejected before collapse, and the reverse of α ▷ g is still rejected after g is collapsed. The general lemma (every head, every D) and Lemma 2.2 are on paper only.

## 7. Under the two-tier kernel (2026-12-16)

The kernel is now two-tier L. Its acceptance never reads object marks (the 𝔉 row decides every head), so the acceptance half of S60(c), the reason for (COH-ord) and for the collapse of §2, is vacuous there: every head of tr(e) is accepted as it stands. What remains of Lemma 9.0 is the marks half.

**Lemma 9.0 (two-tier form).** Let a P derivation satisfy (H₂): for every head coh_{Δ,A}[σ] occurring in it and every summand ΣΘᵢ of Δ, either σ(aᵢ) is `grpd_2` or σ sends the summand to identity-like data. Then it is a two-tier derivation with the same strict images, up to invertible cells (given SSC). *Proof.* tr of Theorem 3.5.2 gives an L⁺ derivation, i.e. two-tier L in which every mixed Gray cell is inv. Apply R of §2 with M(X) read as "X is `grpd_2`". The R-heads are accepted (two-tier acceptance reads no marks; Lemma 3.1 keeps their side condition). Every mixed Gray cell of an R-head lands in the target of a surviving summand, which is `grpd_2` by (H₂), so it is inv by (OBJ-k). The rest of Theorem 3.3 is unchanged. ∎

R is still needed in this form. Without it, a mixed Gray cell whose last factor comes from a summand sent to 1_W would have W as its 0-target, and (OBJ-k) would ask for W to be `grpd_2`. The `ord` part of (H) is gone, since every object is `ord`.
