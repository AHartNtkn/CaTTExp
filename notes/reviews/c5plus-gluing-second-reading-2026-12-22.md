# Second reading: C5⁺ by gluing (`c5plus-gluing-check-2026-12-22.md` §§3–5)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11 and C5. Asked: the pullback that replaces the injective replacement (§3), the lemma for BREP-β in the glued model (§4), and the corrected initial-model row (§5), also against (PW). Everything is at sketch level. §§3.2–3.4 and 4 below are new arguments. §§1, 2, 6 and 7 of the review were not re-read.*

## 0. Verdict

**§§3 and 5 pass. §4's lemma is right after two corrections, but it rests on a step that is not justified for this kernel: the relational interpretation over the syntax, because `inv` is not saturated.** The step holds for the kernel with saturated marks. So what the argument proves is C5⁺ up to cells of that larger kernel. I know of no counterexample to C5⁺ as stated.

| Point | Verdict |
|---|---|
| §3, the pullback M = 𝓕 ×_{S_L(Y_𝓕)} S_L(Y_Gl) | **Passes.** At cubes it needs one more layer: fix the syntactic cube component first (§2) |
| §4, the lemma | **Conclusion right.** The transport is along η ∘ (Λκ)⁻¹, not Λκ. For Φ ≠ X the comparison Φ(μΔ) ≃ ∀Δ.Φ is needed as well. The other cells of BREP's package have to be matched too (§3) |
| §4, its use of Theorem R over 𝓕̂ | **Gap.** FULL, marked limits and marked models need saturated marks at the apex of a span (§4) |
| §5, INIT as the initial displayed algebra | **Passes**, for the full source and target grammar |
| §5 against (PW) | **No conflict.** The row uses only level-0 strong maps and invertible levels (§5) |
| Initial models of 𝓕̂^J from INIT over a base | **Right.** Short argument in §5 |

## 1. Conventions

Composites are written in function order: f ∘ g is g first. θ⁻¹ is a derivable inverse. "Closed" means closed terms, and 𝓕[Δ] is the L-model of kernel terms over Δ, i.e. the kernel with Δ's entries as constants. Since the substitution γ into Γ is closed, one may take Γ empty in §4 of the review.

## 2. §3, the pullback

**What I checked.**
- *u exists and is strict.* S_L has a left adjoint, all objects of 𝒜_or are fibrant, and 𝓕 is cofibrant. So the actual unit u : 𝓕 → S_L(Y_𝓕) represents the derived unit and lies in W_L (unit-condition r5).
- *π exists.* Represent Gl → 𝓕̂ by a map into Y_𝓕 from a cofibrant object of 𝒜_or, and factor it as a weak equivalence and a fibration.
- *M is an L-model with strict substitution.* Both legs are strict maps, and limits of models are pointwise.
- *Step 2 is well defined.* The datum contains the syntactic inputs themselves, so nothing depends on u being injective.
- *Step 4.* Formers commute with substitution literally, so the first component of ⟦t⟧(γ, lift) is t[γ].
- *Marked limits.* With the pullback formula, the third component of a map into lim Sᵢ ×_{lim GXᵢ} G(lim Xᵢ) is the given syntactic map, and the first is unique. So the fibre is contractible without "limits of 𝓕 are limits of 𝓕̂".

**The missing layer.** At J = pt the syntactic part of a value is a term. At a cube J ≠ pt only the ends carry terms, and the rest of the value's 𝓕̂^J-component is a choice. For a binder this matters. The datum is a family of values, one for each point of Δ at every J′ → J, and an arbitrary family whose ends are c₀[σ_e] need not have the 𝓕̂^J-component that §4's lemma talks about.

*Repair.* Do it in two stages.
1. M^syn: J-points of Y_𝓕 whose ends carry terms. Interpret the syntax there, with the ends prescribed, by the induction of `kernel-soundness.md` §21 item 3.
2. M: J-points of Y_Gl over those, with every solution chosen over the one in stage 1.

In stage 1, admit as body data only the families that satisfy the statement (P) of §3.1 at each end. The lemma then says that every body that is a term is admitted.

## 3. §4, the lemma

### 3.1 The calculation, corrected

Let c be a body over Δ with Φ = X and apex W. Write
- f := c[μΔ] : W → μΔ;
- ν_σ(c) : π_σ ∘ f ≅ c[σ] for the relational cell at the graph of rec_σ;
- κ := ν(c) at the variable model, κ : π_X ∘ f ≅ c, a term over Δ by the derived unit for 𝓕[Δ].

Then:
1. β on cells at κ gives β_σ(c) ∘ (π_σ · Λκ) ≅ κ[σ] ∘ β_σ(π_X ∘ f).
2. The β–η triangle gives β_σ(π_X ∘ f) ≅ **π_σ · η_f**, where η_f : Λ(π_X ∘ f) ≅ f. The review calls this "the cone cell of rec_σ". It is not a cone cell.
3. κ[σ] ≅ ν_σ(c) (§3.2).

So, with **θ_c := η_f ∘ (Λκ)⁻¹ : Λc ≅ c[μΔ]**,

  (P)  β_σ(c) ≅ ν_σ(c) ∘ (π_σ · θ_c), for every σ, with θ_c independent of σ.

The glued Λc is therefore c(μ_Gl) transported along θ_c. Transport along Λκ alone does not have the right type, since it ends at Λ(π_X ∘ f) and not at c[μΔ]. The review's remark in step 2 about σ = μΔ is not needed.

### 3.2 Two points in the proof

- **κ[σ] ≅ ν_σ(c).** Substitution [σ] is a strict L-map 𝓕[Δ] → 𝓕 that commutes with every former, and it sends the graph of rec at the variable model to the graph of rec_σ. The two interpretations are then compared former by former, relative to the ends, where they agree. This is an induction on c, and it needs INIT's stability under substitution for based sorts as well.
- **The order.** Building κ interprets c over 𝓕[Δ] at Λ, and an inner binder of c is then interpreted with prescribed ends. That uses (P) for the inner body. So (P) is proved by induction on terms, for all extensions 𝓕[Δ] at once. There is no circle: κ itself is not a subterm of c, but it is only substituted into the rule for β on cells and never interpreted.

### 3.3 General cone targets

For Φ ≠ X, c[μΔ] is a cone Φ(μΔ) on W and not a map into ∀Δ.Φ. So "π_{X,Δ} ∘ c[μΔ]" does not have the form π ∘ f, and the triangle does not apply directly.

*Repair.* For Φ a finite limit of its data, let q := Λ(Φ(π_X)) : Φ(μΔ) → ∀Δ.Φ. It is an equivalence, with inverse the leg at the generic model (by η, the cone rule and π_{η_L} ≅ 1). Let ρ : π_X ∘ q ≅ Φ(π_X) be its β cell. Put f := q ∘ c[μΔ] and κ′ := κ ∘ (ρ · c[μΔ]). The calculation of §3.1 at κ′ gives

  β_σ(c) ≅ ν_σ(c) ∘ (ρ_σ · c[μΔ]) ∘ (π_σ · θ_c), with θ_c : Λc ≅ q ∘ c[μΔ].

So the glued ∀Δ.Φ is Φ(μ_Gl) transported along q, with legs corrected by ρ, and the rest is as before.

### 3.4 The rest of the package

The lemma compares β only. The criterion in the review's §3 asks the same of every cell of the package, so the relational η, natW and cone cells must also lie over the syntactic ones, up to θ. They do, relative to (C1)–(C4):
- *Cone cells* are cells between maps out of μΔ in models, and those are unique at every level.
- *η.* For the body π_X ∘ g, κ is π_X · (π-gen · g), where π-gen : π_{η_L} ≅ 1, by uniqueness of model cells. Naturality of η in g then gives (π-gen · g) ∘ θ ≅ η_g. The left side is the relational η.
- *natW.* θ is natural in W: use natW's compatibility with Λ on cells (N1) and with η (N2) in `binder-representability.md` §2.
- *Higher bodies.* The same calculation over W ⊗ Dᵏ, relative to the boundary, with (C4).

## 4. Theorem R over the syntax needs saturated marks

**The gap.** §4's step 1 applies Theorem R in the diagram categories of 𝓕̂ (and of 𝓕̂[Δ]). The review's §26.2 row does so too, since Gl^J is glued over 𝓕̂^J. Theorem R needs every former to have its universal property in 𝓕̂^J, also at the apex r of a span. At r no term is prescribed, and a cell there is known only up to equivalence in 𝓕̂.

For formers whose rules read `inv`, the universal property in 𝓕̂ is not available. Take FULL with ms = [inv].
- In 𝓕̂^Λ the value at r must be an object classifying the points x of L(r) at which c_r(x) is **invertible in 𝓕̂**, i.e. invertible by an infinite tower of derivable cells.
- The kernel's Full(L(r); c̃_r), for a term c̃_r representing c_r, classifies those at which c̃_r(x) is **derivably** `inv`, bare or with finite evidence.
- A tower does not give finite evidence, and I see no proof that the second class is closed under equivalence in 𝓕̂.

The same happens for `uni` at marked cones, SUB, and INIT with `inv` entries. The review sees this for M (its §3, *Marks*) and avoids it there, correctly, because in M the syntactic side is always a given term. It returns at r, where there is none.

**A repair that works, for a slightly larger kernel.** Let 𝓛^sat be the kernel with one more, infinitary rule: *t is `inv` if there is a tower of derivable inverses and witnesses for it at every level.* Close under this rule and the kernel's rules together, as a least fixed point. A tower is countable, so ω₁ stages suffice.
- It is sound in 𝒱, since equivalences there are coinductive. It is stable under substitution.
- By the derived unit, a cell of 𝓕^sat is invertible in 𝓕̂^sat iff it is derivably `inv`. So marks are invariant under equivalence, and every marked former has its universal property in 𝓕̂^sat and, by §5 and facts 1–2, in its diagram categories.
- So Theorem R holds over 𝓕^sat, and §§3 and 4 of the review go through with 𝓕^sat for 𝓕.

*What this proves.* **F(Θ) → N^sat⟦Θ⟧ is an ω-weak equivalence**, still relative to the coherence of the slot laws. In particular a closed cell e of the original kernel is joined to some w[η] by an invertible cell of 𝓛^sat. It does not give a joining cell of the original kernel. That needs one of:
1. the relational interpretation done with evidence: every comparison cell chosen at r carries finite evidence, and universal properties are stated for evidenced cells. The kernel's own comparison cells all carry marks, so this is plausible. It needs a homotopy theory of L-models in which only marked cells are inverted, which r5 does not provide;
2. a proof that 𝓛^sat is conservative over the kernel for closed cells of ⟦Θ⟧, up to invertible cells.

𝓛^sat is a device for the proof. It is not proposed as the kernel, since saturated `inv` is undecidable (spec §3.7).

**Scope.** BREP-β over 𝒱 (`kernel-soundness.md` §21) is not affected, because marks there mean invertibility. Theorem K and C5-full stand.

## 5. §5, initial models

**The displayed algebra.** I checked the three uses.
- *Existence.* S̃ is accessible on 𝒱/G(μ_𝓕). For a residual, S̃(U) = (S_A\U) ×_{S_A\Gμ} G(A\μ), which is accessible in U. T̃ preserves limits over the base, because G does. Entries with Hom_X(x, y) or limits over earlier operations are handled along the telescope, with S̃ a functor on strong maps, as in `theorem-r-2026-12-22.md` §4.
- *Recursion.* The pullback of a glued model along G(rec) is a displayed algebra: T_Gl of the pullback is the pullback of T_Gl, and the square over G(TX) is rec's structure cell. Maps over the given syntactic rec are unique at every invertible level.
- *Comparison with μ_𝒱.* If sources have a comparison S(GX) → G(SX), then only the natural map G(TX) → T(GX) is needed for targets, and it exists for the whole target grammar, cotensors included. T̃(U) is then the pullback of T(U) along it. So displayed algebras are algebras over Gμ, and U = μ_𝒱.

**(PW).** (PW) is needed exactly when a model structure is put on a lax cotensor [D¹, M] of a model. Nothing above does that. rec is a level-0 strong map, J2 and uniqueness use invertible levels, and base change is along a strong map. So the row holds for every positive Δ. The derived directed clause is not a rule and needs no interpretation. Under (PW) it holds in Gl anyway: lax cotensors by disks are componentwise, and for the sources (PW) allows, the comparison F ⊗ [D¹, X] → [D¹, F ⊗ X] is compatible with μ by naturality.

**Initial models of 𝓕̂^J.** The claim at the end of the review's §4 is right. Build μ_j by induction along J, ends first. At j, let B_j be the limit of the μ_{j′} over the arrows j → j′ that leave j. Given these, the j-component of an operation is an operation on a sort over B_j. For example a source [A, X] becomes [A_j, X_j] ×_{lim [A_j, X_{j′}]} lim [A_{j′}, X_{j′}], a finite limit over the base that is covariant in X_j. This is in the grammar of spec §9.3 for based sorts. So the kernel's INIT over B_j gives μ_j, and these are initial in 𝓕̂^J by the same induction. For entries marked `inv` this again needs §4.

## 6. Status and open items

C5⁺ is not at the level "reduced to one open input". There are two: the coherence of the slot laws (review §1.2), and marks at the apex (§4 above). For 𝓛^sat only the first remains.

| Item | Owner |
|---|---|
| Fold in: the two-stage pullback (§2), the corrected θ and the case Φ ≠ X (§3), the status of C5⁺ (§4) | "Prove the whole kernel sound" (E11) |
| Get from 𝓛^sat back to the kernel: evidence at the apex, or conservativity (§4) | same thread |
| Second reading of §§2, 3.2–3.4 and 4 | asked of "Check the strict inner interchange proof" |
| Coherence of the slot laws | unchanged: S40 owner |
