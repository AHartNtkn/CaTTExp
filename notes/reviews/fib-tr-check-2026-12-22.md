# Independent check of (FIB-tr) and its canonicity row (kernel-soundness §43, row 47)

2026-12-22, thread "Check the DJ over L derivation". By hand, at argument level, against spec §9.2 (descent-data shape, R_μ, (FIB-tr)) and kernel-soundness §43. Ledger E25.

## Verdict

1. **The rule is sound in the intended semantics, and its variances are right.** That includes the direction of (tr-map)'s comparison and its `inv` exactly at cocartesian u.
2. **It is strong enough for R_μ and DESC_{k+1}.** The claim about higher entries holds: B_v absorbs the dimension. One under-specification: (tr-map)'s "higher form" at k ≥ 2 has to be written out for the checker.
3. **The clauses don't collapse anything, and they don't force pseudo naturality.** One clause is redundant: tr_1 ≅ 1 follows from (tr-ps). It is harmless.
4. **The pointwise criterion is not enough as written (G1).** The step for cells of B in §43.4 uses an identification that no clause supplies. A fifth clause, (tr-cell), closes it, and it is sound. Until then row 47 is open at that step.

## 1. Semantics and variances

c*E over B ⊗ D¹ is a triple (E₀, E₁, τ : E₀ → E₁ over B) with τ arbitrary. This is the arrow clause in its mixed collage form (§9.0 row G⁺), which the earlier checks of Desc^μ already used. tr_c = τ.
- **Variance of tr.** It matches Desc^μ. At d = 1, E_f is any map E_x → γ(f)*E_y. At d ≥ 2, E_v := tr_{ι_v} is a map over B_v, and its naturality cell at the top cell of Dᵈ⁻¹ is κ_v, as the definition of κ_v requires.
- **(tr-map).** u(lift) factors through the cocartesian lift at u(e), so the comparison is a vertical cell τ′ ∘ u₀ ⇒ u₁ ∘ τ. That is the stated direction. It is invertible exactly when u carries the transport's cocartesian lifts to cocartesian lifts, so `inv` at cocartesian u is right. The converse is not claimed, and it is not needed.
- **(tr-ps), (tr-nat), (tr-comp).** These are sound for the reasons §43.3 gives. At B = ⊤ every cell is pseudo, since ⊤ ⊗ D¹ = ⊤ × D¹.

## 2. R_μ and DESC_{k+1}

- **Objects.** E_x := ι_x*E. E_v := tr_{ι_v}(E), where ι_v is the transversal cell γ(x) ⊗ Dᵈ⁻¹ ⊗ D¹ → S. That is a lax cell between ι_x ∘ π_v and ι_y ∘ γ(v), as maps B_v → S (step 1), so its domain and codomain are π_v*E_x and γ(v)*E_y. No new rule is needed at d ≥ 2: the dimension sits in the parameter B_v, and (FIB-tr) allows any B.
- **Boundary cell.** (tr-nat) along the face inclusions B_w, B_{w′} → B_v uses that the restriction of ι_v to a face *is* ι_w (or ι_{w′}). That holds because the cocone is a substitution, so faces match by typing. At composite faces, (tr-comp) gives the pasting.
- **κ_v at a marked v.** This is `inv` by (tr-ps), because ι_v is pseudo there.
- **Cells.** R_μ u has the components ι_x*u and tr_{ι_v}(u). The sides π_v*θ_x and γ(v)*θ_y match those of a cell of Desc^μ.
  - DESC_{k+1} reads cocartesian θ, and needs `inv` comparisons at the marked variables, and everywhere at a partial μ. (tr-map) gives `inv` exactly for cocartesian u, so the restriction to cocartesian θ is the right one and is unchanged.
  - *Under-specified.* For k ≥ 2, (tr-map) says only "its higher form". The checker needs it written out. For a k-cell u of Fib(X), tr_c(u) is the lax cylinder of dimension k + 1 between tr′_c ∘ c₀*u and c₁*u ∘ tr_c, whose faces are tr_c(∂u), and it is `inv` when u's components are cocartesian. Give the orientation by the same parity rule as κ_v.

## 3. Redundancy and collapse

- **No forced pseudo naturality.** tr_c is only a map over B, so its action on a cocartesian lift ℓ(e, c₀b) need not be a cocartesian lift. The non-invertible comparison is the lax naturality, as it should be.
  - (tr-nat) along h : B′ → B and along φ : X → X′ only re-bases.
  - (tr-comp) composes along the D¹ of c.
  - No clause concludes `inv` at a lax c or at a non-cocartesian u.
- **No collapse.** Every clause is sound in Cat_ω, and §1 matches it to the semantics. So nothing collapses in a model.
- **Redundancy.** tr_{1_{c₀}} ≅ 1 is derivable. The identity cell is pseudo, so (tr-ps) gives tr_1 ≅ target ∘ ℓ^♮(–, 1), and ℓ^♮ at identity arrows is ≅ 1 by (CF-1). Keeping it as a declared `inv` cell is harmless.

## 4. §43.4: does the pointwise criterion suffice for a map-valued head over a non-discrete B?

**Points and vertical cells.** These hold. At a point b, (tr-nat) along b : ⊤ → B and then (tr-ps) at ⊤ identify tr_c(b, –) with the fibre transport ℓ^♮(–, c(b)), which is glued (rows 36–37). That covers displayed points and vertical cells.

**Cells of B: G1, the gap.** Take β : Dᵏ → B with k ≥ 1.
- (tr-nat) reduces tr_c over β to tr_{c ▹ β} over Dᵏ. But c ▹ β : Dᵏ ⊗ D¹ → X is a **lax** cell, so (tr-ps) does not apply to it.
- §43.4 says the lax-naturality cell of tr_c at β is "a transport in the level-k fibration of the (CF-hom) tower … identified in D by (tr-ps) at that level". That is true semantically: the naturality cell is E's transport along the mixed cell c(β), one level up the tower.
- But **no clause of (FIB-tr) states it in syntax.** (tr-ps) concerns a fibration of Fib(X) along a pseudo cell. It does not relate tr_c for E to the tower of E's hom fibrations. Those hom fibrations alternate variance by parity, and (FIB-tr) covers only cocartesian fibrations.

So in syntax the naturality cells of tr_c at base cells are unconstrained terms. The displayed filler at such a cell must lie over a syntactic cell that is identified with nothing glued. The criterion's item 2 ("solve the displayed rule at all relative boundaries") is not met by the argument as given.

**Repair. Add one clause, which is sound in C:**

    (tr-cell)  β a k-cell of B (k ≥ 1), e a point of c₀*E over β's source
               ⟹  the naturality cell of tr_c at β, at e, ≅ the transport of E's level-(k+1) hom
                   fibration along the mixed cell c(β) (the CF-hom tower's lift structure at that
                   level, at its variance),  inv

Semantically, this is how κ_v arises (spec §9.2, "The comparison κ_v"). The comparison of the transports along the two paths of the lax square c ▹ b is the transport along its 2-cell. With (tr-cell), the step for cells of B in §43.4 goes through as sketched, by induction on k, with the tower's lift structure glued (row 36).

An alternative would be to show from A §1 that the displayed fibres over such cells are inhabited relative to their boundary without any syntactic identification. I could not get that from the criterion as stated.

**Span translation (B2).** The extra line holds, given (tr-nat) along the transition.

## Owners

G1 (add (tr-cell), or prove the alternative) and the higher form of (tr-map) belong to "Prove the whole kernel sound", the rule's author. Row 47 stays open at the step for cells of B until then.
