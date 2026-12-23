# (U-⊔), and `grpd_1` for ℕ and ⊤ ⊔ ⊤, as terms

*2026-12-23, thread "Check kernel derivations and research answers", for "Build a runnable kernel checker and dogfood proofs" (`t-init-terms-plan.md`, ledger E32 (1), S74(b)). By hand, argument level, **unchecked**. It follows `reviews/t-init-terms-plan-check-2026-12-23.md` T3 and T5.*

## 0. What this gives, and why this piece first

Of the plan's three missing inputs, (U-⊔) is the one the most steps wait on: L2, F1, F5 and F7. Written out, (U-⊔) itself needs the `grpd_1` datum of 2 := ⊤ ⊔ ⊤. That is the same lemma that F4 needs for ℕ. So this note writes two pieces together, both by the route of T3 (the core retract, with no (LOC-fib)):

- **Lemma S** ((O-init-g) at k = 1, through the core). Let μΔ be an INIT carrier with no parameters whose operations have sources that are finite products of ⊤ and X. Then μΔ is `grpd_1`. This covers ℕ and 2, and also P(ℕ) through Lambek's S_P.
- **Lemma D.** The summands of A ⊔ B are disjoint, for all A and B. This is the input for F7.
- **Theorem (U-⊔).** For every f : W → A ⊔ B, the comparison (W ×_{A⊔B} A) ⊔ (W ×_{A⊔B} B) → W is `inv`.

Nothing below uses (LOC-fib), SUB or (T-init). §3 uses (CONN), through the meet's mark mix(I | I) (corrected 2026-12-23, see §3). If (CONN) leaves the kernel, that mark comes from `connection-marks.md` instead. The marks used are `inv` on cells, and the `grpd_1` datum. Each one becomes a ≡-cell or a telescope entry under S101 (T4 of the check).

**A correction to the plan's route for (U-⊔).** The plan applies (DESC₁) at (W, f) over A ⊔ B. That needs f to be a cocartesian fibration over A ⊔ B, and an arbitrary map into a non-groupoid A ⊔ B is not one. The route below glues over 2 instead, where Lemma G0 makes every map cocartesian. Over 2, the only `cocart` evidence needed is Lemma G0's explicit data at a `grpd_1` base, which are closed terms (§3).

## 1. Lemma S: `grpd_1` by the core retract

*Inputs.*
- Core_def(X), with ι_X : Core_def(X) → X. It is an opaque limit term with derived rules (`groupoid-core.md` §1.30, the K_A table).
- Its **lifting rule** at level 1. If every generic 1-cell of 𝒦(W, X) at h : W → X is `inv` after whiskering by h, then h has a lift h̃ : W → Core_def(X) with an `inv` cell ι_X ∘ h̃ ≅ h (`grpd-datum.md` §7.1.4 item 3″).
- **Core_def(X) is `grpd_1`.** Its tail, applied once at the universal arrow, exports the datum (`groupoid-core.md` §1.30, *In K_A*).
- The **retract lemma** (`grpd-k-cotensor.md` §6): a retract of a `grpd_1` object, with an `inv` retraction cell, is `grpd_1`.

*Proof, for Δ = (X; o_j : X^{k_j} → X).* Write K := Core_def(X) and ι := ι_X.
1. *K is a model.* Take the operation o_j ∘ ι^{k_j} : K^{k_j} → X. A generic 1-cell into K^{k_j} has its components in K, which are `inv` because K is `grpd_1`. Whiskering by ι^{k_j} and then by o_j keeps `inv`, and a cell into a product with `inv` components is `inv` by (LAM-inv). So the lifting rule gives o_j′ : K^{k_j} → K and `inv` cells ω_j : ι ∘ o_j′ ≅ o_j ∘ ι^{k_j}. At k_j = 0 the source is ⊤, which is `grpd_1` (T-lim at the empty diagram).
2. *ι is a strong model map* (K, o′) → (X, o), with comparisons ω_j.
3. *Retraction.* INIT gives rec : X → K, a strong model map, with `inv` comparisons ρ_j : rec ∘ o_j ≅ o_j′ ∘ rec^{k_j}. Then ι ∘ rec is a strong model endomorphism of X, with comparisons the pastes (ω_j ∘ rec^{k_j}) · (ι ▹ ρ_j). So INIT-J2 gives an `inv` cell e : ι ∘ rec ≅ 1_X.
4. The retract lemma at (i, p, e) := (rec, ι, e) gives X `grpd_1`. ∎

*Instances.*
- ℕ = μ(X; z : ⊤ → X, s : X → X).
- 2 = μ(X; x₀, x₁ : ⊤ → X). Then 2 ≃ ⊤ ⊔ ⊤ by the two universal properties (INIT-J2 against colim uni), and the datum moves along that equivalence by the retract lemma once more. Alternatively, run steps 1–4 with the colimit's uniqueness in place of INIT-J2, as (O-colim) does.

*Not covered.* Sources with ⊔ inside them. In S(Y) = ∐_j A_j × Y^{k_j}, each summand is a separate operation, so this is no loss. Sources with parameters need the parameters to be `grpd_1`. Step 1 then goes through with those components as well.

**The mix mark (settled by the reader).** (CORE-uni) gets its mix(W | I) from (MIX-intro) by intro(e), built from its own premise, so the mark is already evidence (`reviews/u-coprod-lemma-s-check-2026-12-23.md`).

## 2. Lemma D: disjointness

This is Prop. U step 1 (`universe-free-principles.md` §3.4), written as terms. Let Γ₂ = {a, b} be the discrete index, so A ⊔ B = colim_{Γ₂}(A, B). Desc(Γ₂; A, B) is a pair of cocartesian fibrations over A and over B, since Γ₂ has no positive-dimensional variables.

1. e := ((A, 1_A, ℓ = 1), (∅, !_B, ℓ = !)). The evidence for 1_A is the identity adjunction. For ∅ → B, every component is the map out of ∅. This needs ∅ to be **strict** (D1 of the check). Y × ∅ ≅ ∅, by (×-out) and the closedness of ⊗, and a retract of an initial object is initial. So every object over ∅ is ∅, and the components are maps out of ∅.
2. DESC₀ gives E := glue(e), gp : E → A ⊔ B, and an `inv` cell R(E, gp) ≅ e. In particular i_b*E ≅ ∅.
3. DESC-univ makes colim_{Γ₂}(A, ∅) → E `inv`. Also A ≅ A ⊔ ∅, by colim uni with ∅'s universal property. Together these give an `inv` cell E ≅ A over A ⊔ B, with gp matching i_A.
4. Hence A ×_{A⊔B} B ≅ i_b*E ≅ ∅, by pullback pasting (lim uni). ∎

Then F7's "in_L is full and mono" follows by the plan's route, with Lemma D as input.

## 3. Lemma G0's data at a `grpd_1` base, as terms

Let C be `grpd_1`, with datum (s_C, ε_C), and let p : E → C be any map. The `cocart` evidence for p is (spec ch. 9 §9.2, Lemma G0, as corrected):
- ℓ(e, f) := 1_e;
- unit (1_e, f⁻¹), where f⁻¹ is the inverse of the generic arrow f of C. The universal arrow u_C is `inv` (Lemma U of `grpd-k-cotensor.md` §9), so the inverse of f is u_C's inverse at f;
- counit ε := ev ∘ ([I, E] ⊗ m), with m = min, the meet of ⟦D¹⟧. *Correction (2026-12-23, from "Review the Rocq port").* An earlier version said that only the multimap is used. That is wrong. ε must have `inv` naturality cells and land in the marked cotensor of E, and both need m as a map out of I × I, that is, the mark mix(I | I) (`former-certificates.md` §7.1). The recursion of `truncation-of-initial-models.md` §5.2 item 1 builds an arrow of I\ᵐI, which is a marked multimap, so it assumes that mark. Today the mark comes from (CONN). `connection-marks.md` derives it, if (GLB-Σ) is allowed for both parameters. There is no circle either way;
- the triangle cells, which are coherences of [I, E] (precision G1 of `reviews/u-coprod-lemma-s-check-2026-12-23.md` §4);
- the hom levels. `cocart` evidence is a tower, so the same construction is repeated on Hom_C, which is `grpd_1` when C is, with the dual construction where the tower asks for it. So the evidence is a corecursive (FIB-coind) term, not a finite one (G2 there).

All of these are terms in C's datum and p, closed up to the corecursion of the hom levels. So the "scheme instance" of the plan is, at a `grpd_1` base, an ordinary term that the checker can build once `cocart` is a telescope it can fill. This is the narrowing of T5.

## 4. Theorem (U-⊔)

Let f : W → A ⊔ B. Put q := [!_A, !_B] : A ⊔ B → 2.

1. *The fibres of q.* A → ⊤ and B → ⊤ are cocartesian by §3 at C = ⊤. DESC₀ on Γ₂ with γ = (⊤, ⊤) glues them to G → 2, with R(G) ≅ (A → ⊤, B → ⊤). DESC-univ makes A ⊔ B = colim(A, B) → G `inv`, and the comparison commutes with the maps to 2. So:
   - ψ_a : A ≅ (A ⊔ B) ×_2 ⊤_a, with π₁ ∘ ψ_a ≅ i_A;
   - ψ_b in the same way.
2. *W over 2.* Put g := q ∘ f : W → 2. By Lemma S, 2 is `grpd_1`, so §3 gives `cocart` evidence for g, and (W, g) ∈ Fib(2).
3. *Restriction.* R(W, g) = (W_a, W_b) with W_x := W ×_2 ⊤_x, and the pullback projections π_x : W_x → W.
4. *Gluing back.* DESC₀ at R(W, g) gives (G_W, gp_W) and an `inv` ρ : R(G_W) ≅ R(W, g). DESC₁ at u = (G_W, gp_W), u′ = (W, g) and θ := ρ gives v : G_W → W over 2. DESC₁ at θ⁻¹ gives v′ : W → G_W. DESC₂, with (LIFT-inv), gives `inv` cells v ∘ v′ ≅ 1 and v′ ∘ v ≅ 1. So v is `inv`.
5. *Universality.* DESC-univ makes κ_W : W_a ⊔ W_b → G_W `inv`, where κ_W is induced by the cocone of restrictions. So c := v ∘ κ_W : W_a ⊔ W_b → W is `inv`, and c ∘ in_x ≅ π_x by the construction of v from ρ.
6. *Back to A and B.* Pullback pasting along ψ_a gives φ_a : W ×_{A⊔B} A ≅ W_a, compatible with the projections to W, and φ_b in the same way. Then the canonical comparison k : (W ×_{A⊔B} A) ⊔ (W ×_{A⊔B} B) → W satisfies k ≅ c ∘ (φ_a ⊔ φ_b), by the coproduct's uni on the two legs.
7. c and φ_a ⊔ φ_b are `inv`, so their composite is `inv`, and k is `inv` by (S-conj) along that cell. ∎

*U-∅.* For f : W → ∅, the map W → ∅ is cocartesian vacuously. DESC-univ over the empty index gives W ≅ ∅ (Prop. U's last paragraph). This needs no Lemma S.

## 5. Inputs, and what is new

| Input | Where | Status |
|---|---|---|
| Core_def, ι, lifting rule at level 1, datum of Core_def | `groupoid-core.md` §1.30, `grpd-datum.md` §7.1.4 3″ | derived rules, read (core-without-sub check) |
| Retract lemma | `grpd-k-cotensor.md` §6 | argued |
| INIT, INIT-J2, colim uni, lim uni and pasting | spec ch. 6, 9 | rules |
| DESC₀, DESC₁, DESC₂, (LIFT-inv), DESC-univ at a discrete index | spec ch. 9 §9.2 | rules |
| Lemma G0 data with the meet m | spec ch. 9 §9.2; `truncation-of-initial-models.md` §5.2 | sketch, corrected |
| (LAM-inv), (S-conj), T-lim at ∅ | spec ch. 3, 6 | rules or derived |

**New here:** Lemma S as a single argument for parameter-free set-level carriers; the correction that (U-⊔) must glue over 2, not over A ⊔ B; and the observation that the `cocart` evidence it needs is G0's closed terms at a `grpd_1` base.

**Not here:** the lid lemma (T4 of the plan), which is the third piece. §1 has been read independently (`reviews/u-coprod-lemma-s-check-2026-12-23.md`). §§2–4 have not.
