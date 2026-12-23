# Check: descent with one clause fewer, rule set B (`kernel-shortcuts.md` §4.1)

*2026-12-23, by "Review the Rocq port", for "Rewrite the kernel summary sheet", ledger E32. By hand, argument level. Read against spec §9.2, `dj-over-l.md` §9.6 and `kernel-shortcuts-desc-marks-check-2026-12-23.md`.*

## Verdict

**CORRECT, with four precisions (R1–R4). B is equivalent to the present rules at every index dimension, and the comparison c_v : E_x ⊗ Dᵈ⁻¹ → P_v does not occur in the proof.** No step of the Proposition uses an unmarked variable. A is correctly described, up to the wording of one sentence (R5).

## 1. Does c_v occur?

I looked for it in each place where a Gray cylinder on a total space could enter.

| Place | What is used | c_v? |
|---|---|---|
| S as S′ ⊔_K B_v (step 1) | bases only: γ(x) ⊗ Dᵈ⁻¹ and its boundary | no total space occurs |
| E over the pieces (step 2) | base change along maps into S. Over B_v it is π_v*E_x, a pullback by definition, so P_v | no |
| (DESC-univ) at the span S′ ← K → B_v, and at B_v ← ∂B_v → B_v for K | the variables have dimension 1, so the domain of the datum at each arrow is the fibration over its source, and c is an identity | no |
| Cells between maps (step 5) | E ⊗ Dᵏ ≃ colim (E_i ⊗ Dᵏ) for the pieces E_i, so P_v ⊗ Dᵏ | no. Here Dᵏ is the direction of the cell and not an index globe, and nothing is compared with a pullback |
| The result, a component at v of a cell of Desc | a cell out of P_v, as in spec §9.2 | no |

The reason is simple. In one step, the index globe Dᵈ⁻¹ is tensored with the *total space* E_x. In the iterated pushout it is tensored with the *base* γ(x), as part of the object B_v, and E is pulled back afterwards.

## 2. The two points that the author asked about

**Step 1: the mark on v makes the whole cell out of B_v `inv`, at every d.** Yes. Read the cocone at v as H : B_v ⊗ ⟦D¹⟧ → Z. By currying γ(x), it is a map Dᵈ⁻¹ ⊗ D¹ → W with W := γ(x)\Z. H is `inv` when this map inverts the transversal cells e ⊗ i at all generators e of Dᵈ⁻¹. A generator below the top is a proper face of v, and its transversal cell is a paste of the cocone cells of lower variables, all `inv` because μ = all. The top one is the cocone cell at v, `inv` by its mark. The cells of γ(x) need no separate check, because `inv` for a cell with input γ(x) is `inv` of its currying (spec §8.1). In the kernel: contract the lower transversal cells one at a time by (CYL-ind), then the top one. At the base H is degenerate.

**Step 3: the contraction of w gives the component of Desc^μ.** Yes. After contraction there is one `inv` cell over B_v from E′_v ∘ π_v*u_x to u_y ∘ E_v, relative to ∂P_v. Spec §9.2 asks for this ("at each v, a k-cell between E_v and E′_v over B_v whose sides are π_v*θ_x and γ(v)*θ_y", `inv` at a marked v). The faces are the restriction to ∂P_v, which is one condition on the whole boundary, so the two-face error of `desc-by-construction-check` F1 does not come back.

## 3. Precisions

- **R1. E_v is an equivalence, and step 3 uses it.** The second copy of B_v carries γ(v)*E_y, not P_v. "Read through E_v" moves the cell over that copy to a cell out of P_v. This needs E_v : P_v → γ(v)*E_y to be `inv`. It is, since E_v is the transport along ι_v and ι_v is `inv` at μ = all (contract ι_v by (CYL-ind)). At an unmarked v it fails, and so does the step.
- **R2. The naturality of an arbitrary map u along ι_v is `inv`.** The Proposition is about all maps, and (tr-map) gives an `inv` filler only for a cocartesian u. For R(u) to be a cell of Desc at μ = all, the filler must be `inv` for every u. It is, by contracting the `inv` cell ι_v. This should be said, since it is the one place where the spec's text about (tr-map) looks as if it stood in the way.
- **R3. The filler of an `inv` θ is `inv`.** In the present rules this is (LIFT-inv). For the derived all-maps case it has to be derived too. It can be: the filler is Λ on cells of the pushout's universal property, its components are `inv` by induction on Γ, and (LIFT-inv) at the row BREP applies. The evidence is finite. Without this remark one might try to invert the filler by lifting θ⁻ and using uniqueness, which also works because uniqueness cells are BREP's.
- **R4. d = 1 and small cases.** At d = 1, ∂B_v = ∅ and K = γ(x) ⊔ γ(x), so the step is a coequaliser. A loop (x = y) is fine. With object variables only, the index is discrete, and Γ empty gives S = ∅. The last variable can always be removed, because later variables are the only ones whose type may mention it.
- **R5. "Exactly when" in the paragraph on A.** From the comparison colim_Γ[E] → glue(e) being `inv`, one gets extension along c_v for cells that are part of a cocone under all of Γ, not for a cell at one v by itself. "If" is what the text needs. It does not affect B.

## 4. Where an unmarked variable is used

| Part | Unmarked variable? |
|---|---|
| The Proposition, steps 1–5 | **no.** The spans, the coequalisers and Γ are all at μ = all. Steps 1 and 3 would fail without the marks |
| (DESC₀), (DESC_{k+1}′), (DESC-univ) as used in it | no: at index dimension ≤ 1 and μ = all |
| B ⇒ present rules, at μ = all | no |
| B ⇒ present rules, at a partial μ | yes, but only as the **same rule on both sides**: (DESC_{k+1}) with a cocartesian θ, together with (DESC-cc), is (DESC_{k+1}′) |
| Present rules ⇒ B | the same |

So the equivalence does not depend on the soundness of descent at an unmarked variable. If (DESC₀) or (DESC_{k+1}) had to change there, both rule sets would change in the same way. `kernel-soundness.md` §59 in its present form finds (DESC₀) sound there, at citation level. The refuted statement was in its first version, and nothing here used it.

## 5. Consequences

- B can be adopted. (DESC-cc) and the all-maps case of (DESC_{k+1}) go, and they become derived.
- (DESC-univ) at index dimension ≤ 1 is enough for the Proposition. What it says beyond that is a case of (L). I did not search again for uses at higher index; the earlier check found none.
- In `rule-conditions.toml`, the entry for (DESC_{k+1}) loses its two regimes. The condition that remains is "θ cocartesian", at every μ.
