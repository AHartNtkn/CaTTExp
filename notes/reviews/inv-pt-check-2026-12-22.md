# Check of (INV-pt), `truncation-from-homs.md` §8.2

2026-12-22. In-house check by "Prove the whole kernel sound", at the coordinator's request. The rule was proposed by "Verify coherence for homwise Steiner diagrams". Argument level.

```
(INV-pt)   Γ ⊢ α : f ⇒ g  a k-cell of 𝒦(W, Z), k ≥ 1, with W, Z, α not mentioning w,
           Γ ⊢ α ps,      Γ, w : ⊤ → W ⊢ (w ; α) inv
           ⟹   Γ ⊢ α inv
```

## Verdict

**Sound, with no collapse found. C5⁺ extends to it by one new row.** There are two conditions.
- (a) Side condition: W, Z and α must not mention w. The note's statement leaves this implicit.
- (b) A restriction on the decision procedure (§5). Neither condition changes the rule's content.
- The ps premise is necessary. Without it the rule is the pointwise (tr-cc) collapse, which is machine-checked in `Descent/FibTrPointwiseCC`.
- The rule adds no term, so the surface relation ≈ is unchanged, with one point for "Settle what the surface may identify" (§4).

## 1. Soundness in the intended semantics

**The criterion.** A cell of Fun^lax(X, D) is invertible iff its adjunct inverts x ⊗ τ for every cell x of X, objects included. This is the full form of Theorem 2.2′ of `invertibility-markings.md`. It is researcher-verified for every (∞,ω)-category X and every n, in both variables (`conjectures/answered/lax-functor-invertibility-2026-12-14.md`). (INV-pt) is this criterion, split into its two halves:
- the cells x of dimension ≥ 1 are `ps` in reading (B), which agrees with reading (A) in ωCat_lax (`invertibility-markings.md` §2, (A) ⇔ (B));
- the objects x are the points w.

**Reading of the context.** In context Γ, the cell α is a family. Its adjunct is a map out of the Gray product of Γ and W with Dᵏ, and both the mark `ps` and the mark `inv` read it at every cell of that domain (Example (a) of spec §3.3: Gray cells with earlier context cells are part of the mark).
- The objects of that domain are pairs (γ, w). The premise at the point variable gives exactly these, on either reading of the binder:
  - the groupoidal reading, w ranging over the core, or over the points of W_γ;
  - the full reading, the comprehension Γ.W with all its cells.
- The cells of dimension ≥ 1, mixed ones δ ⊗ c included, are covered by α ps.
- So the criterion applies to the whole family, and α inv holds in Γ.

**Stability under substitution.** Under σ : Δ → Γ, the instance is the same statement for the family α[σ] over Δ, and the argument above uses nothing about Γ. Substituting w := p in a derivation of the premise does not arise, because the rule discharges w.

*Sharpened by the independent check (`reviews/inv-pt-independent-check-2026-12-22.md`, PR 2065):* both readings are sound, but under the full reading the premise is equivalent to the conclusion, so the rule would say nothing. Its content, (P), comes from the points reading. FULL-mark at a point variable already forces that reading, because it fails under the full reading on the Inv(Y) square. The groupoidal (points) reading of the premise is the weaker one, and it is the one the rule needs. Under the full reading, the premise already gives the naturality of α along W's arrows, so ps would be redundant semantically. It is not redundant for the decision procedure or for the gluing (§§2, 5), and it is needed under the groupoidal reading. So it stays.

## 2. Collapse tests

- **Lax cells.** Take the walking 2-cell Z = D², W = D¹, and θ̂ : φ ⇒ ψ with identity components and naturality cell α.
  - The point premise holds, and θ̂ is not invertible. So **without the ps premise the rule collapses**: every 2-cell would be `inv`, through the same derivation as the r7 reading §7.
  - That is the pointwise (tr-cc) defect, machine-checked in `archive/agda/src/CaTTExp/Descent/FibTrPointwiseCC.agda` (`pointwise-unsound`).
  - With ps, θ̂ is excluded (`θ̂-not-distinguished`, read over ⊤: there the distinguished premise is the ps premise).
  - A lax W is not a problem, because ps is top-only, and the criterion asks nothing of W's cells beyond x ⊗ τ.
- **Hom-dimension.** k ≥ 1 is needed. At k = 0, α is a map, and "inv" of a map is a different property, which points do not detect.
- **Binders.**
  - *W a binder object*, Full(L; x. c ms), ∀Δ.Φ, SUB, μΔ: the criterion is about an arbitrary (∞,ω)-category W, so it is unaffected.
  - *α built by a binder* (Λ, ⟨–⟩, ᾱ, SUB's lifts): the premise is read on w ; α, and it is met only through those binders' own mark rules ((LIFT-inv) and the like). No new interaction.
  - *The binder of the premise* is the same kind as FULL-uni's and BREP's Λ_Δ. With the side condition, w occurs only as the point that α is whiskered by.
  - *Opaque heads*: see §4.
- **Empty and terminal W.** W = ∅ is vacuous and sound. At W = ⊤ the rule's conclusion is already derivable (§3).
- **Spec collapse audit (S82).** The rule is a mark rule with an equivalence-invariant premise and conclusion. It cannot identify objects, and it creates no term. Of the audit's defect classes, only "a mark too strong" applies, and §1 rules that out.

## 3. Relation to existing rules

- **Converse.** (INV⇒PS), with stability of `inv` under whiskering by w, gives the converse. So α inv ⟺ α ps ∧ (w ; α) inv at a generic w.
- **Derivable cases.**
  - *W = ⊤*: w ; α is conjugate to α by the `inv` unit cells of ⊤, so (d)-transport (§39.4) gives it.
  - *W = ∅*: vacuous.
  - *W a colimit presented by points and cells*, μΔ and INIT objects: α is the (LIFT) lift of its components and naturality cells. The components are `inv` by the premise, and the naturality cells by (PS-fac) from ps. So α is `inv` by (LIFT-inv), and (INV-pt) is admissible there.
  - So the rule's content is at abstract W: object variables, and objects with a right universal property, such as limits, Full and residuals.
  - That matches `truncation-from-homs.md` §8.2 item 1, where Core(W) by SUB replaces a coproduct of groupoids.
- **No existing rule becomes redundant.**
  - (LAM-inv): (INV-pt) for Λα needs w ; Λα inv, which is (LAM-inv) again at a point.
  - (PS-fac) and (OBJ-k): they conclude about Gray cells and 0-targets, not about cells between maps.
  - (T-hom-pt): it gives a term, trhom_C. (INV-pt) gives (T-hom-pt)'s mark in presentable models only, not its filler. So (T-hom-pt) stays, as the owner recommends.
- **Non-derivability at abstract W.** Not shown here. It is not needed for adding the rule.

## 4. Rigid formers and conversion in the surface relation

- (INV-pt) adds no term former and no equation. So ≈ (as fixed by "Settle what the surface may identify", with (O-i): opaque arguments are rigid) has the same generators, and Q2 and conservativity are unaffected **at the level of terms**.
- **Invariance of marks under ≈.**
  - If α ≈ α′, then w ; α ≈ w ; α′ by congruence, and ps transfers as it already must. So the rule respects ≈, given that every existing mark does.
- **Opaque heads.**
  - At α = o[σ], the premise is decided through o's declared marks ((opq-mark)). The rule does not look into the body, so rigidity is kept.
  - After unfolding (the corollary of §40.1 unfolds opaque definitions first), an (INV-pt) derivation at o[σ] becomes one at the body, since the rule is uniform in α.
- **The one point to settle with that thread.**
  - If any ≈ clause, or any surface strictification, is conditioned on an `inv` mark, for example an identification along `inv` cells or a contractibility of `inv` fillers, then (INV-pt) enlarges it.
  - Q2's case list (§42.4) would then need an (INV-pt) entry. That entry would be the mark-transfer case, since the rule only adds marks.
  - I found no such clause in §42.4's list, but the r7 clause list is the authority. *Answered 2026-12-22 by that thread: no ≈ clause reads `inv`, so nothing is enlarged.*

## 5. Decision procedure

The mark judgment is decided by syntax-directed search. Read backwards, (INV-pt) has two loops.
- *At W = ⊤*: the goal (w ; α) inv is a cell between maps out of ⊤, and applying (INV-pt) to it again yields (w′ ; w ; α), with no progress.
- *Through (INV⇒PS)*: the subgoal α ps can be met from the goal α inv.

**Restriction:**
- apply (INV-pt) only when W is not ⊤;
- do not meet its ps premise by (INV⇒PS) on the same α.

Both restrictions are complete, by §3. At W = ⊤ the conclusion is reached without (INV-pt). Meeting ps from α inv presupposes the conclusion. With them, each application moves to a cell out of ⊤, where (INV-pt) does not apply, so the search terminates. This is for "Settle the kernel mark judgment".

## 6. C5⁺ (whole-kernel canonicity)

There is one new row. It is covered by the mark-transfer lemma (§39.4) for `inv`, with A §1 item 2.
- (c′), soundness in the gluing.
  - A glued α carries its syntactic part and a displayed cell. The glued ps gives the displayed ps (§39.4, `ps` row).
  - The glued premise is a derivation in Γ, w. Its glued reading is over the glued comprehension, exactly as FULL-uni's premise is in row 33 (A §4). So it gives the displayed components `inv` at every object of the displayed W.
  - The criterion of §1 then applies to the displayed cell: in the total gluing, which is an (∞,ω)-category, or relatively, in the fibre over the syntactic image. Invertibility in a pullback is invertibility of both components, and the syntactic component is `inv` by the rule itself.
- (d), transport along D. The premise marks `ps` and `inv` are both transported (§39.4 table), and the conclusion is `inv`.

**What the checker needs:**
1. Theorem 2.2′'s criterion in its relative form, for a cell in the fibre of Fun^lax(W̃, Z̃) over the syntactic image. That is the pullback argument above.
2. The glued reading of a point-binding mark premise, as in row 33.
3. The decision-procedure restriction of §5, so that the glued induction is on derivations of the restricted judgment.
