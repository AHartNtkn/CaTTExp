# Independent check of `k-core-by-homs.md` §§1–3

*2026-12-22, ledger S64(c⁗)(ix). By "Verify the repaired inner interchange proof". Subject: PR 2146. By hand, argument level. (D)_W, H_k, T and items 1–8 as in the note and in r6 (`conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`).*

## Verdict

| Question | Answer |
|---|---|
| Lifting rule ⟹ density (Prop. 1) | **Correct** for r6's candidate T |
| Density ⟹ lifting rule (Prop. 2) | Correct as stated, but it uses (D)_W for *every* W that passes, not only for the W of Prop. 1. §2 closes the difference |
| Terms covered (Remark) | Too broad for k ≥ 3 |
| Low cores | **The note's claim is wrong.** Prop. 1 does not apply to them, because their constructor is lax. So nothing too strong is proved |
| §3, reduction to (SEG) | Holds, with a repair in Step 2 |
| Already answered? | No. Density from items 1–8 is open. Three weaker questions are answered (§5) |
| Should r6 lead with density? | **Yes**, and it should keep the question about other terms |

So, given that t is monic and passes H_k: **T has the k-core's lifting rule for every Y if and only if (D)_W holds for every W whose cells at levels ≥ k are invertible.**

## 1. Proposition 1

Each part of the algebra structure on N × J checks.
- *Evaluation.* A₀ is indexed by n : N, so the globes must lift uniformly in n. This is automatic here: cells of W at levels ≥ k collapse, so by ℕ-recursion only the dimensions below k matter.
- *Pseudo constructor.* A point of B^♮_n(N × J) with parameter P is a map P × Dⁿ → W, invertible at the points of P. It is pseudo, so item 6's point test makes it factor through P × Dⁿ⁻¹. That is one of its two halves, which lies in J. So the filler lies in J, and its boundary is the given one because v is monic.
- *Kernel pair, shift, section.* Right.

The proof uses items 1–6 only. So it also holds in structures that fail descent. This is used in §5.

*Earlier version.* `groupoid-core.md` §1.9 has the same statement for the image term. The new content is that it holds for T.

## 2. Proposition 2, and the missing step

The proof is right. The mismatch is in the claim that the two questions are one. A map h : W → Y can pass H_k while W has non-invertible cells at every level. Prop. 1 says nothing about such a W.

**Repair [sketch].** Collapse the high cells of W first. Let U_n be the groupoid of n-globes of W, and let

    W′ := W ⊔_{∐_{n ≥ k} U_n ⊗ Dⁿ} ∐_{n ≥ k} U_n ⊗ Dⁿ⁻¹     (a pseudo pushout along σ_n, over 𝔻 → N).

- h factors through W′, because it sends every n-globe with n ≥ k to an invertible cell.
- Every cell of W′ at a level ≥ k is invertible. This is the closure theorem for the map 1 : W′ → W′. The leg W → W′ passes H_k by construction. A globe Dⁿ⁻¹ → W′ is a face of a globe of W, so the other legs pass too.
- So (D)_{W′} is enough: W′ → Y factors through T, and h factors through W → W′ → T.

This uses closure at k (`rel-reduction-check-2026-12-22.md` §3, checked in PR 2145), which "t passes H_k" needs anyway.

**Monicity at k ≥ 3.** §2 of the note expects to interleave Hom_{X_n} → K → Hom_{X_{n+1}}, with K the (k − 1)-core of the hom of Y. The map K → Hom_{X_{n+1}} exists at k = 2, because K is then a groupoid and A₀ evaluates groupoid-parametrised arrows. For k ≥ 3, K is not a groupoid, and A₀ does not give the map. It has to come from the rule at k − 1. So monicity is part of the induction on k and has to be written that way.

## 3. Which terms Proposition 1 covers

The test is whether a mono J ⊂ W that contains the globes inherits every operation. That needs each parameter object to be groupoidal, or its fillers to be determined by their boundary.

- *Covered:* the image term, and T.
- *The term with points Core(Y) and one arrow constructor over the (k − 1)-cores of the homs.* Covered at k = 2, where the parameter is a groupoid. For k ≥ 3 the parameter is not a groupoid, and lifting its arrows to J needs density for the homs. So it is covered only when the (k − 1)-core is itself a globe-generated term with its rule. With a (k − 1)-core from SUB it is not covered.
- *Not covered:* terms with a cotensor of Y as a parameter. The note says so. There is a real example, in §5.

## 4. The low cores

**The note says** the same argument gives (D)_W for every W whose cells at levels 1, …, d are invertible, and that this tests the sketch of `low-cores-higher-cuts.md`. **It does not.**

- The low cores' constructor is lax: B ⊗ Dᵈ → X, with V ⊆ [Dᵈ, Y] the full sub-object on the points whose principal cell is invertible. V keeps all higher cells of Y.
- Take d = 1. With a parameter P, the filler is a map P ⊗ I → W that is invertible at the points of P. Its mixed cells are arbitrary 2-cells of W between invertible arrows. They need not lie in J, and they are not determined by the boundary. So N × J is not an algebra.
- For the k-core the constructor is pseudo, its mixed cells are invertible, and the argument goes through. This is the only difference, and it is the right one: **the low cores escape because their term takes a cotensor of Y as a parameter.**

*Consistency.* Prop. 1 uses items 1–6 only. In the decorated structure with classes in every degree, which satisfies those items, density fails at (BʳN)^♯ for r ≥ 2 (`groupoid-core.md` §1.14). There every arrow of BʳN is invertible, so this is a W the note's claim would cover. The low-cut theorem of round 5 is compatible with such structures. So the low rule does not give density there, as expected.

The paragraph "The same for the low cores" should be deleted. The low-core theorem neither proves density nor is tested by it.

## 5. What earlier rounds settle

| Statement | Status | Source |
|---|---|---|
| Density from the six formers without descent | **No**, even with collapse | globe-density round, `answered/globe-density-derivability-analysis-2026-12-22.md` |
| Density is the same as "globes detect monos" | Yes | same, §6 |
| Density from items 1–6 and *pseudo* descent | **No.** The countable structure marks arrows, and its globes carry the least marking. So the interval with its edge marked fails (D) | r6 `-model`, `-descent` |
| Density from items 1–8 | **Open.** The decorated structures fail the lax restriction clause (walking triangle), and the freely weighted class collapses to the ambient | r6 `-restriction`; `groupoid-core.md` §1.17 |
| Detection for maps between *fibrations* | Yes. It does not give (D), where v is not known to be a fibration | r5 `-analysis` §4 |

Two consequences for the k-cores.
- **T fails in the countable structure**, for k = 2, by Prop. 1 at the marked interval. So a proof that T is the k-core must use the lax restriction clause. Items 1–6 with pseudo descent are not enough.
- **Another term works there.** r6 `-passing` §4 gives every k-core, k ≥ 2, by an image term that also evaluates factorisation objects of arrows of Y, which are cotensors of Y. So failure of density would refute T, and not the existence of a finite term.

## 6. Section 3 of the note

- **Step 1** holds. The poles are groupoid points, a globe of the hom is a globe of W one level up, and Lemmas D⁺ and D⁻ apply one variable at a time.
- **[Withdrawn 2026-12-22, `density-infinity-one-check-2026-12-22.md` §5: the formula is right, glued along A₁ × {0}. The "repair" below is only an alternative.]** **Step 2 has a wrong formula.** "The pullback of [I, I] → I along A → I is A ⊔_{A₁} (A₁ × I)" fails at A = I. The pullback is [I, I], the chain with two arrows. The pushout is two arrows with a common end. For the other projection the formula is right with A₀ in place of A₁, but then it does not give the map that is wanted.
- **Repair.** Define X^◁ → I as the *cartesian* fibration with fibres ⊤ and X and transition X → ⊤, by descent at the cartesian variance (item 8, "both variances"). Maps A → X^◁ over I are preserving maps out of the free cartesian fibration on A → I. That has fibre A₁ over 1 and A over 0. By the map clause over the lax arrow, such a map is a map A₁ → X and a map A → ⊤, with no further data. This gives existence and uniqueness together.
- With this the rest of Step 2 holds: E has fibres ⊤ and J, and if it is a cocartesian fibration its transition splits v.
- **Step 3** holds, and (EF) ⟺ (SEG). For (EF) ⟹ (SEG), pull J back along k. A groupoid point of A lies over 0 or over 1, so it lifts.

I have no proof of (SEG) and no countermodel.

## 7. Should r6 lead with density?

**Yes.** Closure is now settled at sketch level, so r6's first step is no longer a question. What is left of "is T the k-core?" is density and monicity, and density is the simpler and more general statement. Suggested content:

1. *Lead.* In every structure interpreting items 1–8, is every mono v : J → W through which every groupoid-parametrised globe of W lifts an equivalence, for every W? A proof, or a structure with proofs of each item.
2. *If not:* does some other finite term have the k-core's lifting rule, for example one with cotensors of Y as parameters?
3. *Monicity of t*, unless it is written in-house first.
4. *Fallback:* W an (∞,1)-category, in the form (EF) or (SEG).

*Known, to add:* Props. 1 and 2 with the step of §2; closure; the reduction to (SEG); the first and third rows of §5, so that nobody returns the decorated interval or proposes pseudo descent alone; the term of `-passing` §4 as the example for item 2.

*To remove:* closure as an open step, and the boundary comparisons as a required step.

## 8. Open items and owners

1. Corrections to `k-core-by-homs.md` (§§2, 3, 4, 6 here), (SEG), and monicity of t as an induction on k: "Verify coherence for homwise Steiner diagrams".
2. The rewrite of r6: "Get the groupoid core by comprehension".
3. A second reading of the collapse step in §2 and the repair in §6: coordinator to assign.
