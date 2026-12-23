# Check: (cells) in the inductive model, and Q0′ in the coinductive model

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. Independent of both authors: `cells-rule-soundness-2026-12-23.md` is by "Prove the whole kernel sound", and the proof of Q0′ (`kernel-soundness-61-check-2026-12-23.md` §3) is by "Find unbiased rules for the kernel". By hand, argument level. Read at the source: Ozornova–Rovelli–Walde arXiv:2603.11005 (ORW), §§4.2 and 5.3 to Cor. 5.31. Loubaton's statements (L) are taken as the two notes quote them.*

## Verdict

| Item | Verdict |
|---|---|
| (cells) in C, the inductive model | **holds**, in every context. No tower of inverses enters (§1.2) |
| (cells) in D, the coinductive model | holds |
| Q0′: Q(A ⊗ K) ≃ Q(QA ⊗ QK) | **holds**. Two steps written in (B-1, B-2) |

## 1. (cells)

### 1.1 The premise, for the sheet's present form

The first reading used Cell(X) = ∀(q : |W| → ℕ, e). The sheet now has [D, X] := ∀(q : W → ℕ, e : D ×_ℕ W → X) and Cell(X) := Core([D, X]). The object is the same.
- ℕ is the discrete set of numerals, so C/ℕ ≃ ∏ₙ C and [D, X] ≃ ∐ₙ [Dₙ, X], with the cartesian exponent. Core of a coproduct is the coproduct of the cores, so Cell(X) ≃ ∐ₙ Map(Dₙ, X).
- p ; c lies over suc by identities. So D is computed fibre by fibre: D₀ = ⊤, and D_{n+1} is Dₙ ⊗ ⟦D¹⟧ with each of its two ends collapsed to a point. By L Prop. 3.1.2.10 that is the suspension of Dₙ, up to a dual of Dₙ. A dual of a globe is a globe. So Dₙ is the n-globe, and only the names of source and target in a given dimension can be exchanged. This does not affect (cells).

So the premise says exactly this: **Map(Dₙ, X) → Map(Dₙ, Y) is an equivalence of spaces for every n.**

### 1.2 From cells of every dimension to an equivalence

There are two different statements, and only the first is the premise.

| | On n-cells | In C | In D |
|---|---|---|---|
| (a) the premise | equivalence of the *spaces* of n-cells, for each n | implies equivalence | implies equivalence |
| (b) ∞-surjective | every n-cell of Y with a boundary lifted to X lifts | does **not** imply equivalence | implies equivalence (ORW Lemma 5.28) |

- *(a) implies equivalence in C.* Objects of C are presheaves of spaces on Θ with the Segal and completeness conditions. An equivalence between them is a pointwise equivalence. Each θ is a finite iterated pushout in C of globes along globes, so Map(θ, –) is a finite limit of the Map(Dₙ, –), naturally. A finite limit of equivalences is an equivalence. Each θ uses finitely many globes of bounded dimension, so nothing is assembled along an infinite tower.
- *Where the danger would be.* A tower of inverses is what (b) produces. The paths in the space Map(Dₙ, Y) are the invertible cells of C, and not the coinductively invertible ones. So a map that only identifies cells up to a tower fails (a).
- *The test.* Let E be ORW's walking coinductive isomorphism. E → ⊤ satisfies (b) by definition. It fails (a) at n = 0, because 0 and 1 are distinct in E (ORW Remark 5.15). So the rule is silent about E, as it should be.

### 1.3 Contexts, and D

- Inv(f) is a proposition, so over a context it has a section as soon as it is inhabited at each environment. The premise at an environment gives the premise of 1.1 there. ✓
- D is full in C. It contains the globes, because every finite-dimensional object is complete (ORW Lemma 5.22). It contains ℕ. So Cell(X), for X in D, is the same object in D as in C, and the conclusion in C is the conclusion in D. ✓

## 2. Q0′

The reduction holds: Q0′ for – ⊗ ⟦D¹⟧ follows once [⟦D¹⟧, Z] is complete for every complete Z.

**The facts from ORW, read at the source.**
- The unit A → QA is ∞-surjective (Prop. 5.29 (1)).
- An ∞-surjective map between complete objects is an equivalence (Lemma 5.28).
- Q is the localisation at the ∞-surjective maps (Cor. 5.31).

ORW do not state base change in this passage. It is immediate, because ∞-surjective is a lifting property against the boundary inclusions of the globes. Fact (P), that an ∞-surjective A → B with B complete is the unit, holds directly: Q inverts A → B, and QB = B.

**The induction.** Put X = [⟦D¹⟧, Z].
- *(0).* X → QX is an equivalence on the fibres over each point (a, b) of Z × Z. Both fibres are complete, and the map between them is a base change of the unit. Core preserves these pullbacks, so Core(X) → Core(QX) is an equivalence over Core(Z)². ✓
- *(n) ⟹ (n + 1).* X(f, f′) → P is a base change of the unit of X′, and P is complete. So it is the unit of X(f, f′), and it is an equivalence on n-cells by (n) at Z(a, b′). The map X(f, f′) → QX(uf, uf′) is ∞-surjective with a complete target, since a hom of a complete object is complete. So it is the same unit. With (0) on the ends, X → QX is an equivalence on (n + 1)-cells. ✓
- The claim is made for all complete Z at once, so using it at Z(a, b′) is a correct induction on n. It is not coinduction. ✓

**Two write-ins.**
- **B-1, the last step.** The induction gives an equivalence on the spaces of n-cells for every n. To conclude that X ≃ QX one needs §1.2 (a), that globes detect equivalences in C. So Q0′ uses the semantic fact behind (cells).
- **B-2, the side.** Passing to homs keeps the side of the cylinder in L's convention, and the suspension in (0) may bring in a dual. The proof does not depend on that. Make the claim for both residuals of ⟦D¹⟧ together. Each step then uses the claim for one of the two, at a hom of Z or its dual, and complete objects are closed under homs and duals.

**Every K, and both variables.** Cubes are dense in C, so [K, Z] is a limit of iterated [⟦D¹⟧, –]. D is closed under limits, so [K, Z] is complete, for either residual and for every K. Then Q(A ⊗ K) ≃ Q(QA ⊗ K) ≃ Q(QA ⊗ QK), one residual for each step. ✓

This is the form that the other notes use: §61.3 item 4, (Glue_T) in D, (prod) in D, and the accessibility lemma.

## 3. Applied

- `kernel-coverage.md`: the row of (cells) and the two entries under "What still needs a reader".
- `kernel-soundness.md`: the row of (cells), the paragraph "In D", §61.3 item 4 and S.4.
- `descent-single-rule-soundness.md` §6: the entry for Q0′.
- `kernel-soundness-61-check-2026-12-23.md` §3: B-1 and B-2.

Nothing is left open on either item. Neither is machine-checked.
