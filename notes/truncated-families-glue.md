# Truncated families and descent

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request (ledger S108 (b)). Argument level, **read** (`reviews/truncated-families-glue-check-2026-12-23.md`, T-1 written in). Descent is (effective)⁺ with its two clauses (`descent-is-effectivity.md`, `descent-one-rule.md`), with (DESC-maps)⁺ derived in §4 there.*

## 0. Outcome

1. **(DESC-tr), as the lost rule stated it, is derived.** The rule said that families of n-categories over a groupoid X are the families over ‖X‖ₙ₊₁. That is Theorem 4 of `wanted-rows-second-batch.md` §5.1 (read), through `directed-classifier.md`, which now has a §5 against the present rules. For a pointed connected X, Theorem 4a there needs descent at ≡ only. The sheet lists it as derived (`spec/kernel-summary.md`, "Families"). The phrase "(DESC-tr)" among the open items of S108 (b) is **stale**.
2. **Gluing preserves truncation.** If a family over a glued base has n-truncated restrictions to the pieces, it is n-truncated. This holds over every pseudo pushout and over the cylinder A ⊗ I (Proposition below). So (effective) glues families of n-categories to a family of n-categories, and no rule of its own is needed.
3. **The wanted row** "Families of n-categories over a groupoid X live over its (n+1)-truncation" (`wanted-results.md`, the row on cores and truncation levels) is item 1. No other row needs (DESC-tr).

## 1. Truncation is local on the pieces

Let S be glued from pieces S_i: S = B ⊔_A C at ≡, or S = A ⊗ I at →. Let p : E → S be a cocartesian fibration. Say that E is **n-truncated over S** if its relative δ_n is invertible: the map from E to the relative cotensor, at the shapes of `trunc n` (sheet §9), taken over S.

> **Proposition.** E is n-truncated over S iff each restriction ι_i*E is n-truncated over S_i.

*Proof.*
1. *The relative cotensors are fibrations.* For a fixed shape K, the vertical cotensor V_K(E) → S is a cocartesian fibration, with transport applied pointwise in K (`reviews/descent-maps-finite-form-check-2026-12-23.md`). δ_n uses the right cotensors, with K on the right, and that note's cotensor has the parameter on the left. The two lifts, pointwise along K ⊗ I and on arrows along I ⊗ K, agree, because the vertical squares of ℓ are invertible (from j) and the swap comes from (prod) (T-1 of `reviews/truncated-families-glue-check-2026-12-23.md`). It commutes with base change: ι_i*V_K(E) = V_K(ι_i*E). Its source and target in δ_n are limits of such cotensors over S, so they are fibrations too, by base change and composites (`fibrations-by-lifts.md` §4).
2. *δ_n is a map of fibrations.* It is built from the constant map E → V_K(E). That map preserves lifts, since a lift of e goes to the constant family at the lift.
3. *A map of fibrations over a glued base is invertible iff its restrictions are.* (DESC-maps)⁺ makes the map object over S the pullback of the map objects over the pieces. So inverses on the pieces, with the cell of type ≡ between them, glue to an inverse over S. This is `descent-is-effectivity.md` §4 at → and `what-could-still-go.md` §2 at ≡. The restriction of δ_n(E) to S_i is δ_n(ι_i*E), by 1. ∎

*Over a point.* Each point of S lies merely in a piece. The full image of Core(B) ⊔ Core(C) in S receives the two legs and the gluing cell, so it is all of S. At → this is the core of S in `descent-is-effectivity.md` §4. So "every fibre is an n-category" is also tested on the pieces. The Proposition is the family form of this, with all cells.

*At finite colimits.* Every finite colimit is reached by attaching cells (`descent-finite-colimits.md`), so the Proposition holds over it by induction.

## 2. What to change

| Item | Owner |
|---|---|
| S108 (b): replace "(DESC-tr)" among the open items with "derived: Theorem 4, and gluing preserves truncation (`truncated-families-glue.md`)" | this thread (done in the same PR) |
| A reading of §1 | requested from the coordinator, low priority: no wanted result waits on it |
