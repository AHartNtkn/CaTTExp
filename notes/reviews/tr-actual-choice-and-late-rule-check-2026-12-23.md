# Check of `g-loops-all-shapes-2026-12-22.md` §§6–7 (PR 2474): Tr_n at the actual choices, and "as late as possible"

*2026-12-23, thread "Build comparison cells for closed binders", independent reader. Ledger S66. Level: argument.*

## 0. Verdict

- **§6, the general argument: holds, with one correction (S-1).** The correction makes the argument stronger, not weaker.
- **§7, the diagnosis: right.** In a Gray-enriched 𝔉 the interchanger χ is natural as an equation. So placing χ before or after a layer gives equal cells whose layers are whiskered by h or by h′. Factor lists are therefore not unique, and the across-object step of PR 2404 fails as argued.
- **§7, the repair: right, given one tie-break (T-1).** With it, Theorem G's use of (LF) works unchanged (§3).

## 1. §6

- **Step 1.** The second and third bullets hold. B-3′ is the reason for the second, and the definition of h-local for the third.
- **S-1. Top leaves never die.** The first bullet says "a top leaf dies exactly when its index cell goes to a unit". That is not so.
  - The top leaves are shape generators: legs, or the components z_{top,a}. γ does not substitute them. The search section of §6 says the same: "legs and tags are never substituted".
  - At a ↦ 1 the leaf becomes a scalar leaf, not a unit (`g-loops-structure-check` §7, the correction to Lemma E).
  - The removals u of Theorem G remove separators only, and P°(w) keeps every leg.
  - So every node keeps its top leaf, and steps 2–3 have an anchor at every node. Step 2 does not need Lemma T′ for survival.
  - This matters for one case the argument as written leaves unclear: a node whose index cell goes to a unit while h-local atoms over its boundary survive. Take ι_S over β and δ in ∂a, with a ↦ 1 and β, δ not units. With S-1 that node is still anchored.
- **Steps 2–3.** They hold. Repeated instances, at looped indices, are matched by index order, which is the order of the anchors.
- **Step 4.** It holds inside one hom, by (LF) and Proposition C. Across objects it needs §7.
- **What the argument rests on.** It also rests on the Steiner one-layer decomposition of §5.3 in dimension ≥ 3, which the author states.
- **The search.** It is weak evidence, as the author says: anchors and tags are never substituted. The control runs are a useful confirmation of that.

## 2. §7

- **The diagnosis.** Sliding χ past a cell in one of its arguments is the naturality of the interchanger, which holds strictly in 𝔉. So P₁ = P₂ in 𝔉, the two placements meet (N′), and their aligned layers are whiskered by h and by h′. This is right.
- **The repair: the rule and B-3′.**
  - Going from one placement to the other is a cell one dimension up, between two lists. It is not a new factor of Π(h).
  - The conjugated chosen cell has the same factors, reordered, so p_X still occurs once.
  - So B-3′ is not involved. The note's "these are h-local, so B-3′ still holds" is harmless, but it describes the wrong level.
- **The repair: substitution.** The rule is stable under putting P(X) in for p_X.
  - P(X) is parallel to p_X, so its factors lie in the same hom.
  - Naturality along a composite is the composite of the naturalities.
  - So χ passes every factor of P(X) exactly when it passes p_X.
  - The interchangers inside P(X) are cells in χ's arguments, so χ_h goes after them.
  - The rule should say this, but it follows from "as late as possible".
- **T-1. A tie-break is needed.** Two across-object interchangers χ₁ and χ₂ can both be pushed to the end, and each passes the other by naturality.
  - Then χ₁ ; χ₂ and χ₂ ; χ₁ are equal in 𝔉, but they whisker by different forms of each other's crossing.
  - That is Example X again, one level up.
  - The rule must fix their order, for example inside-out, by the nesting of the crossings in the tree, and left-first among crossings that are not nested.

## 3. Theorem G with the rule

Theorem G uses (LF) in two places:
- Lemma B's matching, through (N′) and B-3′, in R2;
- the agreement of aligned labels, through Proposition C, in steps 3–4.

Both are generic statements about w ≈ w′ over Γ. γ enters only afterwards.
- **Matching.** Lemma B pairs each surviving factor with the same generic factor on the other side, the same partner and block.
- **Labels.** The labels of those generic factors agree by Proposition C. It needs only a deterministic rule on the chosen cell's tree that is stable under the recursion P(h[args]) = Π(h)[P(args)]. "As late as possible" with T-1 is such a rule, by §2.
- **Removals.** An interchanger whose crossing has a γ-unit argument is removed by u, using (Unit) and Lemma U. Its position does not matter there.

So Theorem G goes through with the rule, given T-1 and S-1. Owners:
- the rule and T-1: "Settle what the surface may identify", in spec §5.4.2;
- S-1: "Review the conservativity reduction proof".
