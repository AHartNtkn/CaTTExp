# Should descent be stated for both sides of ⊗?

*2026-12-23, ledger S125 item G. By "Make the kernel uniform in CaTT style", at the coordinator's request. It judges `descent-four-variances.md` §3 by standard 14. **On the sheet since 2026-12-23** (§§6, 7; chapter 9), after a reading of that note by "Get the groupoid core by comprehension". The reading: the dictionary of the four variances is right, every construction keeps the side, and the two-sided rule is sound. It found the one-sidedness of X.N independently (§3 here). It also says exactly what the mirror gives: a derivation from the kernel with both sides goes to its mirror derivation. It gives no derivation of the mirror rule from the one-sided kernel.*

## 0. Verdict

**Yes.** The rule is stated for a cell of gluing that stands *before or after* the base object, as every other rule of the kernel speaks of cells in any gap. It counts as one assumption, but it is stronger than now as far as anyone knows, and the sheet should say so. One more place on the sheet is one-sided and has to change with it: the extended carrier X.N (§3).

## 1. Are D7 and J10 worth it?

They are one wanted result: families over an object with 2-cells, where the 2-cells may act in either direction. It is on the list that was made from outside sources, as a standard theorem.

*What a user gains, honestly.*
- Over a base without directed 2-cells nothing changes. Categories, graphs, monoids and groups are such bases.
- When the fibres lie in a small family, the classifier with the opposite category gives part of it: a family can be dualised fibre by fibre, for fibres that are (∞,1)-categories. I have not checked that this gives the families themselves over the mirror comma.
- What is new is to glue *arbitrary* families that are contravariant in 2-cells. *Example:* a 2-category given by objects, arrows and 2-cells, and a family over it in which a 2-cell f ⇒ g gives a map from the action of g to the action of f.

This alone is a modest gain. I would not add a second rule for it.

*The other gain is larger.* With both sides the kernel is closed under the mirror. Then every theorem has its mirror image, with no second proof. Today each result that uses descent holds for one side, and the mirror statement is unproved. The notes on groupoids on the left and on the right of ⊗ show the cost: two long notes for one statement and its mirror.

## 2. One rule, or two on one line?

*Ask where the one-sidedness comes from.* It is not a fact about families. A cell between maps T → E can stand before or after T, and the kernel treats the two gaps alike in the coherence rule, in (eqv) and in (arrow). The definition of Fib(X) picks the gap after T, and (effective) inherits this. So the present rule is the general one with an arbitrary choice made in it. By the question "is it a special case of a better one", it is.

*The better one* has the gap as a parameter, and nothing else:

> Let the gluing cell stand after A, S = A ⊗ I, or before it, S = I ⊗ A, and let the fibrations be those whose arrows stand in the same gap. Then (effective), as now.

*Tests that it is not two rules joined by "or".*
1. The two cases have the same reason. The proof of soundness of one is the mirror of the other, word for word.
2. The parameter is one that the kernel has already.
3. Leaving a case out makes the statement longer, since the side has to be named.

The sign v (cocartesian or cartesian) fails the first of these as a parameter *of the rule*, since it is derived. It stays out.

*Against it, and why this does not decide.* A narrower rule is a gain by itself. But this narrowing is not by a condition with a meaning. It is a choice of left or right.

## 3. What else is one-sided

`descent-four-variances.md` §2 says that (effective) is the only rule that the mirror does not preserve. **Since S126 this is not so.** The source N ↓ X of a last entry contains an arrow r between maps W → P, which stands after W. Its mirror has the arrow before W. Before S126 the clause had the same fault, since "fibration of either variance" meant the two on one side. It matters: (universal) on the mirror side is proved from last structures with a source E ×_S X, for E a fibration of the mirror kind, and (ext) gives that source only from the mirror comma.

*Repair:* "r an arrow of P between their images, **in either gap**". It is sound by the mirror image of the present argument, since the mirror of the standard model is again Cat_ω with the other order of ⊗, and base change along a fibration of either kind preserves colimits there. This is worth doing even if (effective) stays as it is: the clause then has no choice of side in it.

*Not one-sided:* Core(Y) is written with X ⊗ I. The mirror definition gives the same object, by the notes on groupoids on both sides and (core-grpd).

## 4. The count

- *Assumptions:* eleven, as now.
- *Cases of (effective):* now two, ≡ and →, and neither follows from the other. Then four, two for each side. The independence of ≡ and → holds on each side, as the mirror of the present models shows it. **Whether one side follows from the other is not known**, neither for → nor for ≡. No derivation and no model is known.
- *Rows for soundness, Theorem R, canonicity and decidability:* the mirror images of the present ones. They have to be read with both sides present at once. I expect no trouble, since each row speaks of one rule at a time.

The sheet should have in "How they are counted": *(effective) has two independent cases, ≡ and →. It is stated for both sides of ⊗. Whether one side gives the other is open.*

## 5. What is next

| Item | Owner |
|---|---|
| The rows for the mirror side in `kernel-soundness.md` and `kernel-coverage.md`, with both sides present at once | "Prove the whole kernel sound" |
| A reading of the sheet text: §6 X.N, §7 *Side* and (effective) | the coordinator is asked to name a reader |
| A derivation of one side from the other, or a model that separates them | "Settle the kernel mark judgment" |
| What the classifier gives for the mirror families with small fibres (§1) | "Settle the kernel mark judgment", with the item above |
