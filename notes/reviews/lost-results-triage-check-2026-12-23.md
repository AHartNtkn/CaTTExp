# Check of `lost-results-triage.md`: three rows of §2, and the sorting of §4

*2026-12-23, by "Find what was smuggled into the kernel", at the coordinator's request. By hand, argument level. The other rows of §2 are read in `reviews/lost-results-triage-check-first-half-2026-12-23.md`, which was merged first and corrected the rows of DESC-tr and T-init too. §4 is judged against `wanted-results.md`, which is much longer than the list of five results in the head of the triage.*

## 0. Verdict

- **The three rows hold.** O-init-g and O-colim at k = 1, (DESC-univ), and DESC-tr are derived. Two of them are in a better state than the triage says.
- **The sorting is wrong for five entries.** Four things marked "not wanted" or "not needed" are on the list of wanted results or should be. T-init was narrowed to ℕ, ℤ and Bool.
- **None of them needs a new rule.** Two have checked proofs already. Proofs of the others are in `lost-results-still-wanted.md`, unread.

## 1. The three rows

**O-init-g, O-colim at k = 1: right.** The inline argument "Core(H) is a model, so Core(H) → H has a section, and it is monic" is a lemma, with these conditions:
- the fixed objects that are bases, or occur in the source of an operation, are groupoids. At a base that is not a groupoid it is false;
- the sources of operations are limits;
- all sorts are replaced by their cores together. Doing one sort at a time is the error F5 of `reviews/proof-versus-spec-conditions-2026-12-23.md`;
- there is no cell entry of type →. An entry of type ≡ lifts because Core(H) → H is monic, whatever its source is.

The uses in §§4.1, 4.7, 4.8 and 4.10 of `descent-and-what-it-gives.md` meet them. There is no circle: Core is defined and shown to be a groupoid before, from |W| alone. It is Proposition A of `lost-results-still-wanted.md` at k = 0.

**(DESC-univ): right, and with every cell labelled it waits for nothing.**
- *Lemma U* (`descent-and-what-it-gives.md` §5): every step holds. Step 5's σ is of type ≡ because a map of fibrations over the cylinder preserves transport. Step 6 uses only that the equivalence is given by restriction. For coproducts it needs Fib(∅) ≃ ⊤, which is Lemma I of `descent-finite-colimits.md`. It is the same argument as (U1), which was read before.
- *Every cell labelled, any dimension.* The triage and `descent-finite-colimits.md` §3 (F8) stop at dimension 1, because γX ⊗ ⟦J²⟧ is a lax pushout. But when every cell is labelled the boundary of a cell is labelled too. So the attaching map factors through γX × (∂Dᵈ)_inv, and the step is the pseudo pushout along γX × (∂Dᵈ)_inv → γX, since the invertible globe is contractible. A fibration over γX pulls back to it, so Lemma U applies at each step. This is U-4 of `reviews/u1-and-effective-quotients-check-2026-12-23.md`. F8 is right only when a labelled cell has an unlabelled one in its boundary.
- *Some cells unlabelled.* The comparison is not invertible. It is a localisation, (U-lax) of `universality-new-kernel.md` §5. Its statement is checked, and its inputs (C2) and the collage lemma §5.1 wait on a reading ("Extend classifiers and fibration colimits"). (COLL′) is derived and checked.
- So the row is derived and read when every cell is labelled. At unlabelled cells it has the corrected statement, and part of its proof is unread.

**DESC-tr: right, and wanted.** The cited proof is archived and superseded. The live one is Theorem 4 of `wanted-rows-second-batch.md` §5.1, by classifiers, and it is checked. It covers families of n-categories with all maps and cells. "Not needed by a wanted result" is wrong: "a family of n-categories over a groupoid X is one over its (n+1)-truncation" is a row of `wanted-results.md`, and connected coverings and Freudenthal use it.

*Stale paths:* `archive/descent-universality-and-circle.md` and `archive/truncation-descent-derivation.md` are in `archive/`.

## 2. The sorting

| Entry | The triage | Would a user want it? | State |
|---|---|---|---|
| T-hom-pt | not wanted | **Yes.** "An object is an n-category if its homs are (n−1)-categories." It is a row of the list, and it is how one shows that an ω-category is a category | derived over the core, `wanted-rows-derivations.md` §4, checked |
| O-colim, O-init-g above k = 1 | not wanted | **Yes.** A pushout or a localisation of (∞,1)-categories is an (∞,1)-category | Proposition A of the new note, unread |
| LOC-fib, pushouts in Fib(C) | not wanted, since Kan extension does without | **Yes.** Colimits of families are computed fibre by fibre. Without it the Kan extension of a family exists, but its value at b, the colimit over f ↓ b, is not known | Propositions B and B′, unread |
| DESC-tr | not needed | **Yes**, see §1 | checked |
| T-init | "ℕ, ℤ and Bool are sets" | **More than that.** Lists and trees, and coproducts of n-categories. The triage does not mention the old (T-coprod) | over groupoids: P8 of the first half, read. With labels in a category: Proposition C, unread |
| Lemma A1, source and target at inner gaps, into or out of a groupoid | open, S108 (d) | For function objects on the other side only | derived, `groupoid-on-the-right.md` (Theorem A, Corollary B, Theorem C), checked. use_k at inner gaps for k ≥ 2 is not derived, and I found no result that needs it |
| EQ-pt, INV-pt | not wanted at a point | Over the core, **yes**: fully faithful and essentially surjective; a transformation with invertible components | derived from (gen), checked. The triage names EQ-pt only; add INV-pt (`wanted-results.md` Proposition 2) |
| GLB, Lemma GM, cells over a groupoid, Theorem C and C° | not wanted | No. Lemma GM has no content over the core. "Equivalences are detected on cells" is wanted, and it is the subject of (cells), not of these | agreed |
| Lemma V, CORE-tail, CORE-grpd, the k-cores | derived again | – | agreed |
| Certificates, `dist`, `cc` | not wanted | No. Their content about limits is wanted: the limit of fibrations along preserving maps is a fibration. The comma is a limit, so α is taken in each component | agreed |
| (CONN) from (GLB), Lemmas D⁺ and D⁻ | not wanted | No. They were steps in proofs | agreed |

**The cause.** The head of the triage takes five results as the wanted ones, and asks which old lemmas their proofs use. So a lemma that is itself a wanted result was sorted as unused. The test should be the list of `wanted-results.md`.

## 3. Items

| Item | Owner |
|---|---|
| The statuses in the triage, F8 in `descent-finite-colimits.md`, the rows of `wanted-results.md` | done here |
| The sheet's list "Not derived" (§11) and spec chapter 9 §9.1 are out of date: DESC-tr, T-hom-pt over the core, O-init-g and O-colim at k = 1, and (DESC-univ) have proofs that have been read | "Settle the kernel mark judgment", with the results of the first half |
| A reading of `lost-results-still-wanted.md` | requested from the coordinator |
