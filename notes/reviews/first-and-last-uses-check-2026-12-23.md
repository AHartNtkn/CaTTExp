# The researcher's comparison test for signatures, against every signature in use

*2026-12-23, ledger S122. By "Find what was smuggled into the kernel", at the coordinator's request. Read: [`first-and-last`](../conjectures/answered/first-and-last-2026-12-23.md) and its [proofs](../conjectures/answered/first-and-last-proofs-2026-12-23.md) (commit 81cb1010), compared with [`signature-places.md`](../signature-places.md). The question here is what belongs on the sheet. The proofs, the pasting lemma among them, are read and hold (`first-and-last-comparison-check-2026-12-23.md`), and I assume them. That reading and `three-researcher-notes-judged.md` §1 come to the same choice for the sheet. I had formed mine before I saw them. New here are §1 and the count of uses in §3. Argument level.*

## 0. Result

1. **The test allows every signature used by the 53 rows,** the (∞,k)-core for every k included (§1).
2. **It is one idea,** and a good one: an entry is allowed if a cone of carriers lifts to a cone of structures. But that is a condition on models. What a checker would run is a recursion with several judgments, and its basic cases are the ones of `signature-places.md` (§2).
3. **X[q] does not earn its place as a general clause** (§3). By the pasting lemma every q says the same as `grpd_k` for one number k. So X[q] is the present clause with a better reason. It serves only the cores: the groupoid core, which `signature-places.md` §3 derives (read), and the (∞,k)-core, which `k-core-by-classifier.md` derives (being read).
4. **For the sheet: the table of places, with the comparison as its stated reason** (§4). Take over nothing that no wanted result uses.

## 1. The signatures in use

I went through the two tables of [`signature-places-uses-check-2026-12-23.md`](signature-places-uses-check-2026-12-23.md) §1 with the rules of "How to check the table".

| Signatures | Why they pass |
|---|---|
| first, every target a carrier: ℕ, trees, colimits, ⟦Θ⟧, D, the quotient, BAut(F) | a carrier preserves limits. The entry q : T → X into another carrier is a projection too |
| first, target a limit of carriers: Img, truncations, \|W\|, fibration data in the classifier, inverses into R ×_{a′} X | the rule for ∀ in the limit row, over the base t. No transposition is needed |
| first, source a last structure: [G, X], the cell w of BAut(F), pullbacks over a base | a source only has to act on maps, and the inputs inside are fixed |
| last, source X with fixed inputs beside it: A\C, C/A, commas, cells | the tensor rule |
| last, source N ×_P X: functions, [D, X], Π, loci, M-sets, Cl, Rep, El⁻, cocones | the rule for a displayed fibration |
| streams, trees with label-dependent branching | the same two rules. Targets only act on maps |
| Core as X ⊗ I → X × I invertible | both ends pass the colimit row |
| Core and the (∞,k)-core as X[q] | the projection rule for a restricted carrier |
| (nat) at C | the fourth row, on C alone. It applies to a signature that is neither first nor last, which `signature-places.md` left unsaid |

The known false signatures are refused, as the note says: X × X and A ⊔ X as inputs, [I, X] → X in a last signature, z : ⊤ → X with p : X → A, and (nat) at B\A.

**What it allows beyond that, and who uses it.**

| Extra | Use in the 53 rows |
|---|---|
| a coinductive target of a first entry, S → Stream(X) | none |
| X ⊔ X, \|X\| and other first structures as one input of a last entry | none. X ⊔ X → F is two entries, and \|X\| → K for a fixed K is X → Core(K) |
| a fixed family over an expression that is itself extended, as for the second label of a tree | none that I found. It can be curried |
| X[q] together with the carrier in a target, or with several carriers | none |

## 2. One idea, or a list

*The idea is one.* "First" and "last" are the limit and the colimit row. (nat) and the action on maps are the same rows with one leg. So the table explains, in one sentence, why a first entry is judged by its target, a last one by its source, and (nat) by the source of C. `signature-places.md` gives the same conditions without a common reason.

*The rule that is checked is longer.* "The comparison is invertible" is not something a checker can read off. The proofs file gives what it does run:

- the judgments fixed, back, forth, limits, colimits, act, preserves_limits, preserves_colimits, by mutual recursion on nested signatures, with two sets of marked variables (M, and M ∪ Y);
- side conditions: a fixed base, unbased for the colimit row;
- the basic cases: variables; fixed inputs beside one input; pullback along a displayed fibration over a fixed object.

The basic cases are the three parts of the table of places: a carrier, K⃗ beside it, and Y.N. The recursion for act is its grammar F. So both texts rest on the same list, and it is irreducible in both. The recursion for limits and colimits is the only additional part, and it is what allows the extras in §1.

## 3. X[q]

*What it says.* Restriction of diagrams in X along q : P → Q is invertible, for a map q of pasting diagrams.

*What the lemma does to it.* Every q gives the empty condition or `grpd_(d+1)` for one number d. So there is a family of conditions indexed by k, and not by q. The note itself recommends writing the entries Inv(ev_(d+1)) in the kernel. That is the sheet's present clause.

| Question | Answer |
|---|---|
| Does it have a single use? | One kind of use: Core, and the (∞,k)-core. In a *first* signature the same datum is an ordinary entry and needs no clause |
| Is it an assumption? | Yes: (∞,k)-categories are closed under colimits. The note says so ("What this costs") |
| Is it a special case of something better? | At k = 1 it follows from descent at → and (tensor) (`signature-places.md` §3.2, read). For k ≥ 2 the same is claimed in `k-core-by-classifier.md` |
| What is new in it? | The reason why *these* conditions are allowed and others are not. "Every endomorphism is an identity" looks alike and fails to survive gluing |

By the standard for additions, a clause whose content follows from the other rules goes. **If the proof for k ≥ 2 fails,** the clause stays for that row, in the form of a number k. The lemma is then its best justification.

*What is paid for dropping it.* Rows that use Core then rest on descent at → and (tensor) as well. No row is lost.

## 4. Which one for the sheet

| | table of places | comparison test |
|---|---|---|
| signatures of the 53 rows | all, if the (∞,k)-core is derived | all |
| what is checked | a grammar and the two ends of an entry | a mutual recursion of eight judgments |
| signatures that are neither first nor last | a correction is needed | covered |
| base of a first signature | carriers over an object | keeps the displayed base t |
| clause for the cores | none, if `k-core-by-classifier.md` holds | X[q] |
| argument for canonicity and Theorem R | the present one, for a smaller or equal class | has to be extended. The note says so under "Scope" |
| says why the condition is right | no | yes |

**Recommendation.**
1. The rule on the sheet is the table of places, with the corrections already sent.
2. Below it goes one sentence of reason, taken from this note: *a first entry is allowed because its target preserves limits, a last one because its source preserves colimits, and (nat) because the source of C does not move.* This makes the table a list of the simplest cases of one principle, which is how the note itself describes it at its end.
3. The comparison test itself belongs in chapter 9 or `kernel-soundness.md`, as the general theorem that the table is an instance of. If a wanted result ever needs X ⊔ X as an input or a coinductive target, that theorem says what may be added.
4. X[q] is not taken over. The pasting lemma is kept as a result on the clause, for as long as the clause stands.

## 5. Open items

| Item | Owner |
|---|---|
| `k-core-by-classifier.md`, on which the last line of §3 depends | "Review the conservativity reduction proof" |
| The text of the sheet | "Make the kernel uniform in CaTT style" |
