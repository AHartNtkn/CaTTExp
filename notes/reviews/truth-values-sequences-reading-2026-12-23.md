# Reading of the notes on sequences, the second stage and precision (S125-R)

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. The notes are `truth-values-from-initial-algebras-sequences-2026-12-23.md`, `-second-stage.md` and `-precision.md` (commit 9115b2f7). By hand, each step redone. Nothing is checked by a machine.*

## 0. Verdict

**All three hold.** I looked for a gap in the sites, the dimension argument, the section on congruences and the uses of choice, and found none that changes a statement. There are four small points (§5). None has to be repaired before the notes are used.

What is now known, with D₁ the first quotient for truth (binary streams, "has a 1") and A₁ the first quotient for reals (fast rational sequences):

| | Finite-fibre covers | Coordinate covers |
|---|---|---|
| Sequences in D₁ or A₁ lift, at least locally | no | no |
| D₁ has countable joins, A₁ has limits | yes | no |
| The second quotients are Σ and R | yes | yes |
| ⊥ ≠ ⊤ in Σ and 0 ≠ 1 in R | yes | yes |

**So the two models refute a method and not the wanted result.** Both are Grothendieck toposes, where ⊥ ≠ ⊤ is known.

## 1. The two sites

- *Finite-fibre covers.* The bound on the fibres is multiplied under composition and kept under pullback. ✓
- *Coordinate covers.* Pullback along Z → Y over H gives Z_F. For composition: a partition of Y_F, with a cover by F_i over the i-th piece, is refined by the list F ∪ ⋃F_i and the pulled-back partitions. So the class described is closed, and every covering sieve contains a finite clopen partition of one Y_F. ✓ Every coordinate cover is a finite-fibre cover, with bound 2^|F|.
- *Subcanonical.* A finite cover is a continuous surjection of compact Hausdorff spaces, so a quotient map. Maps that agree on the kernel pair descend. ✓
- *Points.* A cover of a one-point probe is a finite non-empty set of points, so it has a section. So opens and real functions can be compared at one-point probes. This is used in §§2, 4 and 5 of the first note, and only for opens and functions, or for ⊥ ≠ ⊤.
- *The quotients.* ∃n dₙ = 1 is forced on Z iff the image of Z lies in the open set of d, by compactness. For a sequence of D₁-opens the finite-fibre site uses a finite closed shrinking. The coordinate site has no such cover, and the note correctly refines the finitely many presentations instead. ✓

## 2. Sequences do not lift

I redid the argument with the variable indices.
- *Freezing.* With i₁ = 0, rⱼ = iⱼ + 1 and iⱼ₊₁ > M_{rⱼ}, the test at rⱼ reads all of i₁, …, iⱼ, since m_{rⱼ} ≥ rⱼ, and none of the later ones. ✓
- *The box.* The side bⱼ₋₁ is chosen below all of cⱼ, …, cₖ. So on the face tⱼ = 0 every one of the first j coordinates is below cⱼ, and Kⱼ is false there. On the face tⱼ = bⱼ it is true, for all values of the other coordinates. The order of choice, last coordinate first, is what makes this work. ✓
- *Dimension.* The 2ᵏ closed sets F_v cover the cube, at most k of them meet at a point, since a fibre has at most k points, and F_v misses the face tⱼ = 1 − vⱼ. The average g of the vertices keeps each face. A fixed point of the clamped map t + z − g(t) is not on a face, so g(t) = z. But the values of g lie in finitely many simplices of dimension at most k − 1. ✓

So neither (D₁)^ℕ nor (A₁)^ℕ is covered by sequences of codes, even for increasing sequences and after passing to a subsequence. Coordinate covers are finite-fibre covers, so one argument serves both sites.

*The output.* In the finite-fibre site one pullback of b : C → I along a function on Y gives a code for any open set or real function. ✓ In the coordinate site a section over H depends on finitely many coordinates, because the other coordinates form a connected cube on which the bits are constant. The union of the Uₙ and the weighted sum do not. A least upper bound in D₁ would have to agree with the union at each point, so there is none. ✓

## 3. Other congruences on trees

> For any bounded poset L with countable joins and ⊥ ≠ ⊤, and w a tree over the two constants: e(w) ≤ z iff (T(w) implies z = ⊤).

This is right, by induction on w. It is general and uses no site. So equal truth gives equal value. The converse uses the sites: at a point T(w) is true or false, so equal values at every point give equal opens. Hence the image of the trees in L is D₁, for every L.

If a congruence for infinite tuples contains the laws of countable joins, keeps ⊥ and ⊤ apart, and has a projection whose countable power is a cover, then the joins descend, and the quotient is such an L. Then sequences in D₁ would lift. So there is no such congruence in either model. ✓

**What this means for the exact criterion** (Known 8 of the second prompt). It asks for *some* object K of leaves. With K empty it fails in both models, though a truth algebra exists there. So leaves beyond ⊤ and ⊥ are needed in general.

## 4. The second stage and precision

**Second stage, coordinate site.**
- *Saturated sets.* Two points of a fibre Yₓ are equivalent if no clopen of Yₓ separates them. Choosing the same digits of x for both gives equivalent points of the fibre of Y_F, in the same piece of any partition. So sections given locally are saturated too. ✓
- *Neighbourhood lemma.* V is relatively clopen over a basic cylinder W, and W is a countable union of clopens once its finitely many coordinates are revealed. So V is in D₁(Y). The bump works on one cover for all precisions, which is what A₁ asks for. ✓
- *D₂ = saturated opens, A₂ = invariant functions.* The first by Lindelöf. The second by a weighted average of finitely many real constants, which are in A₁. ✓
- *D₂ ≅ Σ and A₂ ≅ R.* h reflects the order, or closeness, so it is monic. A sequence in the image then has exactly one sequence of preimages. No choice is used there. ✓

**Precision.** The estimates are right: 2eₙ from one name of the limit, 3(eₙ + eₘ) and the shift by 2 in the converse, eₙ + eₖ + 3eₖ₊₂ for the limit, and the increasing sequence (xₙ − 3eₙ)/4. So:

> A₁ is complete iff every fast sequence x in A₁ merely has rationals tₙ with |xₙ − tₙ| ≤ 2eₙ. It is enough to test increasing sequences in the unit interval.

- *The binary principle.* Lifting for all sequences is equivalent to choosing, for all n at once, one true statement of xₙ < 2/3 and xₙ > 1/3. In 3 ⇒ 1 the integer bound is found by a search that ends, so its least result is unique and nothing is chosen. ✓
- *Lifting for truth gives lifting for reals.* ✓ The converse fails in the model of the note on length. I checked the parts this rests on: §2, §5, and the block of rank 2 in §§3, 4. There every invariant real function has a name on the same probe, because its approximations are functions of its values. The union of infinitely many untouched blocks is not a countable union of invariant clopens. ✓

**A consequence worth stating in the prompt.** The approximation test gives 0 ≠ 1 in R, since A₁ is then complete. It is weaker than lifting, and so weaker than countable choice. It is not necessary: it fails in the coordinate site, where 0 ≠ 1 in R.

## 5. External choice, and four small points

*Choice* is used outside the models only: for the Lindelöf families, for the list of approximants on each probe, and in classical topology. The statements proved inside a general 𝓔, which are the formula of §3 and all of the precision note but its examples, use none. I checked each unique choice there: the preimages under h, the least successful index, the limit L.

- **Q-1.** *Sequences,* §1 shows that each slice has initial models. The setting also asks that pullback keeps them. The argument is in §2 of the note on length: dependent products send models to models, so pullback has a right adjoint on models. It applies to these sites word for word.
- **Q-2.** *Sequences,* §5: "separating the constants" has to be read inside the topos, as ⊥ = ⊤ implies false. If the constants are only different as global elements, they may agree over part of H, and the argument at points does not apply there.
- **Q-3.** *Sequences,* §1: the maps a : Y → H need not be surjective. The argument of §2 here applies because the lift is over the terminal probe, whose covers are surjective.
- **Q-4.** *Precision,* §3: the strictness of "lifting for truth gives lifting for reals" rests on the note on length, which has its own reader.

## 6. For the second prompt

| Place | Change |
|---|---|
| Known 4, "For I = ℕ this is not known", and question 2 | By the note on length (its own reader). From the notes read here: the iteration stops after one step in the first model and after two in the second, and in neither do sequences lift at the first step |
| Known 8 | Add: K cannot always be empty. In two Grothendieck toposes no congruence on trees over ⊤ and ⊥ alone will do, though truth algebras exist |
| Known 7 or 9 | Add: 0 ≠ 1 in R if every increasing fast sequence of classes of fast rational sequences merely has one rational approximation tₙ for each term, with error 2·2⁻ⁿ |
| Question 1 | Unchanged. Both models are Grothendieck toposes, so they are no countermodels |

## 7. Items

| Item | Owner |
|---|---|
| The changes of §6 in the second prompt | "List wanted results from the literature" |
| Readings of the notes on length and on null quotients | "Get the groupoid core by comprehension" |
| ⊥ ≠ ⊤ in Σ for every 𝓔 | open, S125-R, "List wanted results from the literature" |
