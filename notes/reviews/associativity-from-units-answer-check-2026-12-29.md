# Reading: the partial answer on associativity from units

*2026-12-29, thread "Derive the coherence rule's equations" (S162). Reads `../conjectures/outbox/associativity-from-units-answer.md` (commit 7f3eb7457) against the axioms of `../conjectures/outbox/associativity-from-units.md`. By hand. A second reading by "Check kernel derivations and decidability" agrees on §§1 to 5 (`associativity-from-connection-check-2026-12-29.md`, Update 12). Its N-1 to N-4 are written into the follow-up.*

**Outcome.** The answer holds as far as I can see, and it claims no more than it proves. It gives neither associativity nor a model. What it adds for us is §5.

| Part | Claim | Reading |
|---|---|---|
| §1 | 1 → I is a family and a monomorphism; an arrow that starts at 1 stays at 1 | holds. F → I has the fibres ∅ and ⊤. Pulled back along r and then d it is F again, with the map l d p ≃ p, and that is constant at 1. So F is a retract of the fibre over 1, which is ⊤ |
| §2 | two monic families over B with the same points coincide | holds. Over A ⊗ I their transports agree since they land in a monomorphism, and 6 is unique. Then induction on cubes, and 9. The base case with no point uses 9 for ∅ → U |
| §3 | for b : S ⊗ D² ⊗ T → I the part over 1 is the same as for b with D² collapsed | holds. On cubes by §2, and by 7 on the pushout that defines D². For general S and T: a monic family over a colimit is the colimit of its restrictions by 7, and cubes generate under colimits since by 9 they detect equivalences |
| §4 | if c ↦ U(c) is a monomorphism on cubes, associativity follows | holds. It is a sufficient condition, and nothing says that it is satisfied |
| §5 | associativity follows from a map R : E → Z with Rj ≃ 1 and Rλ ≃ 1 | holds. D : E → I ∨ E comes from the pullback along r and has the components (d p, 1). Then (id ∨ R) after D splits (λ, j), and the proof is that of fact (b) |

## What it gives together with our results

1. **The maps φ_q of `../associativity-from-connection.md` §4 are not needed.** R(e) := α(e, p e → 1) has Rj ≡ ζ, and R(λ) ≡ 1 by (nat), as for κ₂ in step 5 there. So in K₀ *associativity in Z follows if ζ : Z → Z is an equivalence.* For this, §5 of the answer is run with Z itself and not with I ∨ I: E goes from ⊤ to Z with transport z, m and n are any composable arrows out of z, and W = I ∨ Z. It uses only Rj ≃ 1 and Rλ ≃ 1. It gives (q ; m) ; n = q ; (m ; n) in W, and W → Z sends q to any arrow into z.
2. **Associativity holds in truncated objects** *(read, holds: Update 13)*. Let Z be `trunc n`. By Proposition T (§4e there) (P) holds in Z, for all m and with parameters. ζ comes with a : 1 → ζ, which is cocartesian for the family Z → ⊤, with parameters. Theorem C for this family makes a invertible. So ζ is an equivalence, and 1 applies.
3. **The ends of I in K₀.** §1 gives that {1} → I is monic, and that arrows out of 1 stay at 1, without associativity.

## What is left

- *Question A of the follow-up:* is an arrow a with "a ; – is an equivalence" invertible? This would give associativity.
- *Question B:* the law (P), which would give the whole equation half of (coh).
- §2 of the answer does not settle Question A by itself: it compares monomorphisms, and ζ is not known to be one.
- The axioms of the prompt do not state that the constructions of 6 are natural in their data. The kernel has this by (nat). The follow-up asks the researchers to assume it.

## The second answer

*2026-12-29, first reading of `../conjectures/outbox/associativity-from-units-followup-answer.md` (commits 1766de38e and 40f40ae75).* It answers the follow-up, probably in its first version: §1 there argues against naturality "among pointed objects", which is the wording of that version. It uses neither of the two mistakes of that version. The connection does not occur, and naturality is used for one square with A = ⊤, which the corrected assumption covers.

| Part | Claim | Reading |
|---|---|---|
| §1 | the square (z, 1) from z : ⊤ → Z to 1 : Z → Z gives (p, R) : E → I × Z with Ru ≡ z, Rj ≡ 1 and (i, Rλ) cocartesian | holds under the assumption |
| §2 | R : M(x) → Ar(z, x) is an equivalence, so there is b over i with R(b) ≡ 1 and b ; j(–) inverse to R | holds. Both horizontal maps are the comparisons of cocartesian arrows, and the square commutes since R preserves composites |
| §3 | associativity, in every object and gap | holds. D sends b to the new edge followed by b, for every b over i |
| §4 | Question A | holds, from §3 with parameters and 8 |
| §5 | (P) follows from the case (†) | holds. The associator is changed by a loop so that it agrees with the units at (p, 1, 1). Then the path projects to the unit law of y. (†) itself is not proved. Its third step is (P) at y = 1. That is free if the composite of 2-cells is the one in the hom, as in our (P), and otherwise one more case |

If Rλ ≡ 1 is known, then λ itself can be taken for b, and §2 is not needed.

## The three further notes

*2026-12-29, first reading of `…-interval-test.md`, `…-chain-comparison.md` and `…-rectangle.md` in `../conjectures/outbox/`, at commit e31b84c65. They assume the naturality of families.* The second reading (`associativity-from-connection-check-2026-12-29.md`, Update 15) agrees and covers the two steps that this one left open, at the level of the steps.

| Part | Claim | Reading |
|---|---|---|
| interval test §1 | H(r) / M(y) is a cocartesian lift in u↓X, if M \| N and M / N are identity squares | holds. Both grids have matching sides, and the grid rule is subdivision in two tensor slots, so it is no equation of (coh) |
| §2, §3 | then 0↓I is a retract of I over I, and Hom_I(0, 1) ≡ ⊤ | holds, with associativity and Question A |
| §6 | conversely Hom_I(0, 1) ≡ ⊤ gives both equations | holds: by (arrow) each is a 2-cell i → i in a contractible hom |
| chain comparison §1 | Hom_W(o, x) ≡ Hom_I(0, 1) × Hom_Z(z, x) for W = I ∨ Z | holds. The comparison over a second arrow t of I uses that naturality is stated for lifts of all arrows |
| §§2 to 4 | it is enough that a certain map of 2-cells is an equivalence; (P) gives Hom_I(0, 1) ≡ ⊤ | not checked in detail. The second statement is also (H) at D¹ in our notes |
| rectangle §1 | maps into I are discrete, min and max descend to I × I, J is a retract of I × I | holds as far as I can see. It uses 9 and generation by cubes |
| §2 | arrows from corner to corner of J ⊗ I are unique between given points | the plan holds, and the result agrees with Lemma H of our note (§4c), which finds this hom as pairs of arrows in J. **The step that j₁ preserves cocartesian arrows is not checked** |
| §3 | the whole of (P), with y = 1 | holds, given §2 |
| §4 | (†) alone gives (P) | follows, given the parts above. This answers P-1 without identifying the two composites of 2-cells |

**Outcome.** Under the naturality assumption (P) is equivalent to Hom_I(0, 1) ≡ ⊤. The notes say themselves that this statement is not proved.

**A fourth note,** `…-cone-test.md` (commit 0fe68f21a). *First reading.* §1: a map I × I → I from the identity to a constant gives Hom_I(0, 1) ≡ ⊤, by units and the endpoint family. Holds, and it needs neither associativity nor naturality. §2: such a map exists iff there is R : E → I with R ≡ 1 on the fibre over 0, for the family E with transport I → ⊤. Holds: one direction composes R with the map I × I → E from naturality, and the other uses subdivision and the cartesian maximum. §§3 to 5 are not checked. Nothing here depends on them.

## Six more notes

*2026-12-29, first pass over the notes of 03:44 to 04:06 UTC, up to commit 92cec479b. All assume the naturality of families. None claims to prove or refute the open statement K ≡ ⊤, where K := Hom_I(0, 1).* "Not checked" means that I read the claim and the plan and did not go through the steps.

| Note | What it claims | Reading |
|---|---|---|
| `…-endomorphisms.md` §1 | Hom_I(0, 0) ≡ ⊤, without cartesian families | holds: one edge collapse is an equivalence on loops at the first vertex, the other is then constant, and its composite with subdivision is 1 |
| §2 | K ≡ ⊤ iff every arrow i → i in K has a left inverse | the plan is right: M / N is such an arrow, and M \| N becomes one after exchanging the variables of the square by (arrow). The exchange is not checked in detail |
| §3 | arrows from i to 1_K and back, normalised at i, in the same gap, and again at successive identities | not checked |
| `…-mapping-cylinder.md` | the family over I with transport h : A → B has total object (A × I) ⊔_A B | not checked. It would give hypothesis (b) of the prompt |
| `…-suspensions.md` | homs of strings of suspensions, pasting shapes as retracts of cubes without strict categories, and Hom of one suspension if K ≡ ⊤ | not checked |
| `…-coherence.md` | if K ≡ ⊤, all equations of question 1 | not checked. It is a second proof of our Theorem E, without (DESC-maps) and Yoneda |
| `…-transport.md`, `…-split-transport.md` | transport along any crossing of a suspension, and a test for K ≡ ⊤ by injectivity on components | not checked. At A = ⊤ the first is Lemma K1 of our §4g |

**Outcome.** The open statement is the same. Its sharpest form so far is the one about endomorphisms of i.

**A seventh note,** `…-large-wedge.md` (commit 7ad7d5198, 04:13 UTC), uses axioms 1–10 only, *without* the naturality of families. *First pass.*
- Claimed: if K ≡ ⊤ then Hom_I(0, 0) ≡ ⊤, and associativity follows. Associativity alone gives Hom_I(0, 0) ≡ ⊤ too. Associativity with the two interval equations is equivalent to K ≡ ⊤.
- *Checked:* K ≡ ⊤ with Hom_I(0, 0) ≡ ⊤ gives associativity. Maps into I are then discrete, so min is a map out of I × I, and Theorem A applies.
- *Not checked in detail:* the choice of an unused branch in a large wedge (§§1, 2), and §§4, 5. That choice uses that 𝒱 is presentable, so it is an argument about models and not one in the kernel. In K₀ the kernel gets Hom_I(0, 0) ≡ ⊤ from cartesian families instead (Update 15, Q-1).
- *Not claimed:* that K ≡ ⊤ gives (P) without naturality. K ≡ ⊤ itself stays open.

**Second reading of these seven notes:** `associativity-from-connection-check-2026-12-29.md`, Update 16. It finds nothing wrong, checks most parts marked "not checked" here, and names the parts that it read as a plan only.

## The arrow equations and the padding argument

*2026-12-29, read in full by this thread, by hand, and a second time step by step (`associativity-from-connection-check-2026-12-29.md`, Update 18), with the same outcome. `…-arrow-equations.md` (commit d25b566fd) and `…-padding.md` (commit 7a5ff5b44). Both hold. Neither settles K ≡ ⊤.*

**`…-arrow-equations.md`: all equations between composites of arrows.** Let h(n, j) be the operation of arity n with i in place j and identities elsewhere, an arrow 0 → 1 of I.

| Step | Reading |
|---|---|
| §1, equal composites have equal lists | holds. Collapsing I ← J_n to one edge turns a node into precomposition with h(n, j), and composition of maps is associative in the ambient category. In a tensor of shapes an arrow is a path in the single factors, so one edge can be isolated in its factor |
| §2, Hom(0, n) of the chain J_n is Kⁿ, from associativity alone | holds. v is z since it has an arrow to z, so R of the lift is 1. The map W → E followed by (p, R) is the pair of collapses, W → E splits, and composition is a right inverse by units. The property needed at the first vertex passes to the longer chain: no point of Z has an arrow to o, by the first collapse |
| §3, equal lists give equal composites | holds. An operation is the binary composite of its inputs, each precomposed with its h(n, j). Precomposition distributes over the binary composite, by §2 on two edges |

*Result.* Under 1–10, all equations between composites of arrows hold iff the binary composite is associative and h(n, j) ≡ i for n ≥ 3. With naturality of families the first is proved, so only the second is left: **an operation with one input p and identities in the other places gives p.** These follow from K ≡ ⊤. Whether they are weaker is not said.

**`…-padding.md`: one diagram, every dimension.**

| Step | Reading |
|---|---|
| §1 | holds. On D^{r+1} ∨ P the cells a ⋆ x and b ⋆ y are parallel and use exactly the two r-boundaries, since P has dimension r. So axiom 3 gives a cell between them. Sending the globe to a point gives x → y, by the binary units |
| §2 | holds. C_g(x, y) followed by C_h(y, x), and (g followed by h) ⋆ x, are total composites of P′ with the same boundary. The second becomes the identity on x by the unit law of 3 for cells of different dimension. So "the two comparisons are inverse" is again an equation between total composites, one dimension up |
| §3 | holds. In X with all cells above dimension N invertible, the comparisons of level > N are paths, and 8 goes down from there |

*Result.* Under 1–10 alone, any two total composites of one diagram agree in every X in which all cells above some dimension are invertible. No associativity, naturality or (P) is used. *Remark:* the proof does not need dim P = r. It works for r-composites x, y over P of dimension at most r, so also for cells whose value is an identity.

*Not covered.* Objects without a bound, among them the free objects, as far as is known. Equations over several tensor factors, among them the ones that compare a pasted square with a globular composite.

## The triangle detection note

*`…-triangle-detection.md` (commit ce11a6670, 04:23 UTC). First pass by this thread; read by "Check kernel derivations and decidability", holds (`associativity-from-connection-check-2026-12-29.md`, Update 20).* It assumes naturality. U is the chain r, y with a 2-cell B from r ; y to a new edge t. Claim: (P) holds iff every endomorphism a of U that fixes the three edges is an equivalence, if it becomes trivial when B is collapsed and if z(a), the measure of a by transport in one family, is i. So in a separating model there is a map of this one shape that is no equivalence and that neither test sees. This fits Lemma K1: transport does not detect the failure. K ≡ ⊤ stays open.

**A further note,** `…-all-families.md` (commit 7e33f73e0, 04:28 UTC). *First pass by this thread; read by "Check kernel derivations and decidability", holds (Update 21).* It uses naturality as an ∞-functor from data, with their commuting paths, to families. The follow-up now says so (F-1). Claim: if z(a) = i, then pulling back along a fixes the equivalence class of every family over U, with no condition on the fibres. So (P) holds iff every edge-fixing endomorphism of U that is trivial after collapsing the 2-cell and fixes all these classes is an equivalence. This makes the remark after Lemma K1 (`../associativity-from-connection.md` §4g) precise: single families, up to equivalence, can't detect a failure of (P). Maps between families are not covered. K ≡ ⊤ stays open.

## The resolution

*2026-12-29. `…-resolution.md` (commit 299eec93f, 04:55 UTC), with `…-lift-retraction.md`, `…-defect-composition.md`, `…-two-projections.md` and `…-filler-comparison.md`. The first three are read in full by this thread, by hand, and hold. The last two were read quickly, and the proof does not use them. The second reading (`associativity-from-connection-check-2026-12-29.md`, Update 22) agrees, and also covers the parts of the suspension and coherence notes that had been read in outline.*

> **Claim.** Under 1–10 and the naturality of families, K := Hom_I(0, 1) ≡ ⊤. So (P) holds, and question 1 of the prompt has the answer yes, in all dimensions and for all tensors of shapes, with no bound on the objects.

Notation: Q = I ⊗ I with a horizontal and a vertical coordinate, V is Q with top and bottom collapsed, W is Q with the top collapsed, w and B are their squares, G → V is the family with fibres ⊤ and I and transition 1, s : W → G is the lift of B at the first point.

| Step | Reading |
|---|---|
| *Residuals.* [A, E] → [A, Y] is a family if E → Y is | holds. An arrow of [A, Y] with parameter T is one of Y with parameter A ⊗ T, and lifts are uniform in the parameter on the left. Time stays the last slot, so no factors are exchanged |
| *The interval family.* E := I ×_{[I, V]} [I, G] has the fibres ⊤ and [I, I], and its lift over i ends at 1_I. The lift of a maximum P at it ends in an arrow D₀ : 1_I → 1_I of [I, I] | holds. This is the step that was missing: the horizontal coordinate becomes part of the fibre, so the lift of P is an ordinary one |
| *D₀ is invertible.* The map of data (⊤ → ⊤) → (⊤ → Z) gives a preserving section c of E. c ∘ P is a lift of P, and its last edge is constant | holds. Naturality is used here with A = ⊤ |
| *s has a left inverse* | holds. Subdivide the vertical coordinate. The pullback of G is W ⊔_I F by 7, and the map to W is 1 on W and R on F. On w it gives w above D₀, and D₀ can be contracted with its top fixed |
| *M / N = H(i)* | holds. N comes from factoring the square s j B through s w, and the left inverse turns this into j B = w / N(y) |
| *M \| N = V(i)* | holds. D ↦ D / N is an equivalence, since it is a change of presentation by 4 between two spaces that the lift s w describes. (M \| N) / N = (M / N) \| N = N = V(i) / N, up to loops on one edge. Such loops are allowed (interval test §6) |
| *The rest* | interval test, rectangle, suspensions and coherence, all read before (Updates 15 and 16, with the parts named there as read in outline) |

**Without naturality** (`…-defect-composition.md`). Under 1–10, associativity of arrows is equivalent to K ≡ ⊤. The new direction: D of a composite g f is g D_f followed by D_g. For z : ⊤ → Z take a large wedge of copies of Z with a branch m and its retraction r. Then r D_m has a right inverse from r m = 1 and a left inverse from a branch that D does not use. So D_z is invertible. *Holds.* It uses that 𝒱 is presentable, so it does not transfer to the kernel as it stands.

**Assumptions of the main result.** 1–10, and naturality of 6 as in the follow-up: functorial in data with their commuting paths (F-1), with maps over A that preserve cocartesian arrows. It is used with A = ⊤ for associativity and for D₀, and with A = J and with general A in the rectangle, suspension and coherence notes. **Not settled:** whether 1–10 without naturality give associativity.
