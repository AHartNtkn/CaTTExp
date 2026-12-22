# Independent check: older semistrict conservativity proofs (R3.2–R3.11 and round 1, Response 11)

*Thread "Check the older semistrict conservativity proofs" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbBwT5BmZKUMYGfN1wRH4Jy4`), ledger S19. Subjects: Responses 2–11 of `conjectures/answered/semistrict-surface-conservativity-r3-2026-11-27.md` (cited R3.n) and Response 11 of `conjectures/answered/semistrict-surface-conservativity-2026-11-24.md` (cited R1.11). The parts of R3.5 and R3.6 already covered by `semistrict-surface-answers-2026-12-22.md` §2 were not repeated.*

"Argument level" means each step was re-derived or followed on paper. "Construction level" means the construction was read and no gap was found, but not every compatibility was re-derived. Nothing here is formalized. All statements are about the **raw-parallel** binary relation ≈ʳ_S and the inhabitation sense of conservativity.

## 1. Verdicts

| Claim | Verdict |
|---|---|
| R3.2–R3.5: ≈ʳ_S is conservative over CaTT in every finite context and degree, S ⊆ {A, U, I} | **holds**, argument level, given the inputs in §2 |
| R2.227, R2.230 (reduction to equal-rank word equations), used by R3.5 | **hold**, argument level |
| R1.11: ≈ʳ_S is conservative over CaTT and CaTT_G at Σᵏ(finite 2-computad), k ≥ 1 | **holds**; follows from §3 |
| **Extension of R1.11:** ≈ʳ_S is conservative over CaTT_G at ΣΛ for **every** finite computad Λ and every S ⊆ {A, U, I}, in both coherence forms | **proved on paper** here (§3); independently checked 2026-12-22 (§6) |
| R3.6 (positive insertions) | **holds**, argument level |
| R3.7 (lower insertion and pruning), R3.8 (mixed contraction flags), R3.9 (strict lower diagrams, grafts), R3.10 (normalized charts) | main steps followed, no gap found; lemmas of Finster–Rice–Vicary taken as cited |
| R3.11 (operad action and low-site comparison) | main steps followed, no gap found; the higher coherence was checked by reducing it to equalities of substitutions (§5), not square by square |
| Catt_sua is conservative over CaTT in every finite context and degree | **supported, with less certainty than ≈ʳ_S**: no gap found in R3.6–R3.11, under the two limits just named |

## 2. R3.2–R3.5

**What makes the rank step work.** Fix the lower data. At rank r the equations of D_r say that temporal composition forms categories and that each product F_j, j < r − 1, is a functor on pairs with a given object map. No equation relates two functors. The free algebra on a list of variables is therefore built by repeated coproducts of discrete categories over a fixed set of objects: the free category on the variables and opaque applications, plus the images of the products. Such coproducts are homotopy coproducts, so the homotopy-coherent free algebra is discrete. This is an independent reason for R3.4's extension theorem. It also shows why the argument does not prove too much. The wide unit law c ▷ 1 = c would add a unit for F_j. The free algebra is then no longer such a coproduct, which matches the known failure of wide {U, I}.

**Steps followed.**
- *R3.2.* Factorizations of an arrow correspond to flags of order ideals, since only the two touching boxes can merge, and only when both component seams match. For an order that is not an antichain, the proper-ideal nerve collapses to a minimal event with a strict successor. Reversing the collapse gives inner horns.
- *R3.3.* Only the proper-face gadgets A_z → B_z are needed by R3.5. They are pushouts of trivial cofibrations, because H_S, A_z and the word model all map to the strict tree by weak equivalences. The oriental realizations are not used in the conservativity proof. Their strict maps (sums of clamps minus constants) were checked too.
- *R3.4.* A simplex whose total is one box determines its pair of component flags, so the prescriptions agree. Every other missing simplex is serial and is attached by R3.2. The realization uses three Reedy lifts: the row, the product template, and the head template with one word gadget per parameter vertex.
- *R3.5, first half.* The templates are indexed by actual arrows and head instances, so the construction is functorial for all substitutions without preserving depth. The relative latching test was followed case by case: object pairs, product flags, opaque instances, serial rows. The comparison from evaluations to labellings is natural because the sections are chosen once in the target.
- *R3.5, second half.* Changing base to the strict tuple presheaf makes low restrictions strict evaluations. This is what lets the enhanced paths of low terms end at the right place. The cylinder lift needs only the Segal equivalence. The separate matching fibrations give both prescribed-boundary lifts.
- *R2.227.* The mixed cylinder has the free word model at one end. Its strict target is a tree, so weak equivalences to it are trivial fibrations.
- *R2.230.* Two raw-parallel words with the same strict value have the same literal source word. At each leaf they have the same path of steps, because a position occurs once in a strict cell of a tree.

**Inputs not re-checked:** the raw model structure and frames (R1.3, R1.50; checked in `r222-inputs-2026-12-16.md`), left properness (unit-condition r6), and R2.261's first lemma (word models of globular sets lift strict cells at prescribed faces). The last was read. It holds because each defining equation has the same labelled positions on both sides.

## 3. Response 11, extended to every suspension

**Theorem.** Let Λ be a finite computad and S ⊆ {A, U, I}. Every raw type over ΣΛ inhabited in CaTT_G + ≈ʳ_S is inhabited in CaTT_G. This holds for the variable form and for the full-support form.

R1.11 proves this when Λ is an iterated suspension of a 2-computad, by an induction with a semantic comparison of the forward hom. Neither restriction is needed. Let 0, 1 be the poles and R the ordinary surface with the {A, U, I} clauses and disc removal.

**Step 1: restriction.** In a head coh_{P,A}[σ] from 0 to 1 the objects of P are coloured in order, so exactly one column ΣΘ_j crosses. Its restriction is the ordinary head over Θ_j on the restricted generic faces and the crossing arguments.
- *Operation case.* The Gray total projects to the total of Θ_j. If another column has positive dimension the projection is padded, and the two faces are the same full cell. Either way the ordinary side condition holds.
- *Coherence case.* Equal images project to equal images. In the full-support form, full Gray support projects to full support. In the variable form, let y be a variable of column j other than its two end objects. Any subterm using y crosses, so restriction keeps it. Hence every variable of Θ_j is still used.

Restriction commutes with substitution, and it is the identity on suspended heads.

**Step 2: equations.** This is R1.11's calculation, which was followed in full. The restriction of a crossing word w is R-equal to a word wᶜ over Θ_j:
- a cut k > 0 becomes the cut k − 1;
- a cut 0 selects the crossing operand and pads it by identities. Selecting uses disc removal, padding uses clause (ii) on identical words.

If w, w′ are raw-parallel then so are wᶜ, w′ᶜ, and they have the same strict value, so clause (i) of R identifies them. Clause (ii) heads restrict to heads between two such words. They have full support, because an unpadded total is never an endomorphism. So an inhabitant of A in CaTT_G + ≈ʳ_S restricts to an R-inhabitant of A|. This includes I₀, whose two sides project to equal words. When I₀ ∈ S, the image of a term typed only by conversion need not be defined in 𝔉. The step needs only that an accepted head has projected values that are a total or a full identity, as R1.11 says.

**Step 3: R is conservative over CaTT in every context.** R lies between the word theory and R2.227's theory (word equations, disc and endo-coherence removal). R2.227 returns inhabitants to the word equations and R3.5 returns them to CaTT. This replaces the 2-computad base case and the induction on suspensions.

**Step 4: return to the written type.** Let 𝒢 be the free CaTT_G-algebra on ΣΛ and Y its hom from 0 to 1, a CaTT-algebra through suspended heads. Let Σ′Y have forward hom Y, terminal stationary homs and empty reverse hom, with a crossing head acting by its restriction. We need raw globular trivial fibrations 𝒢 ← M → Σ′Y.
- *Stationary cells.* A term from 0 to 0 uses only the object 0. So 𝒢(0,0) is the hom of the free algebra on a point, and every parallel pair in it is filled. The same holds at 1. Let M have the stationary cells of 𝒢.
- *Crossing cells.* Let M have the raw cylinders J_n → Y.
- *Generic target.* For a tree Θ let HG_Θ be the forward hom of the free CaTT_G-algebra on ΣΘ, and H_Θ the free CaTT-algebra. Put K_Θ = HG_Θ ⊔_{H_Θ} J_Θ, glued at the left end. The map HG_Θ → F(Θ) lifts strict cells at prescribed faces: clamp to the supporting subtree and use one head over its suspension, where both side conditions are the ordinary ones. So K_Θ → F(Θ) is a weak equivalence to the strict category of a tree, hence a trivial fibration.
- *Operations.* For a head h with crossing column Θ and a fixed tuple of stationary arguments, prescribe h at the left end and its restriction h| at the right end. Both have the same strict value in F(Θ). Lift the cylinder against K_Θ → F(Θ), in formation order. A cylinder tuple J_Θ → Y extends uniquely to K_Θ by freeness at the left end. Substitution is checked on the cylinders and on the left end, as in R2.227.
- *Lifts.* The two end projections are raw morphisms. They lift crossing cells at prescribed boundaries, because one end of a globe cylinder is a trivial cofibration and Y is fibrant.

Now lift the tautological assignment of ΣΛ from 𝒢 to M and project it to Σ′Y. There a type A from 0 to 1 is evaluated as A|, which is inhabited by step 3. Lift the inhabitant to M at its boundary and project to 𝒢. This gives a CaTT_G-term of type A. Types between equal poles are always inhabited, by the point computation. Types from 1 to 0 are empty in the surface too, by strict projection. ∎

**Consequences.**
- A raw-parallel counterexample over CaTT_G cannot live in a suspension. This rules out the suspended scalar and all suspensions of the contexts where the wide relation fails.
- The argument uses only the *ordinary* raw model structure, so it does not depend on the variable-form homotopy theory.
- There is no conflict with the known failures. I₀ fails at ΣD¹ ∨ ΣD¹, which is not a suspension. The wide {U, I_j} failure uses pairs whose restrictions are not raw-parallel, so step 2 does not apply.

## 4. The raw-parallel question over CaTT_G in general

The method of R3.5 looks adaptable to ≈ʳ_{A,U,I⁺} over CaTT_G in every context. Below the temporal cut, the products F_j with 1 ≤ j < r − 1 stay functors. Distribution of a cut-0 whisker over a composite is not among the laws (it is a unit instance of I₀), so whiskering by a 1-cell is an opaque operation, which R3.4 already allows. This is a **sketch**. R2.230's padding has to be redone with whiskering nodes. Lifting on Gray trees at converted faces has to be taken from the 2026-12-22 A,U answer (§2 there). The thread "Settle what the surface may identify" owns this (S65).

## 5. R3.6–R3.11 (Catt_sua)

- *R3.6.* The planar presentation is right: after normalizing each corolla on fresh inputs, a remaining redex is an edge, and the test at an edge does not look below the child. For positive insertions every surviving leaf keeps its least branch height and the outer trunk is unchanged, so eligibility persists and each component of the contraction category has a terminal object. The action uses the last joined tree as its chart, and its boundary prescriptions agree there.
- *R3.7.* Terminality is proved for the chart *together with its exterior map*, which is what the resolution needs. The free-grafting filtration handles components that contain a disc or an identity.
- *R3.8.* The one-edge assertion follows from published confluence: if both vertices survive a specialization and their edge were irreducible, there would be two normal forms. The restricted-partition description then gives associativity.
- *R3.9.* The first lower cut of a word is canonical, because any structural map through a lower object factors uniquely through the total identity quotient. This gives both facts about i_!, and so the strict point values on lower arities.
- *R3.10.* Uniqueness of intermediate lower labels holds: two candidate labellings of a chart have the same map to the terminal chart after relabelling, so both are the pullback of one labelling. Its hypothesis holds at each use. Every lower maximal slot of a vertex in a positive flag survives as a lower maximal slot of the last chart, with the same label and the same branch test. So a terminal last chart leaves no insertion at the vertex. The two routes of a composite transition then agree on the normalized source. For an erased root, removing the top slots of a tree gives its boundary, and the exterior becomes the identity or a lower insertion.
- *R3.11.* The charts, readouts and classifying tuples are substitutions, that is, arrows of an ordinary category. The derived diagram is a functor on it that is strict on structural maps and a point on lower arities. So higher coherence follows once the assignment of incidence diagrams to presentations is functorial. The case to check is permanent composition, where vertices disappear. A disc vertex contributes a sort space with two identity legs, so it can be dropped from the limit. A wholly erased vertex contributes a point, and its receiving slot is marked, so that wire is a point too. The surviving vertices keep their normalized charts, and a persistent seam never joins two blocks. The comparison with the presheaf uses charts normalized over the formal coefficients first, then specialized. This is needed, because a factorization in the actual lower data need not lift. It is covered by R3.10's change of coefficients.

No kernel rule or surface decision depends on Catt_sua. The project adopted no definitional strictness.

## 6. Open items

| Item | Owner |
|---|---|
| ≈ʳ_{A,U,I⁺} over CaTT_G in contexts that are not suspensions (§4) | "Settle what the surface may identify" (S65) |
| Independent check of the theorem in §3 | **done**: holds, and extends to contexts with no composable generators (`semistrict-conservativity-second-reading-2026-12-22.md`) |
| Second reader for R3.7–R3.11, including the cited lemmas of Finster–Rice–Vicary | **done**, no gap found (same file) |
