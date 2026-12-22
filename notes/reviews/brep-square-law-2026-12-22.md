# Independent check: does transport of cones close BREP's square law?

*Thread "Check the strict inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbMFuk4urVUc8BpvVVM7aRoV`), 2026-12-22, ledger S66(c). Subject: `r222-full-kernel.md` §3.5 and Proposition 4.3 as of dd0b765a, and `archive/reviews/brep-transport-2026-12-22.md` (cited BT). The conditions tested are those of `r222-square-law-2026-12-22.md` §4. x ~ y means "joined by an `inv` term". "Sketch" means the steps are named and checked for consistency, not written out. Nothing here is formalized.*

## 1. Verdict

| Condition on transport T | As argued in the notes | After this check |
|---|---|---|
| Composition, T_D T_C ~ T_{C·D} (F1) | sketch, every dimension | **holds** at sketch level, every dimension (§2) |
| Apex naturality, x ; T(q) ~ T(x ; q) | sketch; coherence with an apex cell not checked | **holds** at sketch level, every dimension, for cells x too (§3) |
| Cells between cylinders, T_C ~ T_{C′} for an `inv` modification M : C ⇒ C′ (F2) | only diagrams of dimension ≤ 1; open from 2 | **a new argument covers every dimension** at sketch level (§4). It is this reviewer's own, so **it needs a check by someone else** |

- **The J_n(k) argument alone does not close the square law.** It closes the dimension-3 gap in the definition of T and in F1. The square law also needs F2, which the notes correctly list as open from dimension 2. With §4 below, the square law holds for BREP at sketch level.
- **Which diagrams.** Every finite **globular** diagram, that is, one whose generators have variables as faces. This contains all pasting diagrams, and also diagrams with loops. **General diagrams are not covered**: a generator with a compound face needs T on composite cones (S52(b2′)).
- Changes of the bound context Δ are not covered either.

## 2. The context J_n(k), and composition

The new hom of J_n(k) was recomputed from BT's words. The words p_e ỹ and p_x ẽ are the two edges of [0,2] tensored with the cells of D^k, and the points over 0 become the single word p_y ỹ. That point is only ever a source, so the collapse creates no loop. The other homs are those of the cone, of the cylinder, and Dⁿ. So J_n(k) is homwise strong Steiner for all n and k, and T exists and is unique up to `inv` with prescribed faces, by Theorem HSS. This answers the gap of `r222-square-law-2026-12-22.md` §5.

For F1, T_D T_C and T_{C·D} are both terms over the cone glued to two stacked cylinders. Their faces need not agree literally. The comparison is built one disk at a time: at each cell, both sides, pasted with the comparisons already chosen on the faces, have equal images, and ELid gives the next one. The same proof covers any number r of stacked cylinders, with [0, r+1] in place of [0,2]. The choices are made once per disk, so they agree on shared faces when Θ is globular.

## 3. Apex naturality

Attach an m-cell a : c′ ⇒ c at the apex, m ≥ 1. The homs out of c′ are D^{m−1} ⊗ (the homs out of c). The tensor of strong Steiner complexes is strong Steiner, so the context is homwise strong Steiner. The two sides, a applied to T(q) and T applied to a(q), have the same image, because T is linear on cone cells and acts in the other tensor factor. ELid then gives the comparison, one disk at a time, as in §2.

## 4. Cells between cylinders, in every dimension

BT's test shows that the context with C, C′ and M is not homwise strong Steiner from dimension 2, when M is read as a plain cell. The argument below uses that M is `inv`. It contracts C′ and M away, and applies ELid only on J_n(k).

Let J = J_n(k), with cylinder C. Let J^M be J with C′ and M : C ⇒ C′ added, the cells of M marked `inv`. Let A(−) be the free raw algebra.

1. *One pair at a time.* Add the pairs (C′_h, M_h) in order of the dimension of h. For an object v, C′_v is a new cell parallel to C_v, and M_v joins them. For a cell h of positive dimension, one face of M_h is W[C′_h], where W is a nest of whiskerings around C′_h, and the other face s does not contain C′_h. **Every whisker in W is by a cell of M on a face of h**, so it is `inv`, and W is essentially bijective on the hom of possible C′_h (FHM 3.2.7, 3.2.14).
2. *Each step is a weak equivalence.* Choose s′ with W[s′] ~ s. Adding a cell y′ with an `inv` cell μ : s′ ⇒ y′ is a pushout of the inclusion of a globe into the walking `inv` cell on it, so it is a weak equivalence. Adding (C′_h, M_h) instead gives an equivalent algebra: send C′_h to y′ and M_h to W[μ⁻¹] pasted with W[s′] ~ s, and go back by injectivity of W. So ι : A(J) → A(J^M) is a weak equivalence.
3. *Retraction.* Let r : A(J^M) → A(J) be the identity on J, send C′ to C, and send M to the reflexivity modification, which consists of coherences. Then r ∘ ι is the identity, so r is a weak equivalence. In particular, two parallel cells u, v of A(J^M) are joined by a cell if r(u), r(v) are, and that cell can be chosen over the given one up to ~.
4. *The comparison.* Build E : T_C(p) ⇒ T_{C′}(p) one cell at a time, so that r(E_h) has identity image in 𝔉(J). At h, the two sides pasted with the E already chosen on the faces are parallel cells of A(J^M). Under r, both become terms over J with the same image. ELid on J joins them by an `inv` cell, and step 3 lifts it to E_h. The lift is `inv` because r reflects invertible cells.

J itself needs no marks here: T uses C forward only, and only cells of M are used as whiskers. Destructor terms of M go to destructors of coherences with identity image, which are joined to the inverse coherences.

**What this says about BT §5.** The loop found there is real, but it only blocks applying Theorem HSS to J^M. There is no contradiction.

**Higher forms.** The coherences between F1, F2 and (C2′) live over contexts made from J_n(k) with stacked cylinders, by adding parallel cylinders, modifications and higher `inv` cells between them. The same contraction ends at a stack, which is homwise strong Steiner by §2. This needs the statement of step 1 for higher modifications, which was **not** checked. So the higher forms are plausible by the same method, and not established.

## 5. Finite test

`tools/researcher-checks/brep-square-law-2026-12-22/contexts.py` (a second or two), using BT's chain model:
- apex: for k ≤ 4, n ≤ 2 and apex cells of dimension ≤ 4, the new hom is strong Steiner and T commutes with the apex cell;
- stacks of up to 5 cylinders, k ≤ 4, n ≤ 2: strong Steiner;
- step 1 of §4: for k ≤ 4 and both lax directions, the two sign choices for which M_h has a single source and target object at each level are found, and for both the whiskers around C_h and C′_h can all be taken from M.

For general k, the whisker statement of step 1 is not proved here. It is the same pattern as step 3 of BT §2.

## 6. Open items

| Item | Owner |
|---|---|
| Independent check of §4, and a proof of its whisker statement for all k | requested from the coordinator |
| Carry §§3–4 into `r222-full-kernel.md` §3.5 and Proposition 4.3 once checked | "Settle what the surface may identify" (S66(c)) |
| Higher forms of F1 and F2; changes of Δ | same thread, as now |
| Diagrams with compound faces | S52(b2′), as now |
