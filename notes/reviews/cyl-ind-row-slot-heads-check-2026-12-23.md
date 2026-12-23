# Check of `cyl-ind-row-slot-heads.md` (S102)

*2026-12-23, by "Find unbiased rules for the kernel", at the coordinator's request. By hand, argument level. Read against `kernel-soundness.md` (KS) §§46.3, 47.1, 57.1, `theorem-r-proof.md` §§3, 4.10, 4.11, 7, and `hr-without-a-rule.md` (HR) §§2.2–2.6.*

**Verdict. The row holds, with four repairs that change no conclusion.** None of them needs a new rule. Q4 closes a dependency that the note does not mention. The row carries over to (ind) in the kernel without marks, where two of the repairs fall away (§3).

## 1. The parts

| Part | Verdict |
|---|---|
| (R-syn), telescope | right. Vertex cells are `inv`, squares are `inv`, directed legs are unmarked entries. If a moved entry is an object, its legs are entries of Π^J and move with it, through a square that is `inv` |
| (R-syn), motive | right about marks. A^J is a **telescope**, not one cell type: Q1 |
| (R-syn), base | not strict as stated: Q2 |
| (R-syn), comp | missing: Q3 |
| (R-syn), well-foundedness | right. HR_h is a fixed finite term, and translating it consumes subterms |
| (R-fam), displayed side | right. Lifts along E_A → R_A against π_• have contractible solution spaces, over the shapes with 𝔼 factors. So this is Theorem 7.1's argument at one package |
| (R-fam), syntactic side | right, and not circular (§2). It uses clause 2 of (Syn-Pair) at J, which is not among the hypotheses listed: Q4 |
| (R-val) | right, given the above. Step 5 of KS §46.3 asks for sections over a contractible base with prescribed end faces, and nothing in it depends on which heads A contains |

## 2. Repairs

**Q1. The translated motive is a telescope.** For a cell type A = (t → u), a J-point of A is a cell at each vertex of J and a square at each leg, each over the earlier ones. So "ind(A^J; d^J; δ′^J, c^J)" is not one instance of the rule. It is the derived form for a telescope as motive (`cylinder-induction.md`; for ≡, `ind-without-marks.md` §1.2 and `ind_snd` in Rocq): the vertices first, then each square over the ind terms of its two ends, with its base moved along their comp cells.
*Why it matters.* (E) is strict only if the component at an end vertex e is literally ind(A_e; d_e; δ′_e, c_e). In the derived form it is, because components are taken in order, and a vertex component does not see the squares. The same order is needed at the apex r.

**Q2. The base point.** The rule wants d̃ : A^J[δ^J, 1_{δ^J}], with 1_{δ^J} the identity cylinder of Π^J. The translation of d has type A^J[δ^J, (1_δ)^J], by strict substitution. The two agree at vertices. At a leg, (1_δ)^J has the (HR) cell of the coherence 1_a, and 1_{δ^J} has the identity square. The note says they agree "up to the unit coherence heads", but a base has to have the right type exactly.
*Repair.* (δ^J, (1_δ)^J) and (δ^J, 1_{δ^J}) are two points of E_{δ^J}, joined by the coherence cells of HR §2.2. Move d^J along this join, and take the result as d̃. The choice does not matter, since E is contractible.

**Q3. comp.** The translation also needs comp(A; d)^J, whose type mentions ind(A; d; δ, 1)^J. At vertices it is comp. At a leg it is the second component of comp for the telescope form (`ind_snd_kappa` in the ≡ version), composed with the move of Q2.

**Q4. Clause 2 of (Syn-Pair) at J ≠ pt.** The package lifts R_A → M^{Gl}_J over the syntactic value. For that, k[τ]^J = HR_k[τ^J] must be joined to the image of p_A in E_D^J, relative to its boundary. KS §57.1 states clause 2 for planar Π at closed points, that is at J = pt. At a leg, both the image of p_A and HR_k are squares with the same boundary, and two such squares may differ by a loop. So (R-fam) needs:

> **Lemma [argued].** Assume clause 1, and clause 2 for planar contexts. Then for J ∈ □_Λ, HR_k[τ^J] is joined to the image of p_A in E_D^J, relative to its faces.

*Argument.* A J-diagram of values of Π with invertible squares is a map of pairs P_{Π⊗J} → E_D. Here P_{Π⊗J} ≃ P_Π × |J| (KS §41.3), and |J| is a poset. So the cells of P_{Π⊗J} with a given boundary form a set. The square at p_A is the one cell of P_{Π⊗J} with its boundary. It is enough that HR_k[τ^J] is the image of *some* cell of P_{Π⊗J} with that boundary. HR §2.6 builds it as a paste of three kinds of parts:
- the heads R_i, B₁, B₂ over the planar contexts Π_i⁺. By clause 2 there, each is joined to the image of a cell of P_{Π_i⁺}. The substitution Π_i⁺ → Π ⊗ J carries that cell into P_{Π⊗J};
- the cells N_i, which are ind terms. The section c ↦ N_i(c) and the image of the canonical naturality cell along a path are two sections over the contractible E_δ. At the base both are joined, by clause 2 for the head h itself and comp. So they are joined everywhere;
- `coh` cells, images of cells of the free shape.

A paste of images is the image of the paste, up to the coherence of the map of pairs. ∎

At cubes [1]ⁿ and at Λ the same argument applies with the pastes of HR §§2.5–2.6. So the row adds no hypothesis beyond clause 1, as the note says, but the reason has to be written. On the route of `syn-pair-algebraic-gluing.md` the value at a head is assigned and the lemma is not needed. There the comparison is part of Lemma L, input (L2).

**The circle that is not there.** (R-fam) uses "(E-act) for HR_k", which is an ind term whose motive contains HR_k. The row being proved is about such terms. There is no circle: the *syntactic* side of (R-fam) needs only that this term exists. Its glued value is never used. The displayed side gets its action from the package at J × 𝔼.

## 3. Does it carry over to (ind) without marks?

**Yes**, as the case A with (SLOT-coh) heads of `canonicity-without-marks.md` §4.3.
- *(R-syn).* The telescope (b^J, c^J) consists of ≡-cells and squares that are ≡-cells between ≡-cells. Labelled cells of a planar context come with elements of Inv, which move as ordinary entries. No condition on gap marks is left.
- *Q1 and Q3* stay, and are the machine-checked `ind_snd` and `ind_snd_kappa` over the interface.
- *Q2 falls away.* The base of (ind) is refl and not a coherence. refl is a new head, so its translation is ours to choose. Take (refl_a)^J := the family of refl at the vertices, with the square at a leg the one that the rule's own refl on Π^J has. Then the base has the right type exactly.
- *(R-fam), syntactic side.* The action of every term along ≡ is Proposition 3 of `canonicity-without-marks.md`, with no recursion over heads.
- *E_δ(J) is contractible* by the reading of ≡, without H6b.
- *Q4 stays,* since it is about (SLOT-coh) and not about marks.

## 4. Failure cases looked for

- *A directed entry β over a moved node.* β′ has to be `inv`-related to β by Σ_β only. β itself is not marked and need not be invertible, and A may contain it at directed spine positions. Moving it is transport of a directed cell along a path of its boundary, which exists. No break.
- *A motive in which the head's side condition depends on c.* SC_mm is about the head's own context and type, and σ ranges freely. No break.
- *A labelled cell whose evidence depends on c.* It is `inv` evidence, a property. No break.
- *J with 𝔼 factors.* The translation in an 𝔼 direction is the action along `inv` cylinders. (R-syn) at J × 𝔼 is then (C1) of `cylinder-induction.md`. No break.

## 5. For the note's author

Write Q1–Q3 into (R-syn), and Q4 as a hypothesis of (R-fam) with the lemma or with the pointer to (L2). The lemma is new here and should be read by "Prove the whole kernel sound", who owns clause 2.
