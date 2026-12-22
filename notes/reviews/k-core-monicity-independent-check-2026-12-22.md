# Independent check: the k-core term built from homs is monic

*2026-12-22, ledger S64(c⁗)(ix). By "Check kernel derivations and research answers". Subject: `k-core-monicity-2026-12-22.md` §§3–4 (PR 2165). By hand, argument level. Notation as there.*

## Verdict

1. **§3, t is monic: correct at sketch level**, given ABS(k − 1), closure at k, DESC, (Det), (Det°), and Theorem B of `low-cores-higher-cuts.md` (for Step 3). Three precisions are listed below (P1–P3). None changes the statement.
2. **Step 4, the map into the arrow object, is right.** The fibration structures, the two free fibrations and the reduction to groupoid points all work. I checked the passing computation cell by cell (§2 below).
3. **The induction is not circular** (§3 below). The monicity proof at k uses only results at k − 1 and closure at k. The collapse step, which uses monicity, is not used by it.
4. **§4, the equivalence, is correct**, with one precision (P4).

So the researcher request can state as known: *for every k ≥ 2, given ABS(k − 1), the term T_k built from homs is monic over Y, without density.* Density, (D)^k, remains the only open step.

## 1. Steps 1–3 and 5

- **Step 1.** Right.
  - The end correction works. Write c for the grade-0 point of C over t x. Then (x, i^{|x|} c) is a point of X ×_{N×Y} X, because i lies over the identity of Y. κ gives i x ≃ i^{|x|+1} c, which is the "one more shift".
  - (φ, φ̃) is an arrow of the pseudo pullback, because t φ and t φ̃ are joined by the cell that puts φ̃ over the image of φ in K. Naturality of κ applies for any parameter.
  - **P1.** "Q(H_n) ≃ K_{xy}" is the interleaving lemma of `low-cores-higher-cuts.md` §1, with the constant system at K and offsets that depend on the grades. Its hypothesis that "the composites agree over T" holds here, because K → Hom_Y is monic. So K → H → K is 1 as a map over Hom_Y, not only over N. It is worth citing the lemma instead of "the formula for the homs", since a stagewise retraction alone does not determine a sequential colimit.
- **Step 2.** Right, by the same pattern as R1 in `low-cores-higher-cuts.md` §5.2.
  - The test is quantified over groupoid points, so K_{z z′} is defined, by pullback of K along U → C × C.
  - It needs DESC, so that a full sub-object of Q(X × X) containing X × X is everything.
  - **P2.** Step 4 can avoid Step 2 entirely by applying R2 there: before (Det) and (Det°), pull back along q × q to X_s × X_t by DESC. Then reduce to groupoid points of X, which are stage points, where Step 1 already gives the hom. Either route is fine. R2 is the one the earlier second reading checked.
- **Step 3.** This is Theorem B and the relative mark of the low cores, applied to a graded sequence. Those are stated for every graded sequence. The parameter P is arbitrary, and nothing in the argument needs a groupoid parameter.
- **Step 5.** Right.
  - (1, u) is a cell of maps P → P, because its 2-dimensional part is t u ≃ γ. It is invertible because u is.
  - Δ π₁ ≃ 1 and π₁ Δ = 1, so Δ is an equivalence, which is monicity.

## 2. Step 4 in detail

- **Fibration structures.**
  - The target map of [I, Y] is cocartesian, by post-composition. Its cocartesian arrows are squares whose source side is an equivalence. So D = T ×_Y [I, Y] ×_Y T is cocartesian over the target copy of T, with the source factor carried along.
  - [I, T] is cocartesian over its target in the same way, and h sends cocartesian arrows to cocartesian arrows.
  - Over a fixed z′, both D_{z′} = T ×_Y Y/t z′ and [I, T]_{z′} = T/z′ are cartesian over the source, as right fibrations.
- **The free fibrations.**
  - F = P ×_T [I, T], via π₂, is the free cocartesian fibration on π₂. F′ = [I, T] ×_T F_{z′}, via π₁, is the free cartesian fibration on F_{z′} → T.
  - The extensions of g are preserving by construction. Pullbacks of preserving maps stay preserving.
  - Restricting along the units, a = 1 and b = 1, recovers g. So the equivalences proved for F′ and F give the factorisation of g itself.
- **The fibre map at groupoid points.** At (x, z′) the pullback of h is F′_x ×_{Hom_Y} Hom_T(x, z′) → F′_x. Hom_T(x, z′) → Hom_Y(t x, t z′) is monic and is the (k − 1)-core, by Step 2 or by P2. So the map is an equivalence as soon as F′_x → Hom_Y factors through that core. ABS(k − 1) gives the factorisation once the map passes H_{k−1}.
- **Passing H_{k−1}, cell by cell.** Take a j-cell (ρ, a-part, b-part) of F′_x from (a, p, b) to (a′, p′, b′), with j ≥ k − 1. Its image in Hom_Y(t x, t z′) is the composite

      a ; γ_p ; b  ⇒  a ; γ_p ; t π₂ρ ; b′  ≅  a ; t π₁ρ ; γ_{p′} ; b′  ⇒  a′ ; γ_{p′} ; b′.

  Here t is left implicit on a, a′, b, b′.
  - The first and last pieces are t of the mixed cells of the b-part and the a-part. These are cells of T at level j + 1 ≥ k, so t inverts them.
  - The middle piece is the naturality cell of γ at ρ.
  - ρ itself occurs only whiskered, so it may be any j-cell.

  **P3.** The middle piece is invertible because γ is invertible as a cell of [P, Y]. Even if [P, Y] is the lax hom, the naturality cells of an invertible cell are invertible: paste them with those of the inverse. The note says only "the naturality cell of γ is invertible". It should say why.
- **Why this is not density in disguise.** The factorisation is through a sub-object of a *known* hom, Hom_T(x, z′), at points where both ends are given. The lifting rule would need ends chosen for a W that has no map to T. The note's own remark is right.

## 3. Circularity

For a fixed external numeral k, the order of dependence is:

    ABS(k − 1)  →  closure at k          (rel-reduction §§3–4; tuple-quotient check)
                →  T_k passes H_k
                →  Steps 1–5             (ABS(k − 1), closure at k, DESC, (Det), (Det°), Theorem B)
                →  t_k monic
    (D)^k + t_k monic + globes lift  →  Prop. 2  →  ABS(k)

- Step 4 uses ABS(k − 1), at the hom, not ABS(k).
- The collapse step (§1 of the note) uses monicity at k. Monicity does not use the collapse step.
- Closure at k uses only core_{k−1}.
- No induction on k happens inside the kernel.

So the induction is well-founded. In the direction ⟸ of §4, (D)^{k−1} comes from the inductive hypothesis, not from (D)^k.

## 4. §4

- **⟹** Right. Passing globes of dimension d ≥ 1 lift, because their ends lie in C, which lifts to grade-0 stage points, and their hom part factors through K = Hom_T. Step 1 suffices here, so Step 2 is not needed.
- **⟸** Right.
  - κ is inherited because v is monic.
  - The rule at 1_W applies because the cells of W at levels ≥ k are invertible.
  - **P4.** "By (D)^{k−1}" is applied to the *total* object of the hom family over Core(W)², not to a single hom. Its cells at levels ≥ k − 1 are invertible, because the base is a groupoid (`rel-reduction-check-2026-12-22.md` §1, Step 1). Every globe of it lifts to Hom_J with its ends fixed, because v is monic, so the lift of the boundary is unique. The note should say this.

## 5. Open items

- Density, (D)^k: owners as in the note's §5.1.
- P1–P4: wording for `k-core-by-homs.md` §5 when it is updated. The owner is "Get the groupoid core by comprehension", which also owns the note's §5.4.
