# Independent check of T23 over single-suspension bases

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams". The reviewer wrote neither the reduction nor the computation. Object: `unified-engine.md` §5.3, "B23 in two-tier L: reduction", "T23 for n = 1", "T23 for every n" (PRs 1243, 1263, 1269), and `tools/t23_hom_identity.py`.*

**Verdict: pass for Q = ΣT, for every T and every n, argument level.** The Gray hom differential is right, signs included, and it is the only one. The boundary terms have these tables because the presentations are defined that way (§2; an earlier claim that any templates with the right strict images do is withdrawn). One side remark (parameter on the left) is wrong as argued and is corrected in place. Two or more suspensions and the duals were open when this was written; §7 closes them.

## 1. The differential, derived

Take t in T of hom degree |t| and y in D of dimension |y| ≥ 1. The generator t ⊗ y has hom degree |t| + |y|, and x ⊗ y has |y| − 1. Words are tensors in path order, hom(a, b) ⊗ hom(b, c), so d(u·w) = du·w + (−1)^{|u|} u·dw. This order gives the source (f ◁ β);(α ▷ g′) and target (α ▷ g);(f′ ◁ β) for a mixed 2-word, which is the interchanger of spec §2.

1. **Which words can occur.** The template of t ⊗ y uses only faces of t ⊗ y. In degree |t| + |y| − 1 the only words with two positive factors are then L = (x ⊗ y)·t and R = t·(y ⊗ y).
2. **What the strict quotient fixes.** It sends words with two positive factors to 0 and is faithful on the coefficients of the other faces. So the global tensor formula gives dt ⊗ y with sign +, t ⊗ dy with sign (−1)^{|t|+1}, and also L and R when |t| = 0 or |y| = 1. For |t| = 0 they come from dt = y − x, and for |y| = 1 from dy = t₀ − s₀.
3. **What d² = 0 fixes.** Write b, c for the coefficients of L, R. Comparing words in d²(t ⊗ y):
   - L(y, dt) gives b(t′, y) = (−1)^{|y|} b(t, y) for faces t′ of t;
   - L(dy, t) gives b(t, y′) = (−1)^{|t|} b(t, y) for faces y′ of y;
   - R(dt, y) gives c(t′, y) = −c(t, y);
   - R(t, dy) gives c(t, y′) = c(t, y).

   Descending in y to |y| = 1, where step 2 applies, gives b = −(−1)^{|t||y|} and c = (−1)^{|t|}. These satisfy all four conditions. A globe has dy ≠ 0 in every positive dimension above 1, so the descent always reaches the base.

So the stated formula is forced. No normalisation is chosen: "up to the normalisation fixed by the n = 1 orientation" in the text is the strict tensor formula itself.

`tools/t23_gray_differential.py` solves the linear system without assuming the answer. All 1,088 mixed coefficients are determined, over the nine shapes T of the original script and n ≤ 5, and they equal the stated signs.

## 2. The declared boundaries have these tables, by definition

*[Rewritten 2026-12-22. The first version claimed more, see the end of this section.]*

The differential fixes only target minus source. So a declared boundary has the canonical tables only if it is chosen to have them. In two-tier L it is:
- 𝒞_III is defined by generic heads with prescribed 𝔉-images, and Tr_n is *chosen* with the canonical ones (`unified-engine.md` §5.3). The variables before a given one form a smaller complex of the same kind, so FULL supplies the boundary terms, and the choice is not circular.
- For n = 1 there are no words with two positive factors. The printed templates of spec §5.3.1 then have the canonical tables, by a direct proof for every pasting Q (`hss-pasting-inputs-check-2026-12-22.md` §3).

Nothing else in this check, and nothing in B23, needs more than this.

**Withdrawn claim.** The first version said that *every* L-presentation of Q ⊗ D over a single suspension with the strict images of spec §5.3.2 has the canonical tables. Its argument wrote x_j^± = m_j^± + z_j^± for the rows of a declared boundary x and the canonical one m, and took d z_j = 0. That does not follow. In the top row the differential gives z⁺ = z⁻ = z. One row down it gives z_{j−1}⁺ − z_{j−1}⁻ = d z, and this is only known to have strict image 0. If d z ≠ 0, words with two positive factors can remain in the lower rows. The gap was found in `hss-pasting-inputs-check-2026-12-22.md` §4. No counterexample is known, and the claim is not used. For n ≥ 2 the literal templates of spec §5.3.2 would need their own check.

## 3. The comparison for every T and every n

The script covers 45 cases. The general case is a short computation. After π, x ⊗ y and y ⊗ y are units, and a unit of positive degree is 0. By formula (1):

- L goes to ε(t) p_{x⊗y}, plus p_{t⊗t₀} if |y| = 1;
- R goes to t·p_{y⊗y}, plus p_{t⊗s₀} if |y| = 1.

For |y| ≥ 2 this gives

  d p_{t⊗y} = p_{dt⊗y} + (−1)^{|t|+1} p_{t⊗dy} − ε(t) p_{x⊗y} + (−1)^{|t|} t·p_{y⊗y},

which is d(q_t ⊗ y) in H_x ⊗ D term by term. The case |y| = 1 is the text's n = 1 computation, which passes. The words t·p_{y⊗y} and the legs match in the same way. So the based isomorphism holds for every T and n, not only the 45 cases. It sends basis elements to basis elements with sign +1, hence atoms to atoms.

The sign of L with |t| ≥ 1 and |y| ≥ 2 plays no part, because π kills that term. The sign of R does.

The argument uses only an augmented D with one edge direction, so it covers the parameter (λDⁿ)° as well as Dⁿ, as long as the same D is used on both sides.

## 4. The remark on the parameter's side

The text says that with D on the left no signs λ_t make the complexes match. They do: p_{e⊗t} ↦ λ_t q_t ⊗ e with λ_t = (−1)^{|t|+1} is a chain isomorphism (checked by hand and in the new script). It is not positive, so it does not send atoms to atoms. Reversing the edge of D changes λ_t to (−1)^{|t|}, which is +1 throughout only if T has dimension 0. So the conclusion stands for a T with cells of positive dimension: the parameter must be on the same side as in the Tr presentation. For Q an arrow, the left-hand version with D reversed does match. That is the worked example of spec §5.4.3.

## 5. The reduction

Passes as a reduction. 𝒞_III is defined by generic heads with prescribed 𝔉-images. The base-fixing theorem needs only that both presentations have the same atomic tables over pasting Q. The step "its generic context is homwise strong Steiner" uses T23 and R1 Part III, for the shape in question.

## 6. Open when first written

All three are answered in §7.

Owner: thread "Take over orphaned invertibility and colimit items".

1. Bases with two or more suspensions. §1's argument does not cover the crossing homs, where words can have more than two positive factors.
2. The odd dual of Cocone(Q ⊗ (λDⁿ)°)[π] against spec's Cone((Dⁿ)° ⊗ Γ; c)[π].
3. The literal composite of spec §5.3.2 and §5.4.2 against 𝒞_III. §7 (c) answers it: in L the cone side is 𝒞_III by definition.

Not formalized. The original script was re-run: 45 cases, 0 failing.

## 7. Addendum: several suspensions and the duals (2026-12-22)

Object: `unified-engine.md` §5.3, "T23 over bases with several suspensions", items (a)–(c). **Verdict: pass, argument level.** No script was run for this part. The argument reduces to §§1–3 above.

**(a) Several suspensions.** Let Q = ΣT₁ ∨ … ∨ ΣT_m, K = Q ⊗ D. Write A_i for the hom complex (x_i, X) on the cone side and B_i for the one on the Tr side.
- *Boundaries of generators.* D is a globe, so its atoms of positive dimension all lie in the one hom from s₀ to t₀. The faces of t ⊗ v with t in T_{i+1} are single generators, or words with one factor in the T-direction and one in the D-direction. The latter are (x_i ⊗ v)·t and t·(x_{i+1} ⊗ v). The faces of x_i ⊗ v stay in the column of x_i. So no word through a third vertex x_{i+2} occurs, as claimed.
- *Both sides are the same pushout.* Let P_i be the hom complex (x, X) of the single-suspension case Q = ΣT_{i+1}. Its words t·p_{y⊗v} span a subcomplex T_{i+1} ⊗ D.
  - Cone side: every path from x_i to X is a generator p at x_i, or some t in T_{i+1} followed by a word of A_{i+1}. The generators p_{x_{i+1}⊗v} span a subcomplex D ⊂ A_{i+1}, by the previous point. So A_i = P_i ⊔_{T_{i+1} ⊗ D} (T_{i+1} ⊗ A_{i+1}), with the Leibniz differential on the second part.
  - Tr side: H_i = C(T_{i+1}) ⊔_{T_{i+1}} (T_{i+1} ⊗ H_{i+1}). Tensoring with D on the right preserves the pushout and gives the same formula for B_i = H_i ⊗ D.
- *Induction.* Φ_{i+1} is the identity on the subcomplexes D, where it sends p_{x_{i+1}⊗v} to q_{x_{i+1}} ⊗ v. So the single-suspension isomorphism on P_i and T_{i+1} ⊗ Φ_{i+1} agree on T_{i+1} ⊗ D and glue. All signs are +1, so the result is a based isomorphism, and it sends atoms to atoms.
- *Composition.* The homs (x_i, x_j) are those of Q on both sides, and Φ_i(t·w) = t·Φ_{i+1}(w) by construction. So the maps form an isomorphism of the Gray-enriched presentations, not only of each hom. The text did not state this.

**(b) Duals.** Pass. The odd dual reverses the tensor order, which puts the parameter on the left. All duals of Dⁿ are isomorphic to Dⁿ by the unique relabelling of poles, and this fixes Γ and c. The ends of the transfor are exchanged or not according to that relabelling, which `specified-cones.md` §4.4 fixes.

**(c) The literal composite.** Agreed that this is a definition: in L the cone side is 𝒞_III.

**B23 in L** therefore holds at argument level for every finite Γ and every n. It rests on the base-fixing answer, checked in `archive/reviews/base-fixing-response-2026-12-22.md`. It is not formalized beyond the smallest instance.
