# Independent check of T23 over single-suspension bases

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams". The reviewer wrote neither the reduction nor the computation. Object: `unified-engine.md` §5.3, "B23 in two-tier L: reduction", "T23 for n = 1", "T23 for every n" (PRs 1243, 1263, 1269), and `tools/t23_hom_identity.py`.*

**Verdict: pass for Q = ΣT, for every T and every n, argument level.** The Gray hom differential is right, signs included, and it is the only one. The check against spec §5.3.2 that the text left open is supplied in §2. One side remark (parameter on the left) is wrong as argued and is corrected in place. T23 for two or more suspensions, and the duals bookkeeping, stay open, so B23 in L is still not closed.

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

## 2. The declared boundaries have these tables

The differential fixes only target minus source. A declared boundary could in principle carry an extra common term z on both sides, which d does not see. It cannot:

- Let m be the canonical atom table and x the table of the declared generator. The strict images agree, since spec §5.3.2 gives F(T_nM) ≅ F(M) ⊗ Dⁿ. Working down from the top degree, x_j^± = m_j^± + z_j with d z_j = 0. As m_j⁺ and m_j⁻ are disjoint, z_j ≥ 0.
- The strict image of z_j is 0, so z_j is a combination of words with two positive factors, of degree at least 2.
- Those words lie in two tensor products of strong Steiner complexes, one for L and one for R. A positive combination with d z = 0 in positive degree is 0 there. So z = 0.

So **every** L-presentation of Q ⊗ D over a single suspension whose boundary terms have the strict images of spec §5.3.2 and use only faces of the cell has these 𝔉-tables, whatever templates are chosen. This is the check the text asked for. It does not use the script.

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

## 6. Open

Owner: thread "Take over orphaned invertibility and colimit items".

1. Bases with two or more suspensions. §1's argument does not cover the crossing homs, where words can have more than two positive factors.
2. The odd dual of Cocone(Q ⊗ (λDⁿ)°)[π] against spec's Cone((Dⁿ)° ⊗ Γ; c)[π].
3. The literal composite of spec §5.3.2 and §5.4.2 against 𝒞_III. §2 settles its tensor part for single suspensions.

Not formalized. The original script was re-run: 45 cases, 0 failing.
