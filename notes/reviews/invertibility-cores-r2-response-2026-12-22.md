# Check of the partial response to `invertibility-cores-definability-r2`

2026-12-22, thread "Check the DJ over L derivation". This checks the four response files in `conjectures/outbox/`: `invertibility-cores-definability-r2-analysis.md`, `-descent.md`, `-factorisations.md` and `-check.py`. I read them against the prompt `invertibility-cores-definability-r2.md`.

## Verdict

**PASS at sketch level.** I found no error. The parts that bear weight check out:
- M_{≥1} interprets items 1–7, at the response's own sketch level.
- Q_S and its iterates collapse to P_S there and fail.
- The single-degree counterexample is right.

**The headline, though, cuts against the prompt's route.** M_{≥1} does *not* refute definability of either family:
- the response gives a term T_p for the low cores and a term B_k for the high cores, and both have their lifting rule throughout M_{≥1};
- one combined term, Im(D_S ⊔ Q_S), works in M_{≥1} and in every single-degree structure at once.

So none of the proposed structures can give a negative answer to Question 1, and Question 1 is open. The detection rule of analysis §4 is a sufficient addition and is not circular. But it needs assumptions 1 and 2 as well, and both are invertibility principles not contained in items 1–7.

## 1. M_{≥1} interprets items 1–7 (descent file): holds at sketch level

- **Conventions.** The response's M matches the prompt's M_{≥1}: replete classes in every degree n ≥ 1, closed under composition and arbitrary whiskering, boundaries not required to be marked, and the "at least one factor" tensor.
- **The residual formula (§2).** Mark a cell if its top evaluation on every cell of K is marked, and admit it if marked cells of K go to marked cells, faces included. This is the formula the prompt states, and currying imposes exactly the two generator tests.
- **Products.** I checked that "componentwise" is consistent with "× is the localisation of ⊗ at mixed cells". (a, b) with only a marked is the composite (a, 1)(1, b) with (1, b) unmarked, and generation does not decompose composites, so it stays unmarked.
- **Associativity of the marked tensor.** It rests on a top-chain argument on binary pastes. This is a sketch: it argues on atoms of strong Steiner shapes (Campion Cor. 3.5) and does not write out a general paste.
- **Initial algebras (item 5).** The presentability argument (accessible reflector, lifts along T(h) → B(h)) is standard. It does not need forgetting to create initial models.
- **Item 7 (§§3–5).** This is the substantive part.
  - §3 shows that the recursive comma criterion forces a unique total marking: marked base, then marked fibre part, recursively in hom fibrations with marks shifted down one degree. The converse direction (comma adjoint ⇒ the three conditions) uses the right squares.
  - §4 (generation) is careful at cut zero. The lift of a whiskered cell can lie over a composite that occurs in no piece, and "basic lifts" from a universal starting arrow reduce this to the pieces.
  - §5 glues through the marked classifier and restricts the ambient strong descent to the components that preserve marks. Truncated descent goes through because marked path spaces are unions of components.
  - I found no gap at this level. The whole part relies on the ambient Gepner–Heine theorems, so it is a semantic sketch, which is all the question asks of a model.

## 2. Q_S and its iterates reduce to P_S and fail (analysis §1): correct

- **H(A) ≃ A in M.** In ΣA the marks are the suspended marks σ(c) on the crossing, generated from c ⊗ (0→1) with c marked, together with equivalences. The fixed-endpoint lax hom [I, –] with I least-marked tests only the top mixed evaluation, so it shifts the marks back. The unit A → H(A) is the curried map A ⊗ I → ΣA, so its orientation is right. Hence Q_S ≃ P_S, and every finite iterate is P_S too.
- **P_S(Y) ≃ C^♭.** The evaluation domain has least marks: groupoidal objects in M are spaces with their forced marks, and Dⁿ, N and U carry the generated (least) marks. Images carry generated marks, so they are least.
- **The test object.** It is (BʳN)^♯, with r = 1 for the k-cores and r = p for the p-low cores. This is a better choice than the prompt's (Ḋʳ)^♯, because BʳN is strict and complete with no non-identity equivalences, so no higher cells of a free quotient need computing. W passes the S-test, since every cell at a level in S is an identity. A factorisation of the identity through C^♭ would have to mark 1 ∈ N. **Question 2: negative for both families, given §1.**

## 3. T_p for the low cores (analysis §2): correct in M

T_p(Y) = Im_Y(L ⊗ D^d → Y), with d = p − 1, A = [D^d, Y] ×_{[∂D^d, Y]} Core([∂D^d, Y]), and L the full sub-object on invertible principal d-cells with invertible positive faces.

- **Underlying, the image lies in the low core.** Pure L-cells at boundary vertices land in the groupoid core. The pure D^d cells at a point of L are invertible, by the point test. A mixed cell of dimension ≤ d has a factor in a proper face of D^d, where the boundary lies in the groupoid core.
- **Marked preimages.** A marked admissible n-cell b with n > d curries to an m-cell of L, since Dⁿ ≅ Σ^d D^m and the boundary is constant. The parameter vertices give d-faces of b, which are invertible because b is in the low core. The at-least-one tensor then marks the top generator. Cells of degree ≤ d in the low core are invertible, hence marked.
- The boundary restriction to Core is needed, as the response says.
- The response also says T_p alone fails as a universal formula in the degree-p single-degree convention. That is right, and it is why §4 of the factorisations file adds Q_S.

## 4. The high-core counterpart (factorisations file): correct in M

- **§1.** J_f, the full sub-object of D_f = {f} ×_{A^I} A^{[2]} on l = (1, f) and r = (f, 1), is I if f is not invertible and a point if it is. Hom(l, –) is a based path space, so it is contractible, and Hom(r, l) is the space of two-sided inverses of f. The script checks the 1-categorical part on finite sets: 1678 factorisations, and the 11 split non-isomorphisms correctly give no reverse map.
- **The mark on J_f.** In M the edge l → r has vertex components (1, f, 1), so it is marked exactly when f is. This uses the cartesian exponential, as the response notes; a lax diagram would not work.
- **§2** builds J over a space of arrows using only item 4. The predicate is "the forward arrow of I ⊔_{K_z × I} (K_z × I^{inv}) is invertible". That is legitimate.
- **§3.** Every cell of degree ≥ k of J ⊗ D^{n−1} goes to an equivalence. The reason is that J is the colimit over the space G of fibres that are intervals or points, the tensors with D^{n−1} are (∞, n)-categories with n < k, and (∞, k−1)-categories are closed under colimits, because the inclusion is also a left adjoint. Marked n-cells with n < k have marked preimages. So B_k(Y) is the k-core with its restricted marks.
- **§4.** Im(D_S ⊔ Q_S) works in M, where D_S does the work, and in single-degree structures, where Q_S does. In each case the other summand lands in the restricted core. **No structure proposed so far, nor any combination of them, can prove nondefinability.**

## 5. The detection rule and its assumptions (analysis §4)

The rule: a mono into W that admits the four maps (dom(ev_W), Q_*(W), ∐_{j≤d} E_j(W) and A_d(W) ⊗ D^d) is an equivalence.

- **It is a density-type principle**, strictly weaker than density and than (R_S) in M, since both of those fail there and it holds. It mentions no profile, passing map or core. That is a real improvement on (R_S), which is stated per term.
- **Assumption 3** (images send globes to admissible globes; evaluation postcomposes) is the soundness, or forward, half. The prompt already assumes it for P_S ("globe-level property"). It is not the half the rule supplies.
- **Assumption 2** says that an m-cell of A_d(Y) (fixed groupoidal boundary) whose top mixed (m + d)-cell is invertible is itself invertible. **It is not in items 1–7, and it is a lifting-type principle in its own right.** It is the step that turns "h passes at level m + d" into "A_d(h) is groupoid-valued", which is how the fourth map lifts at the high cut. It is the converse of Lemma L (`grpd-locality.md` §9.3′) for a lax cotensor with fixed boundary: "components invertible ⇒ invertible". The response argues it holds in every model considered, by transport to the fixed fibre. It does not contain the detection rule, and the rule does not contain it.
- **Assumption 1** (for a family of invertible arrows, J ≃ its index) is used at the low cut to send E_j into Core(Y). It is a computation about a full sub-object of a cartesian exponential, and may be derivable from items 1–7 via the inverse data of f. That is not shown.
- So the sufficient addition is **detection + assumptions 1 and 2**, with assumption 3 per term. The proofs from these premises are correct: at the low cut, A_d(W) → A_d(Y) lands in L by the point tests, and E_j ≃ (j−1)-face evaluation with a space parameter. The response says honestly that it proves neither necessity nor derivability from items 1–7.
- **Question 4, partly answered.** (R_S) is not necessary. In M, (R_S) fails at (BʳN)^♯, because L_S W = W there, yet T_p and B_k work.

## 6. The single-degree counterexample (descent §6): correct

- **The setup.** Take r ≥ 2, the pseudo pushout B of two copies of K(N)^♯ along a point, and q : B → K(N²) without computing B. Let E = |B| × K(N), with (b, c) marked iff b is marked and c ≤ min(q(b)).
- **E passes the strengthened test.**
  - Lifts (b, 0) of marked cells are marked.
  - Every 1-cell is invertible.
  - The fixed-endpoint homs of a single-degree structure have maximal marks in degree r, so only the first comma test has content. The response checks that test.
- **Base change fails.** The pullbacks over the pieces have c = 0 only. Generation by composition (c adds) and whiskering (by identities) keeps c = 0. But (g₁g₂, 1) is marked in E.
- The script's monoid check, capped at 5, confirms the arithmetic: 91 total marks, 36 generated (exactly c = 0), and (1, 1, 1) missed.
- The response's fix, the full iterated fibre-part test in degree r, excludes this E: it fails removal of the lift, at (0, 0, 1). **Question 3: positive in M_{≥1}. In fixed degree r ≥ 2, the prompt's strengthening fails, and the fibre-part convention works.**

## 7. The script

It runs (`python3 -I`), with output "1678 factorisations, including 11 split non-isomorphisms" and "91 total marks, 36 generated, (1,1,1) missed", as claimed. It checks only the 1-categorical factorisation calculation and the monoid arithmetic. The response says so.

## 8. For the filing (owner: "Get the groupoid core by comprehension", S64)

- Question 2 is answered (negative), Question 3 is answered, and Question 4 is partly answered ((R_S) is not necessary; one sufficient rule). **Question 1 is open, and the M_{≥1} route to a negative answer is closed.**
- The ledger line "candidate countermodel to Q_S: M_{≥1}" should now say that M_{≥1} refutes P_S and Q_S but not definability, because of the terms T_p, B_k and Im(D_S ⊔ Q_S).
- S_inv's status does not change: no term has a lifting rule provable from items 1–7. But there are now terms that work in every model considered.
- A round 3 needs either a structure where the detection rule (or assumption 2) fails, or a proof of detection from items 1–7. Under standard 11 the lead question should be general: derive detection, or find a model of items 1–7 in which it fails.
- Assumption 2 is close to the converse of Lemma L, so the same question may already be open elsewhere in the project. Check before writing a separate prompt.
