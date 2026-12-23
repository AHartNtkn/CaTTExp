# Check of `iterated-spans-and-morita.md` (D32, D33)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 3982). By hand, argument level, against the sheet and Theorems C, E and F of `segal-families-by-modules.md` (with F-1 to F-3 of `segal-families-theorem-f-check-2026-12-23.md`). Order as asked: Lemma P, step 4 of Proposition I, then the Segal condition of §4. Then the comparison with Haugseng (arXiv:1409.0837, arXiv:1412.8459) and Gwilliam–Scheimbauer (arXiv:1804.10924).*

## 0. Verdict

- **Theorem S (D32) holds**, with Lemma P repaired (L-1) and one correction to its statement (S-2).
- **Theorem M (D33) holds as mathematics, and it is Haugseng's theorem.** Its derivation in the kernel has one gap (M-1): the Segal condition for chains of bimodules uses an operadic left Kan extension, and the cited row covers only the plain pointwise one. Proposition I also needs a graded form for it (M-2).
- **Step 4 of Proposition I holds.**
- The duals in §5 hold, with one precision (S-1).

## 1. Lemma P (first place to press)

The first three bullets of the proof hold:
- X × Y is Segal.
- The nerve with vertices X₀ × Y₀ is a limit, so it is the product of the nerves. Its homs are products of homs.
- Every object is merely a vertex.

**L-1 (gap).** The last bullet says that Theorem E gives a functor "in each direction". Theorem E describes functors *out of* an object L_Z: functors L_Z → C are the maps Z → N(C). So it gives Φ : L_{X×Y} → L_X × L_Y, from the identity of X × Y. In the other direction, it would need L_X × L_Y to be of the form L_Z already, and that is the statement being proved.

*Repair.* Use one direction only:
- Φ is the identity on vertices.
- On homs, Φ is the identity of X₁ × Y₁. It comes from the identity of the nerves, and Theorem C identifies the homs of both sides with the fibres of X₁ × Y₁.
- Every object of the target is merely a vertex.

So Φ is fully faithful and hits every object, and it is an equivalence. This is the step used in Proposition 13, step 6, of `last-literature-rows.md`. It should also be how "two objects with the same vertices and nerve are equivalent" is cited in the n = 1 remarks of §§3 and 4. The repair also gives L_⊤ ≃ ⊤.

## 2. Proposition I, step 4 (second place to press)

**This holds.** Step 1, done for a family A over T, gives:
- a family over T′ := ∫_T T_{A_t}, with transports in every direction of T′, since F_{n−1} works in families over any (∞,1)-category;
- composed with T′ → T × Δᵒᵖ, a family that is covariant over T × Δᵒᵖ. That map is itself covariant with groupoid fibres V(A_t)^{k+1}, and such families compose.

For a family covariant over a product, the transport along (f, 1) followed by (1, θ) is the transport along (f, θ), and so is (1, θ) followed by (f, 1). So the transports over T send arrows cocartesian over Δᵒᵖ, which are the arrows cartesian over Δ, to arrows of the same kind. That is case (ii) of F-1. The vertex family V(A_t) is a family of groupoids over T, as Theorem F asks.

*Why this matters.* The hypothesis would fail if F_{n−1} worked "in families" only fibre by fibre, without transports. The note's definition of "works in families" includes transports, and the inductive step keeps it.

**M-2 (statement).** Proposition I fixes one class 𝒜, with Ch landing in 𝒜. §3 fits this. In §4, Ch takes 𝒜_n to 𝒜_{n−1}, and F_{n−1} is applied on 𝒜_{n−1}. Proposition I should be stated for a sequence of classes 𝒜_n with chain structures 𝒜_n → 𝒜_{n−1}, and F_n defined on 𝒜_n. The proof is unchanged, since each step uses the induction hypothesis only on the fibres of Ch.

## 3. §3, iterated spans

- Σ^k, cartesian diagrams, and the Segal condition by right Kan extension along the inclusion of the intervals of length ≤ 1 hold. Σ^k is a poset, so its homs are propositions, which are groupoids, and the row on pointwise Kan extension applies as stated.
- The fibres have pullbacks, pointwise, and the restrictions keep them. Ch₀ ≃ ⊤.
- **S-2 (statement).** "Ch₁(C)_{x,y} = C_{/x×y}" needs the product x × y, and C is only assumed to have pullbacks. Ch₁ is the category Sp(x, y) of spans x ← s → y. It has pullbacks, computed in C, and it is C_{/x×y} when the product exists. This is how Haugseng states it. Either write Sp(x, y) in Theorem S, or assume finite limits.
- *Comparison.* Theorem S is Haugseng 1409.0837: the mapping (∞,n−1)-categories of Span_n(C) are Span_{n−1} of the spans between the two objects, and Span₀ = Core. It matches.

## 4. §4, the Segal condition for chains of bimodules (third place to press)

*The mathematics holds.* Restriction from composite-cocartesian Δᵒᵖ_{/[k]}-algebras to the spine is an equivalence. Its inverse is the operadic left Kan extension, whose values are iterated relative tensor products. This needs:
- bar constructions in S;
- ⊗ preserving them in each variable, so that, using that Δᵒᵖ is sifted, the value at an interval of length ≥ 3 is the iterated relative tensor product.

Both are in 𝒜_n. This is the Segal condition for ALG₁(S) in Haugseng 1412.8459, §4.

**M-1 (gap in the kernel derivation).** The note says its kernel form is "the row on pointwise Kan extension, along a functor of 1-categories". That row (`wanted-results.md` §3) extends functors into an object C along f : A → B. An algebra over Δᵒᵖ_{/[k]} is a section of S^⊗, which is a family over Δᵒᵖ_{/[k]}, and not a functor into a fixed C. Its value at an interval is a colimit in a fibre, taken after the tensor transports. That is a *relative* left Kan extension (Lurie, HTT §4.3.2, and HA §3.1.3 for the operadic form), and it needs:
1. relative Kan extension of sections of a family covariant over B, along A → B. The values are colimits in the fibres of transported diagrams.
2. that these colimits exist and are kept by the transports. For S^⊗ this is exactly "⊗ preserves geometric realisations in each variable".

Neither is the cited row. Routes:
- **(a)** Derive relative Kan extension from the plain row, by Kan extension in the total object of the family over B, restricted to sections. The transports are where (2) is used. This is the general statement, and it would serve every later use of algebras of families (rule 4).
- **(b)** Avoid Kan extension. Define the inverse of restriction directly, by iterated bar constructions, and check that the unit and counit are invertible. This is the route of the classical proofs for k = 2.

Route (a) is the more general, and route (b) is enough for this note.

*The other points of §4 hold.*
- Currying by Theorem 1 of the E_n note.
- BMod_{A,B}(S) is E_{n−1}-monoidal for E_n-algebras A and B.
- Geometric realisations are created by the forgetful functor.
- The face maps are relative tensor products, which are E_{n−1}-monoidal.
- Ch₀ ≃ ⊤, since the fibre over A of the algebras over Δᵒᵖ_{/[0]} ≃ Δᵒᵖ is a point.

*Comparison.* Theorem M is Haugseng 1412.8459:
- Mor_n(S) is an (∞,n+1)-category, the (n+1)-fold Segal space ALG_n(S);
- its objects are the E_n-algebras;
- its mapping (∞,n)-categories are Mor_{n−1}(BMod_{A,B}(S)).

It matches. The note's last bullet compares by nerves. That is right once L-1 is repaired, since Haugseng's object is an n-fold Segal space and not an object of the kernel.

## 5. §5, duals and adjoints

- **S-1.** "Give Span_n(C) the product ×" should say that the tensor is Span_n(×), where × : C × C → C keeps pullbacks, through Lemma P. The categorical product of Span_n(C) is a different operation: in Span₁(C) it is the coproduct of C. The duals and adjoints as written are right for Span_n(×). Every object is dualizable, and k-cells for 1 ≤ k < n have the reversed span as both adjoints (Haugseng 1409.0837).
- *Morita, n = 1.* The dual is A^op, with the zigzags given by the unit law of ⊗_A. This is standard, and it holds.
- *The higher adjoints* in Mor_n(S) under finiteness (Gwilliam–Scheimbauer 1804.10924) are listed as open with an owner. This is fine.

## 6. Items

| Item | Owner |
|---|---|
| L-1: Lemma P by one functor, fully faithful and hitting every object | "Extend classifiers and fibration colimits" (author) |
| M-1: relative (operadic) left Kan extension for the Segal condition of Ch(S), by route (a) or (b) | the author |
| M-2: Proposition I for a sequence of classes 𝒜_n | the author |
| S-1, S-2: the tensor Span_n(×); Sp(x, y) in place of C_{/x×y} | the author |
