# Reading of `kernel-soundness.md` §62 (T5: H3 and H5 for Gl^J)

*Reader: thread "Get the groupoid core by comprehension", 2026-12-23, at the coordinator's request, as a hostile reading. Text read: §62 as merged in PR 3188. I started from the three thinnest points listed at its end.*

## Verdict

**H3 and H5 hold in Gl^{(J)}, but the first-structure row is wrong as written. It needs the same relative construction as the last-structure row (G-1).**
- With that repair, §62's conclusion stands: Theorem R's hypotheses hold in Gl^{(J)}.
- Thinnest point 2 (residuals) is correct; I check it below.
- Point 1 (j_! on last structures) reduces to a lax comparison that holds for the sources H4′(b) admits. The same comparison, in the other direction, is needed for the repaired first structures.
- Point 3 is a citation that I accept.
- One more gap is small (G-2).

## G-1. First structures are not componentwise when a source is not componentwise

The row says the initial Gl-structure is (I_C, I_syn, the unique I_C → G I_syn), and its mapping space is a pullback of three contractible spaces. That presumes:
- **(a)** the C-part of the Gl-source S^Gl(Y) is S_C(Y_C) for every glued object Y;
- **(b)** G Y_syn is a C-structure, so that Map_C(I_C, G Y_syn) is a space of *structure* maps and contractible.

Both hold only when S^Gl is componentwise. By §62.2–62.3 themselves, it is not always:
- **A residual with X in it.** The C-part of A\Y in Gl is the three-piece pullback (A_C\Y_C) ×_{A_C\G Y_syn} G(A_syn\Y_syn), not A_C\Y_C. So a Gl-structure on Y gives Y_C a structure only on that pullback. Y_C is then not a C-model, and initiality of I_C does not apply to it.
- **A nested last expression.** §62.3 admits one in sources, with C-part P computed in the slice over G U_syn, not the last structure of Y_C. The same failure follows.
- The Core is a last structure, so the same holds for any source that applies Core to X.

**Repair, dual to the last-structure row.**
1. Take I_syn initial in 𝒮^{(J)}.
2. Let T be the endofunctor of the slice C^{(J)}/G^{(J)} I_syn that sends x : X → G I_syn to S^Gl(X, I_syn)_C → G S(I_syn) → G I_syn. The first map is the structure map of S^Gl, natural by H4′(b), (G1) and (G2); the second is G of the structure.
3. The slice of a presentable category is presentable, and T is accessible: the sources are, and the G-terms are constants. So T has an initial algebra I_C.
4. **Initiality in Gl.** Take a Gl-structure Y and let k : I_syn → Y_syn be the unique syntactic map.
   - The pullback Y_C ×_{G Y_syn} G I_syn → G I_syn is a T-algebra. Its structure map has two parts: S^Gl(pullback)_C → S^Gl(Y)_C → Y_C, and T's structure map to G I_syn. Both are given by the functoriality of S^Gl on strong morphisms (H4′(b)), and the pullback is finite.
   - Map_Gl(I, Y) ≃ Σ_{k} Map_{T-alg}(I_C, k*Y_C) is a pullback of a contractible space by a contractible fibre, so it is contractible.
5. **Faces.** j* must preserve the initial algebra. j* has the right adjoint j_* (Ran). j_* lifts to algebras given a comparison S j_* → j_* S. That comparison is the mate of j* S ≃ S j*, which holds because H4′(b) makes S pointwise. So j* lifts as a left adjoint and preserves initial objects. **This should be written once, next to thinnest point 1, which is the same argument in the other direction.**

When S^Gl *is* componentwise (limits, colimits, ⊗, linear sources), the repaired I_C is the initial C-structure, and the row as written is the special case.

**What depends on the row.**
- The Img row says "Img is a first structure, so componentwise". It inherits G-1 if a source of Img contains Core or a residual in X.
- K1 compares at points, so it is not affected by whether the C-part is the plain initial structure or the relative one.
- The Img row should say "first structure, relative form (G-1)". The Core row already reads its C-part relatively.

## G-2. The coherence rule needs the syntactic filler space contractible, not only inhabited

§62.3 writes the Gl filler space as the fibre of the C^{(J)}-filler space over G of the syntactic filler. In fact it is the pullback Fill_C ×_{Fill_C(G-side)} Fill_syn, which is contractible only if Fill_syn is contractible too.
- The rule gives existence.
- Contractibility in 𝒮 is uniqueness up to ≡ cells, which comes from (E) and the coherence of coherences in the syntax.
- That is P1 in 𝒮, true. It should be cited, rather than only "exists by the rule".

## Thinnest point 1. j_! on last structures

- j_! (extension by ∅ along a cosieve) lifts to coalgebras given a lax comparison j_! S → S j_!.
- **At vertices outside the image,** the left side is ∅, so the comparison is the unique map.
- **At vertices in the image,** it needs S(j_! X)(u) to receive a map from S(X)(u).
  - This holds when S is pointwise: limits, ⊗ with an object over Γ, and X-free parts, where ∅ → B is the map.
  - For a residual, Lemma 1.2 computes the value at u from the vertices of u/J. These lie in the image, because the image of a cosieve is upward closed, so the value is unchanged.
- The note's "S commutes with j_! up to the finite copower" is stronger than what is true: constant parts do not commute with j_!. It is also stronger than needed: only the lax direction is used.

## Thinnest point 2. Residuals (checked)

The mapping spaces of Gl are pullbacks Map_C(Z_C, Y_C) ×_{Map_C(Z_C, G Y_syn)} Map_𝒮(Z_syn, Y_syn).

**The three-piece object is the residual.**
1. Map_Gl(A ⊗ Z, C) = Map(A_C ⊗ Z_C, C_C) ×_{Map(A_C ⊗ Z_C, G C_syn)} Map(A_syn ⊗ Z_syn, C_syn). The C-part of ⊗ in Gl is A_C ⊗ Z_C, with the structure map through (G2).
2. By the residual adjunction in C and in 𝒮, this is Map(Z_C, A_C\C_C) ×_{Map(Z_C, A_C\G C_syn)} Map(Z_syn, A_syn\C_syn).
3. Map_Gl(Z, Pb) has the same form, by pasting pullbacks. The leg G(A_syn\C_syn) → A_C\G C_syn is the mate of G A ⊗ G(A\C) → G(A ⊗ (A\C)) → G C, by (G2), followed by precomposition with a : A_C → G A_syn.

So the residual exists, given biclosedness in C and lax monoidality of G. Only the matching side of (G2) is used. Directed cells come through the lax cotensors, which are componentwise by (G1), so the ω-categorical universal property follows from the mapping-space one.

## Thinnest point 3. Descent

The mixed leg is (DESC-maps) in C^{(J)} for (F_C, φ′* G F′_syn), with G F′_syn a fibration by (G1). Its naturality in J is Theorem R's row 12 in C^{(J)}. I accept the citation. Nothing in Gl adds to it, because the comparison is a map of cospans whose legs each base change.

## The other rows

| Row | Reading |
|---|---|
| Gl^{(J)} = (C ↓ G)^{(J)} | correct: the power is a right adjoint, and the comma is a limit |
| finite limits, colimits, ⊗ | correct. The comma with the identity on the left creates colimits. Limits need (G1), and only finite ones are used |
| last structures | correct in form (relative, in the slice over G U_syn); point 1 above |
| Core | correct, as a last structure |
| (cells) | correct, through the last-structure row |
| descent | correct; point 3 |
| H4′(b) | correct, with the change that nested *first* expressions are relative too (G-1), not componentwise |

## Items and owners

| Item | Owner |
|---|---|
| G-1: rewrite the first-structure row in relative form, add the j* argument, and change "componentwise" in the Img row and in H4′(b) | "Prove the whole kernel sound" |
| G-2: cite P1 in 𝒮 (contractibility) in §62.3 | "Prove the whole kernel sound" |
| Point 1: write the lax comparison j_! S → S j_! once | "Prove the whole kernel sound" |
