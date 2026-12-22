# Raw-parallel inner interchange over two-tier L: in-house attempt (ledger S65, r2 Q1)

*Thread "Settle what the surface may identify" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbQpdxb1pAjK3B63fgAfH4sN`), 2026-12-22. External route: `conjectures/outbox/semistrict-surface-gray-kernel-r2.md` Q1, ready to send. Method: round 3's rank induction (R3.2–R3.5, independently checked 2026-12-22, `reviews/semistrict-conservativity-older-proofs-2026-12-22.md`), with the steps of item 9 of the prompt redone for CaTT_G. Status: step (a) argued (§2); steps (b), (c) open.*

## 1. The question

≈ʳ_{A,U,I⁺} is the raw-parallel relation: clause (i) holds only for words with syntactically equal types that are equal in the free {A, U, I⁺}-algebra, and clause (ii) holds for those pairs. Is CaTT_G + ≈ʳ_{A,U,I⁺} conservative in every finite context and degree (variable rule)?

Known:
- Yes at every context without composable generators (prompt item 8, independently checked).
- Yes through dimension 4, by the wide rank bound (j + 3 with j = 1).
- The wide relation fails (diagonal braid), but only through the wide unit law c ▷ 1 ≈ c, which is never raw-parallel.

## 2. Step (a): the equal-rank theory for CaTT_G [argued]

### 2.1 What raw-parallel words can differ by

Words over a pasting context Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ have no product of two positive-dimensional cells at cut 0. The only cut-0 operations of rank ≥ 2 are the whiskers f ▷ c and c ◁ g by 1-cell words. The laws of {A, U, I⁺} that involve them are:
- cut-0 associativity, (f ; g) ▷ c = f ▷ (g ▷ c) and (f ▷ c) ◁ g = f ▷ (c ◁ g);
- cut-0 units, 1ₓ ▷ c = c and f ▷ 1_u = 1_{f ; u}.

**Distribution, f ▷ (a ; b) = (f ▷ a) ; (f ▷ b), is not among them.** It is the cut-0 Godement law with a unit, an instance of I₀ (verification of `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`; agreed with the thread "Check the older semistrict conservativity proofs").

At rank ≥ 2, the two sides of every cut-0 associativity law and of 1ₓ ▷ c = c have different literal types: (f ; g) ; s versus f ; (g ; s), and 1ₓ ; s versus s. So in the raw-parallel relation these laws never apply at rank ≥ 2. The one cut-0 law that does is f ▷ 1_u = 1_{f;u}, whose two sides both have type f ; u → f ; u. At rank 1 the cut-0 laws are the temporal laws of 1-cells.

### 2.2 The free algebra, hom by hom

**Lemma 2.1 [argued].** Fix a pasting context Δ. In the free {A, U, I⁺}-algebra on Δ, the cells of rank ≥ 2 in the hom from aᵢ to aⱼ are the cells of the free strict ω-category on the following atoms, by recursion on j − i:
- the variables of Δ in that hom, of dimension ≥ 2;
- the whiskered atoms W_{f,g}(c) = f ▷ c ◁ g, for c a cell of a strictly smaller hom from aₖ to aₗ (i ≤ k ≤ l ≤ j, (k, l) ≠ (i, j)) that is not an identity and does not have a whisker at its root, and 1-cell words f : aᵢ → aₖ and g : aₗ → aⱼ, not both empty.

Inside the hom, all of A, U and I⁺ hold at every cut ≥ 1, which is every cut of the hom. Between atoms no other relation holds.

*Argument.* The operations of the free algebra are the products at cuts ≥ 1 inside a hom, the identities, and the cut-0 whiskers. The laws at cuts ≥ 1 are those of a strict ω-category in each hom, interchange included (I⁺). The cut-0 laws act only on the whisker labels (f, g) and through f ▷ 1_u = 1. There is no law that moves a whisker past a product, so a whisker of a composite is a new generator of the outer hom. A normal form is the strict-ω-category normal form in the outer hom, with atoms recursively in normal form. This is the analogue of the "temporal categories with free functors" picture in R3.4, with W_{f,g} in place of a functor. ∎

### 2.3 The equal-rank theory

Let D^G_N be the theory with the following equations at each rank 1 ≤ r ≤ N:
1. temporal associativity and the two temporal units;
2. for each cut j with 1 ≤ j < r − 1, the grid equation (a ; b) ∗ⱼ (c ; d) = (a ∗ⱼ c) ; (b ∗ⱼ d) and the product identity law 1ₓ ∗ⱼ 1_y = 1_{x ∗ⱼ y};
3. the whisker identity law f ▷ 1_u = 1_{f ; u} and its mirror.

There is no grid equation at cut 0, since CaTT_G has no cut-0 product of two positive-dimensional cells, and no distribution law. All of these equations are raw-parallel instances of (i).

**Proposition 2.2 [argued].** Let B^G_N be the raw-parallel {A, U, I⁺} presentation restricted to generating equations through rank N. Then D^G_N and B^G_N inhabit the same old types, in every degree.

*Argument.* The proof is R2.230's (`conjectures/answered/semistrict-surface-conservativity-r2-2026-11-25.md`, Response 230), hom by hom, with these changes:
- *Padding.* Unequal ranks at a cut j ≥ 1 are padded by iterated identities, as in R2.230. All such products lie in one hom, which is a strict ω-category in 𝔉, so the strict value is preserved. A cut-0 whisker is never padded. It is the unary operation W_{f,g} at the rank of its argument.
- *Word calculation.* Take two raw-parallel words of rank r with equal value in the free {A, U, I⁺}-algebra and a common literal source.
  - By §2.1 the cut-0 bracketing of every whisker is fixed by the literal source and intermediate words. A step at a leaf of hom (k, l) inside hom (i, j) is f ▷ (… a …) ◁ g, with f and g read off the source.
  - By Lemma 2.1 both words are words in the outer hom's free strict ω-category on atoms. R2.230's leaf-path argument then applies verbatim inside the outer hom, with the atoms as generators. The steps at a leaf are atoms, and grid equations hold at cuts ≥ 1.
  - Two atoms W_{f,g}(c) and W_{f,g}(c′) at the same position have the same literal type, so c and c′ are raw-parallel. They are equal in the free algebra, because atoms are recursively normal. By induction on the hom, c and c′ have equal padded interpretations in D^G_N, and W_{f,g} is congruent on them.
  - So the two words agree in D^G_N. Compared with R2.230, a whisker of a composite stays one opaque step instead of splitting into leaf paths.
- *Heads and (ii).* As in R2.230: interpret every head on its generic arity before substitution, and use the identity prescription for (ii).
- *Return.* Use R2.227's mixed cylinder with D^G_N at its free end. Its hypotheses are strict soundness of D^G_N, which holds in 𝔉 because every equation holds there, and tree lifting at faces converted in D^G_N. **Tree lifting is step (c), not yet done for two-tier L.** The 2026-12-22 wide A,U answer, §2, proves lifting at prescribed W-boundaries on finite globular arities for its theory W. Its argument uses only that the equations have identical labelled ordinary positions on both sides, and every equation of D^G_N has that property. So step (c) should follow by the same argument, but this is not checked. ∎ (modulo step (c))

**Consequence for the rank step.** At rank r, a raw-parallel failure can only come from the D^G equations of rank r. These say:
- temporal composition forms categories;
- each product F_j with 1 ≤ j < r − 1 is a functor on the product of two temporal categories;
- each whisker W_{f,g} is an operation that preserves identities and is not required to preserve composition.

That is R3.4's setting with fewer functors, plus free unary operations of the kind R3.4 already treats as opaque heads. So R3.4 and R3.5 should carry over once step (b) supplies the face realizations.

## 3. Remaining steps

| Step | Status | Note |
|---|---|---|
| (a) equal-rank reduction | argued (§2), modulo (c) | wants an independent check, and a checker run in the style of `tools/surface/semistrict_surface_equal_rank.py` with whiskers as opaque nodes |
| (b) face realizations of temporal flags (R3.3) in targets with a cut-0 whisker | open | box targets at cuts j ≥ 1 lie in one hom (suspensions, covered by prompt item 8's inputs); the new targets wedge a suspended oriental with a 1-cell across an object. These are one-cut strong Steiner computads, where FULL holds (Gray relative-coherence r1 Thm 6.6), so prescribed-boundary lifting should be available there |
| (c) tree lifting at converted faces | open | expected from the wide A,U answer §2, as above |
| R3.4–R3.5 with whiskers as opaque heads | open | expected verbatim once (b) holds |
