# Raw-parallel inner interchange over two-tier L: in-house attempt (ledger S65, r2 Q1)

*Thread "Settle what the surface may identify" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbQpdxb1pAjK3B63fgAfH4sN`), 2026-12-22. External route: `conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md` Q1, ready to send. Method: round 3's rank induction (R3.2–R3.5, independently checked 2026-12-22, `archive/reviews/semistrict-conservativity-older-proofs-2026-12-22.md`), with the steps of item 9 of the prompt redone for CaTT_G. Status (2026-12-22, after the independent check `archive/reviews/raw-inner-interchange-gray-2026-12-22.md`): see §0.*

## 0. Status after the independent checks

**Checked twice (2026-12-22).** The repairs below passed a second reading by a different thread (`archive/reviews/raw-inner-interchange-gray-second-reading-2026-12-22.md`): Proposition 2.2′ holds at argument level with no further missing equation, and the changed rank-step templates hold at construction level. One condition is made explicit: in clause (i) both words must be well typed in CaTT_G itself. Admitting words typed only by conversion would give the wide unit law c ∗₁ 1_v ≈ c, and conservativity would fail (second reading §6). **So ≈ʳ_{A,U,I⁺} is conservative over CaTT_G in every finite context and dimension (variable form), and r2 Q1 is settled.**

The independent check found one missing equation in step (a) and one false claim in the rank step. It repaired both, and found step (b) unnecessary. With the repairs:

- **≈ʳ_{A,U,I⁺} is conservative over CaTT_G in every finite context and dimension, variable form** [argument level for the parts that were checked; the repairs (review §§2–3) are the reviewer's own and second reader: passed, see above]. Conservativity passes to subsets, so this would be the whole classification asked for in r2 Q1.
- *Step (a).* The theory needs one more equation, distribution under an **identity** whisker, 1ₓ ▷ (a ; b) = (1ₓ ▷ a) ; (1ₓ ▷ b) and its mirror. Its two sides are raw-parallel and both equal a ; b by U, so it is a clause (i) instance. §2.1's claim that the cut-0 unit law never applies at rank ≥ 2 is false: clause (i) compares raw-parallel end points, and the chain of laws between them may pass through words of other types. The theory D̃^G (§2.3, item 4) is D^G plus this equation, and Proposition 2.2′ (review §2) proves D̃^G sufficient. A finite test (`tools/researcher-checks/raw-inner-interchange-2026-12-22/words_check.py`, 398,229 words) finds D^G missing equalities in seven of nine contexts, from 5 nodes, and D̃^G missing none.
- *Rank step.* "Whiskers are opaque heads, so R3.4–R3.5 carry over verbatim" is false. f ▷ 1ₓ must be an identity edge, and a substitution can make f an identity. Review §3 gives the changed templates: L₁, R₁ (whiskering by identity arrows) are simplicial functors through a lift δ of the identity on U^•, and W_f for other arrows has its own replacement K̂^•. [construction level]
- *Step (b)* (§3.2) is correct but **not used**. R3.5 lifts only on pasting arities, two-row trees inside one hom, and finite globular sets. So the result does not depend on the homwise strong Steiner theorem. For r ≥ 2 a rank-r head has all its rank-r slots in one hom, so the Alexander–Whitney tag acts only at rank 1.
- *Step (c)* (§3.1) holds, argument level (review §5).
- *The 25-variable context* (§3.4): the two 6-terms are **not** ≈ʳ-related, by direct computation (`middle_wire_check.py`, review §6). The exchange tiles collapse; the perimeter squares do not.

The text below is the pre-review draft, with corrections marked.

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

At rank ≥ 2, the two sides of every cut-0 associativity law and of 1ₓ ▷ c = c have different literal types: (f ; g) ; s versus f ; (g ; s), and 1ₓ ; s versus s. So in the raw-parallel relation these laws never apply at rank ≥ 2. The one cut-0 law that does is f ▷ 1_u = 1_{f;u}, whose two sides both have type f ; u → f ; u. **[Corrected 2026-12-22: false.** Clause (i) asks for equality in the free algebra between raw-parallel end points, and the chain of laws may pass through words of other types. 1ₓ ▷ (a ; b) and (1ₓ ▷ a) ; (1ₓ ▷ b) are raw-parallel and both equal a ; b by U. See §0 and item 4 of §2.3.**]** At rank 1 the cut-0 laws are the temporal laws of 1-cells.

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
3. the whisker identity law f ▷ 1_u = 1_{f ; u} and its mirror;
4. **(added 2026-12-22, review §2)** distribution under an identity whisker, 1ₓ ▷ (a ; b) = (1ₓ ▷ a) ; (1ₓ ▷ b), and its mirror, for composable r-cells a, b. D^G with item 4 is written D̃^G.

There is no grid equation at cut 0, since CaTT_G has no cut-0 product of two positive-dimensional cells, and no distribution law. All of these equations are raw-parallel instances of (i).

**Proposition 2.2 [false as stated for D^G; holds for D̃^G as Proposition 2.2′, review §2, argument level].** Let B^G_N be the raw-parallel {A, U, I⁺} presentation restricted to generating equations through rank N. Then D^G_N and B^G_N inhabit the same old types, in every degree.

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

That is R3.4's setting with fewer functors, plus free unary operations of the kind R3.4 already treats as opaque heads. So R3.4 and R3.5 should carry over once step (b) supplies the face realizations. **[Corrected 2026-12-22:** with item 4, whiskers by identity arrows are functors, and the others preserve identities. They are not opaque heads, since f ▷ 1ₓ must be an identity edge and substitution can make f an identity. The changed templates are in review §3. Step (b) is not needed.**]**

## 3. Steps (c) and (b) [sketch]

### 3.1 Step (c): tree lifting at converted faces

The wide A,U answer (`conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`, A,U part §2) proves that H(P) → W(P) → F(P) are weak equivalences on finite globular arities P, and that W(P) → F(P) lifts globes at prescribed W-boundaries. It uses three facts about W:
- (i) the cartesian arity map from 𝔉 to the free strict ω-category monad;
- (ii) each generic head has ordinary shape its entire tree;
- (iii) each generating equality has identical labelled ordinary positions on its two sides.

(i) and (ii) do not depend on W. For W = D^G_{r−1}, (iii) holds for every generating equation:
- temporal laws: both sides list the same discs;
- grid law at cut j ≥ 1: both sides use a, b, c, d once, at the same positions;
- product identity law and whisker identity law: both sides have the positions of x, y (resp. f, u) with identities above.

So the argument applies verbatim and gives step (c). [sketch: the A,U proof was read at construction level and independently checked; its transfer to D^G was not checked]

### 3.2 Step (b): face realizations [correct but not used, review §4]

R3.3 needs prescribed-boundary lifting in three kinds of target:
- *Temporal rows:* the suspended orientals glued at vertex globes of dimension d ≥ 1.
- *Boxes:* U_p ∨ⱼ U_q, at cuts j ≥ 1.
- *Opaque heads with diagrams in their slots:* the computad G, which is a head arity with its top discs replaced by suspended orientals (R3.3, second half).

Rows and boxes at j ≥ 1 lie in one hom, so they are suspensions. Prompt item 8's inputs give lifting there, by the comparison of L on suspended contexts with CaTT (Gray relative-coherence r2 Part X) and plain CaTT's prescribed-boundary theorem on strong Steiner contexts.

For a cut-0 whisker, the head arity is a Gray tree with a 1-cell f across an object. G is then a graph together with orientals in one hom, attached across one cut. This is a one-cut strong Steiner computad, so FULL and ELid hold there in every dimension (r1 Theorem 6.6, verified). Free Gray homs are rigid (r2 Part II), so the strict-target lifting criterion that R3.3 uses (H_G → F_G a trivial fibration) holds.

**General opaque heads (2026-12-22, revised).** The earlier draft of this paragraph worried that a head with active cells in two adjacent homs gives a G that is not one-cut, so that lifting on G would need the strong-Steiner Q1 of the Gray relative-coherence line. That Q1 has since been **refuted** (`conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md`, independently checked): a 25-variable context with strong Steiner strict quotient fails ELid₆ and FULL₇, because a directed interchanger is shared between two adjacent homs. So lifting on G must come from a stronger hypothesis. It does, as follows. [argued]

- *G is a wedge.* The head arity P is a pasting context ΣΘ₁ ∨ … ∨ ΣΘₙ. Every top disc of P lies in one summand ΣΘ_i, and R3.3 replaces it by a suspended oriental above the same lower poles, inside the same hom. So G = ΣK₁ ∨ … ∨ ΣKₙ, with K_i the computad Θ_i with its selected top discs replaced. No generator of G crosses an object, so no cell plays the role of the counterexample's shared interchanger.
- *Each K_i is strong Steiner.* This is R3.3's own argument (r3 answer, the paragraph on G), applied to one summand at a time: in a strong order of Θ_i's basis, replace each selected maximal generator by the ordered basis of its suspended oriental above the same poles.
- *G is homwise strong Steiner.* On a wedge, 𝔉(G)(a_i, a_j) = νK_{i+1} ⊗ … ⊗ νK_j (Gray tensor), and the tensor of strong Steiner complexes is strong Steiner, with the tensors of atoms as atoms (Steiner, arXiv math/0403237, §3; Ara–Maltsiniotis, arXiv 1607.00668, App. A). The word generators of a wedge are the tuples of generators, one per hom. Their actual faces are the tensor faces, so every face table is atomic.
- *Lifting.* By the homwise theorem (Gray relative-coherence r3 prompt item 8, from r2 Parts II–III, X, XIII, XV), η_G ∈ W_O. So ELid and FULL hold on G in every dimension, and H_G → F_G has prescribed-boundary lifting at every rank.

**Answer to the question left in the earlier draft.** R3.3 does need lifting on all of G, not only on one slot's panel. A product flag that moves two slots in *different* homs, say x ∈ hom(a₀, a₁) and y ∈ hom(a₁, a₂), needs its strict tag in νK₁ ⊗ νK₂, not in either factor. The strict tag also changes. In CaTT, R3.3 evaluates the head's strict cell on the panel maps of the projected lists, using strict interchange at cuts below r. Across an object there is no strict interchange, and the two lists α : [n] → [p], β : [n] → [q] do not give a map into O_p ⊗ O_q by pairing. Use the Alexander–Whitney map instead. It is the chain map C(Δⁿ) → C(Δᵖ) ⊗ C(Δ^q), [0..n] ↦ Σ_k α[0..k] ⊗ β[k..n], which is augmentation-preserving and positive, so Steiner's functor turns it into a strict map Oₙ → O_p ⊗ O_q. It is natural in ordered face inclusions, which gives face compatibility. Its vertices are the pairs (α(k), β(k)). Inside one hom keep R3.3's cartesian evaluation, then compose the hom blocks by the Gray composition functor. Any strict tag with these vertices and faces will do, since R3.3 only lifts it at prescribed boundary. The choice of AW over its reverse is a convention. [argued; not checked]

The remaining dependency of step (b) is therefore the homwise theorem. That theorem is argument level, and its replaced point 2 "should be written out once in house" (its independent check).

### 3.4 The 25-variable context is not a counterexample to raw-parallel conservativity

Let Γ be the refuting context of the Gray relative-coherence r3 answer. ELid₆ fails there: two parallel 6-terms t, u with ⟦t⟧ = ⟦u⟧ in 𝔉(Γ) have no 7-term t → u. This refutes conservativity of ≡_𝔉 at Γ (Theorem 2 of `strict-surface-two-tier.md`). It refutes raw-parallel conservativity of ≈ʳ_{A,U,I⁺} only if t ≈ʳ u, and Lemma 1 gives only the converse inclusion. The evidence is against t ≈ʳ u. [argued, not a proof]

- *The plain analogue.* The failure at Γ is transferred, with its degree raised twice, from the ordinary middle-wire presentation M of that answer's (4). M has ELid₄ failing over plain CaTT, yet raw ≈ʳ_{A,U,I} is conservative over plain CaTT at every finite context (r2 prompt item 7, the round-3 rank theorem). So the two middle-wire 4-terms are not ≈ʳ-related over CaTT. ELid failure of the ambient context is exactly what the rank method avoids: it lifts only on the local targets (rows, boxes, the G of §3.2), never on the context.
- *The Gray version.* The same holds for this note's adaptation. Steps (a)–(c) lift only on rows and boxes (one hom), and on wedges G of suspended strong Steiner computads (§3.2). Γ enters only through substitution. If the adaptation is right, ≈ʳ_{A,U,I⁺} is conservative at Γ, and t, u are not ≈ʳ-related.
- **[Settled 2026-12-22 by direct computation, review §6: t and u are not ≈ʳ-related.** The third bullet below is wrong in one respect: both exchange tiles, which move cells past J, do collapse. What survives is the comparison along the perimeter squares.**]**
- *What would make Γ a counterexample.* A raw ≈ʳ derivation from t to u would have to identify the two diagonal exchanges. These differ by a winding of the middle wire J = (ξ ∗₁ I) ∗₁ ζ. I is a directed interchanger, an I₀ instance that ≈ʳ_{A,U,I⁺} never inverts or contracts (J ≠ 1 in 𝔉, and ≈ʳ ⊆ ≡_𝔉). Laws A, U and I⁺ may rebracket J or move whiskers through it at cuts ≥ 1, but they keep its 𝔉-image. A direct check would enumerate the ≈ʳ class of t through degree 6. That is a finite but large computation, which is not done.

### 3.3 Where this leaves Q1

**[Superseded by §0.]** If steps (b) and (c) hold, R3.4 and R3.5 carry over with the whiskers as opaque heads. The result would be: ≈ʳ_{A,U,I⁺} is conservative over two-tier L in every finite context and degree. The gap the earlier draft located in §3.2 is closed modulo the homwise strong Steiner theorem: every target G is a wedge of suspended strong Steiner computads. The new ingredient over CaTT is the Alexander–Whitney strict tag for flags that move slots in different homs.

## 4. Remaining steps

| Step | Status | Owner |
|---|---|---|
| (a) equal-rank reduction, D̃^G | Proposition 2.2′ argued and finitely tested (review §2) | checked twice (review; second reading) |
| rank step R3.4–R3.5 with the changed templates | construction level (review §3) | checked twice (review; second reading) |
| (b) face realizations | correct, not used | — |
| (c) tree lifting at converted faces | holds, argument level (review §5) | done |
| 25-variable context | not a counterexample, by computation (review §6) | done |
| Agda: the identity-whisker equation (standard 9) | **done 2026-12-22** for the defect and repair on the counterexample row: `CaTTExp.Surface.IdWhiskerDist` (`--safe`, no postulates; raw-parallel, equal in a sound {A, U} model with an explicit derivation, not derivable in D^G, derivable in D̃^G, D̃^G does not impose distribution under a non-identity whisker). Kernel side: `tools/researcher-checks/raw-inner-interchange-2026-12-22/idwhisker.ktt` (both sides typed at the same literal type; the coherence-case cells between them are accepted). Prop. 2.2′ in general and the mirror case are not formalized. Independent honesty review passed 2026-12-22 (PR 1233) | this thread |
