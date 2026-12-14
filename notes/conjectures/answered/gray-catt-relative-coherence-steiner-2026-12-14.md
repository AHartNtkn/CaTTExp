# Relative coherence and fullness for Gray CaTT beyond pasting contexts

*A self-contained problem. It assumes familiarity with the type theory CaTT, strict ω-categories, Steiner's augmented directed complexes and strict Gray-enriched categories. Everything under "What is known" is proved and is not re-asked.*

**What we are asking for.** For CaTT, two parallel terms with the same image in the free strict ω-category are connected by a term in every finite context presenting a strong Steiner complex, and the contexts where this holds in all dimensions are exactly the homotopical ones. For the Gray variant of CaTT (interchange across objects is a directed cell), the analogous statements are known only on pasting contexts. We ask for the general theorem: in which finite contexts do relative coherence and fullness hold for the Gray variant, against the free strict Gray-enriched category, in every dimension? A characterization, or a sufficient condition that covers every context with a loop-free presentation, is what we want.

## 1. Setting

**CaTT** (Finster–Mimram, LICS 2017, arXiv 1706.02866). Contexts are finite lists of variables with types; types are ⋆ or t →_A u. Terms are variables or coh_{P, B}[σ], with P a pasting context (Finster–Mimram's ⊢ps judgment; equivalently a finite globular pasting diagram), B an arrow type over P and σ a substitution into P. A context is a finite computad. Every term t has a strict image π(t) in the free strict ω-category F(Δ) on the context. CaTT's side condition: coh_{P, t →_A u} is allowed if Var(t : A) = Var(u : A) = Var(P) (coherence case), or Var(t : A) = Var(∂⁻P) and Var(u : A) = Var(∂⁺P) (operation case).

**The Gray variant L.** Same syntax. Every pasting context decomposes as a wedge of suspensions P = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ. Let λ be Steiner's chain-complex functor, ⊗ the tensor product of augmented directed complexes and ν Steiner's ω-category functor (R. Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), arXiv math/0403237). Let 𝔉(P) be the free strict Gray-enriched category on P: objects a₀, …, aₙ and homs 𝔉(P)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ) for i < j, composition by the isomorphism of tensors. A Steiner basis element θᵢ₊₁ ⊗ … ⊗ θⱼ is *mixed* if at least two factors have positive dimension. L's side condition: coh_{P, t → u} is allowed if ⟦t⟧ = ⟦u⟧ in 𝔉(P) and t, u use every variable of P (coherence case), or if ⟦t⟧, ⟦u⟧ are the source and target of the total cell τ_P of 𝔉(P) (operation case). On ΣD¹ ∨ ΣD¹, with α : f ⇒ f′ and β : g ⇒ g′ in consecutive homs, the operation case gives one directed interchanger (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β) and not its reverse. On a single hom L is CaTT.

**Free models of arbitrary contexts.** For any finite context Δ let 𝔉(Δ) be the free strict Gray-enriched category (enrichment in strict ω-categories with the Ara–Maltsiniotis Gray tensor) on the computad Δ: a variable x : t →_A u is a generator whose source and target are the images of t and u. Every L-term over Δ has an image ⟦t⟧ ∈ 𝔉(Δ), by sending a coherence to its cell in 𝔉(P), transported along σ. There is a quotient map 𝔉(Δ) → F(Δ) to the free strict ω-category.

**The two properties.** For a finite context Δ:
- **EL(Δ):** for all parallel L-terms t, u over Δ with ⟦t⟧ = ⟦u⟧ in 𝔉(Δ), there is an L-term of type t → u over Δ.
- **FULL(Δ):** for every type t → u over Δ and every cell c : ⟦t⟧ → ⟦u⟧ of 𝔉(Δ), there is an L-term w : t → u with ⟦w⟧ = c.

Write EL_n, FULL_n for the restriction to terms of dimension ≤ n.

## 2. What is known

1. **CaTT, strict images.** For CaTT and F(Δ): relative coherence (the CaTT analogue of EL) holds in every dimension in every finite context whose free strict ω-category is ν(K) for a strong Steiner complex K with basis the variables (unital, strongly loop-free basis in Steiner's sense). Researcher result, constructive, by descent over Campion's subdivision posets (Campion, arXiv 2311.00200, Thm 4.21). In every dimension it holds exactly in the homotopical contexts, those for which the free weak ω-category on Δ agrees with the free strict one (equivalently, the CaTT unit condition η ∈ W). It fails for contexts with loops in dimension 3, for example (x, a : 1_x → 1_x) (Eckmann–Hilton). The relative lifting lemma follows: if relative coherence holds below dimension d, every strict d-cell lifts to a CaTT term of any prescribed parallel boundary with the right strict images.
2. **L on pasting contexts.** EL(P) and FULL(P) hold for every pasting context P in every dimension. One proof shows that free two-tier L-algebras on pasting arities are globular trivial fibrations over 𝔉 (non-constructive). Another, for a variant whose coherence case is "equal 𝔉-image and every variable used", gives EL by one explicit coherence head.
3. **The strict image is not enough in L.** Take the pasting diagram Γ₀ = (w, x, y; g, g′ : w → x; α : g ⇒ g′; f : x → y) and the context Δ₀ of lax cocones over Γ₀ with apex X: the variables of Γ₀, X, legs q_v : v → X, and cells q_h : q_s ⇒ h ; q_t for each arrow h : s → t and q_α : q_g ; (α ▷ q_x) ⇛ q_g′ (Δ₀ presents the Ara–Maltsiniotis join Γ₀ ⋆ D⁰, which is strong Steiner). Then (α ▷ q_x) ; (g′ ◁ q_f) and (g ◁ q_f) ; (α ▷ (f ; q_y)) are parallel with equal images in F(Δ₀), but not in 𝔉(Δ₀): they differ by one mixed interchanger, which L has in one direction only. So EL against strict images fails in Δ₀, and 𝔉 is the right invariant.
4. **Invertibility.** At 𝔉 a cell is invertible (after formally inverting marked generators) iff every basis tensor of its top row has a marked positive-dimensional factor. In particular any L-term whose 𝔉-image is an identity is invertible in every model, so the terms asked for in EL are automatically invertible.
5. **Closure facts.** Strong Steiner complexes are closed under joins (Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv 1607.00668, Cor. 6.21) and Gray tensors (ibid. Prop. A.3, after Steiner 2004, Ex. 3.10). The Gray tensor of contexts M ⊗ Dⁿ exists as a CaTT context for every strong Steiner M, with boundary templates built by the relative lifting lemma.

## 3. Questions

**Q1 (main).** Characterize the finite contexts Δ for which EL(Δ) and FULL(Δ) hold for L in every dimension. In particular: is there a Gray analogue of the homotopicality criterion of item 1 (EL in all dimensions ⟺ the free weak lax (oriented (∞,ω)) structure on Δ agrees with 𝔉(Δ)), and does it hold for every finite context with a loop-free presentation, meaning one whose strict quotient F(Δ) is ν(K) for a strong Steiner K with basis the variables? If that sufficient condition is false, give a counterexample and the correct loop-freeness condition on the Gray presentation 𝔉(Δ) itself. A proof in every dimension, or the least dimension and a context where it fails, is what is wanted.

**Q2.** Is FULL(Δ) a consequence of EL below the relevant dimension together with a Gray version of Steiner's atomic generation, as in the CaTT relative lifting lemma? State exactly what generation statement for 𝔉(Δ) is needed.

**Q3 (fallback, only if Q1 resists in general).** EL and FULL for the following family, in every dimension: Δ a lax cocone context over a pasting diagram Γ (variables of Γ, an apex X, legs and cocone cells as in item 3 for every variable of Γ), and its relative Gray cylinders, in which each leg and cocone cell t is replaced by the generators t ⊗ c for the cells c of the n-globe Dⁿ, with Leibniz boundaries ∂^ε(t ⊗ c) = ∂^ε t ⊗ c ∪ t ⊗ ∂^{(−1)^{dim t} ε} c, while the variables of Γ and X stay untensored.

## 4. What counts as a solution

A proof (or disproof) of Q1 in every dimension, with the sufficient condition stated in terms a type checker can test. For Q3, a proof for the whole family, for every Γ and every n. Constructive connecting terms are preferred but not required.

## 5. Literature (searched 2026-12-14)

- Finster–Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv 1706.02866.
- Benjamin–Markakis–Sarti, *CaTT contexts are finite computads*, arXiv 2405.00398; Benjamin–Markakis, arXiv 2406.12127 (invertibility in CaTT).
- Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), arXiv math/0403237.
- Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv 1607.00668 (joins, Gray tensor, App. A).
- Campion, *An (∞,n)-categorical pasting theorem*, arXiv 2311.00200; *The Gray tensor product of (∞,n)-categories*, arXiv 2311.00205.
- Chanavat, *A strengthened (∞,n)-categorical pasting theorem*, arXiv 2603.22242.
- Mikhail, *A type-theoretic definition of lax (∞,∞)-limits*, arXiv 2412.13310.

No published result was found that states relative coherence or fullness for a Gray (lax-interchange) CaTT outside pasting contexts.

# Researcher Response 1

## Relative Gray coherence: globular fullness and a comparison theorem for contexts with one cut

**Status: partial resolution. Q1 and the full EL assertion in Q3 are not proved or disproved here.**

This document addresses `gray-catt-relative-coherence-steiner.md`. It retains the supplied pasting-context results, the supplied CaTT theorem, and the stated invertible-witness premise as hypotheses. This revision proves relative fullness in every dimension for every finite globular context. It then proves a substitution-preserving CaTT-to-L interpretation for contexts obtained from a fixed directed graph by adding generators across one directed cut. This establishes EL and FULL for every relative cylinder over a one-dimensional Γ, and for every uncylindred cocone whose higher-dimensional original generators are confined to Γ's final suspension. In particular it covers every Γ=ΣΘ at n=0, with no dimension bound on Θ.

The revision also proves that the strict quotients of all canonical relative cocone cylinders are strong Steiner, gives their complete atom tables, and proves that nontrivial cocones cannot be reduced to the globular theorem by a strict retract or a discrete Conduché map. The comparison for genuinely mixed computadic contexts remains unproved. The examples Γ=ΣD¹∨ΣD⁰ at n=0 and Γ=ΣD¹ at n=1 are among the remaining cases.

For the proved cut families, the result includes a terminating construction of actual L attaching terms. It can retain already constructed based subcontexts and produce a family of cylinders whose globe face inclusions preserve written types exactly.

## Results by question

| Question | Result | Limit |
|---|---|---|
| Q1: characterize all contexts with EL and FULL | **New all-dimensional theorems:** FULL and identity-image EL hold on finite globular contexts, and on strong-Steiner computads obtained from a fixed graph by adding generators across one directed cut. The latter permits composite attaching boundaries. An explicit 17-variable context shows that a strong Steiner strict quotient need not give Steiner Gray homs. | These are finite sufficient tests. The general strong-Steiner sufficient condition is neither proved nor refuted. |
| Q2: generation and relative lifting | **Resolved under the stated premises.** Every free strict Gray-enriched category is generated by context variables, identities, hom compositions, and universal tensor cells. Identity-image EL below dimension d implies prescribed-boundary FULL in dimension d. The input's stated invertible-witness premise upgrades EL to identity-image EL. | If that additional invertible-witness assertion were omitted, the bare definition of EL would need an upgrade. This is a distinction between hypotheses, not an extra open obligation under the supplied premises. |
| Q3: cocones and relative cylinders | **EL and FULL in all output dimensions:** every one-dimensional Γ with every n; every Γ=ΣΘ at n=0; and n=0 when all higher original generators lie in the final suspension. Actual L contexts and compatible cylinder-face inclusions can be constructed for these families. For the whole family, all canonical Gray homs and all strict quotients have explicit strong Steiner bases. | The remaining cases have composable positive-dimensional hom cells. Comparing arbitrary L-terms with expressions in the hom bases while preserving exact weak boundaries remains unproved. |

The new globular theorem is in Part IV, and the comparison across one directed cut is in Part VII. Parts V–VI and VIII give the structural cocone results and the obstruction to a globular reduction. Complete verification programs and outputs accompany this document. They check finite chain calculations, complete atom tables, and a finite rewrite argument; they do not implement L or decide EL.

## Conventions and source use

Dimensions of L-terms are **global** dimensions. A positive-dimensional global cell with fixed endpoints has hom dimension one less. The notation `ELid_k` below refers to terms of exactly dimension k. Applying the theorem in each degree gives the through-dimension formulation of FULL in the request.

In diagrams and formulas, `;` composes from left to right. Whiskering and identities are chosen once with fixed syntactic brackets. Where semantic equations are written, they hold in the strict Gray model. They are not asserted as definitional equalities of L-terms.

References [S], [AM], [AGOR], [C], [C⊗], [Ch], [M], and [GH1–3] are listed in Part X. Part IV gives the exact additional primary-source statements used in its proof. New claims have proofs below; the finite examples and sign calculations also have executable certificates. No bounded calculation substitutes for an all-dimensional proof.

## Part I. Generation and prescribed-boundary lifting

This note proves the generation and relative-lifting statements needed for Q2, under the pasting-context results stated in the attachment. It distinguishes existence of an arbitrary connecting term from existence of a term whose image is the specified identity.

### 1. The strengthened equality-lifting property

Write `ELid_k(Δ)` for the following property: whenever parallel terms `s,t` have dimension `k` and equal Gray images, a term `e:s→t` exists with `⟦e⟧ = 1_{⟦s⟧}`. The dimension of `e` is `k+1`.

`FULL_{k+1}` implies `ELid_k`, by applying fullness to the identity cell. `ELid_k` implies existential EL for terms of exactly dimension k; assuming it in every degree at most k gives the attachment’s through-dimension property `EL_k`.

The reverse implication does not follow from the definitions alone. For example, in `(x:⋆, f:x→x)`, the term `f` has the boundary requested by EL for `x,x`, but its image is a nonidentity loop. This example does not refute the existence of an identity-image witness, since `id_x` supplies one. It refutes the inference that an arbitrary EL witness automatically has identity image.

Two sufficient hypotheses to upgrade EL to ELid are:

1. every relevant semantic endomorphism is an identity; or
2. the EL witness can be chosen invertible, and the unmarked target has no nonidentity invertible cells.

The attachment declares all of §2(4) known, including its final assertion that the requested EL witnesses are invertible. Taking that assertion as a premise supplies hypothesis 2, together with the stated invertibility criterion for the unmarked target. **Under the attachment's full stated premises, EL below dimension d therefore implies FULL in dimension d. This resolves Q2.** The distinction above specifies the hypothesis used: the identity-image-implies-invertibility implication alone would not supply the converse upgrade.

### 2. Generation in arbitrary Gray tensors

Let `A,B` be strict ω-categories. For `x∈A_p` and `y∈B_q`, define

`g_{p,q}(x,y) ∈ (A⊗B)_{p+q}`

by applying the tensor of the classifying maps `D^p→A` and `D^q→B` to the top tensor atom of `D^p⊗D^q`. Here dimensions are hom dimensions, before the global suspension.

**Tensor generation theorem.** `A⊗B` is generated under strict compositions and identities by the cells `g_{p,q}(x,y)`.

**Proof.** By Steiner's Theorem 7.1, express `A` and `B` as small colimits of strict ω-categories with strongly loop-free atomic bases. The Gray tensor preserves colimits separately (Theorem 7.3), so `A⊗B` is the corresponding colimit of their pairwise tensors. Each such tensor has the tensor basis of Example 3.10 and is composition-generated by its atoms (Theorems 5.6 and 6.1). Each atom is the image of the top atom of `D^p⊗D^q` under the classifying maps of its two factor atoms. This last identity follows directly from Example 3.10's formula

`⟨a⊗b⟩_n^ε = Σ_{i=0}^n ⟨a⟩_i^ε ⊗ ⟨b⟩_{n-i}^{(-1)^i ε}`.

Let `S⊆A⊗B` be the strict sub-ω-category generated by all the stated cells. Every map from a tensor in the colimit diagram factors through `S`, by atomic generation. These factorizations form a cocone because inclusion of `S` is injective. The colimit property gives `r:A⊗B→S` whose composite with inclusion is the identity. Thus `S=A⊗B`. ∎

This theorem requires no loop-freeness of `A` or `B`. Strong Steiner categories are used as a generating collection in the proof.

### 3. Generation of the free Gray-enriched category

Let `C=𝔉(Δ)`. For composable global cells `x` of dimension `m≥1` and `y` of dimension `n≥1`, put

`G_{m,n}(x,y) = μ(g_{m-1,n-1}(x,y))`.

Its global dimension is `m+n-1`. In particular:

- `m=n=1` gives composition of arrows;
- `m=1` or `n=1` gives whiskering;
- `m,n≥2` gives a mixed Gray cell, with both inputs strictly lower-dimensional than the output.

**Free-model generation theorem.** Every cell of `C` has a finite expression formed from the context generators using identities, compositions within a hom, and the operations `G_{m,n}`.

**Proof.** Take the same object set as `C`, and close the context generators and enriched units under strict hom identities and compositions, and under all `G_{m,n}`. The tensor generation theorem shows that the resulting hom subcategories are closed under enriched composition: its restriction to their Gray tensor factors through the generated hom subcategory. They therefore define a Gray-enriched subcategory `S⊆C`. The prescribed boundaries of the context generators lie in `S`: induct on generator dimension, using the fact that an arity interpretation is a composite of tensor atoms and hom compositions. Freeness of `C` gives a Gray-enriched map `C→S` that fixes every context generator. Composing with inclusion gives an endomorphism of `C` fixing the full generating computad, hence the identity. Therefore `S=C`. ∎

Use finite typed expression trees with constructors

\[
e ::= \operatorname{Gen}(x)
\mid \operatorname{Identity}(e)
\mid \operatorname{HomCompose}(k,e,e)
\mid \operatorname{GrayCompose}(e,e).
\]

The typing conditions are: `HomCompose k e f` has same-dimensional operands with equal `k`-faces and `1≤k<dimension e`; `GrayCompose e f` has positive-dimensional operands with matching global objects and output dimension `dimension e + dimension f - 1`. The expression rank is its number of constructor nodes.

To make closure under faces explicit, induct on generator dimension and on the syntax of each declared boundary. In a coherence head the full-support condition, and in an operation head the dimension of the total tensor cell, ensure that no arity variable has dimension greater than the result. Every substituted boundary variable therefore has a lower-dimensional interpretation already generated by the stated constructors. Faces do not require an extra generation operation: faces of a context generator are its declared lower-dimensional terms; faces of hom compositions obey the strict globular composition formulas; faces of a universal tensor atom are compositions of lower-dimensional tensor atoms. Thus expressions can be chosen dimension-monotone: every input has dimension at most the output. In the lifting induction, same-dimensional inputs have strictly smaller expression rank. Mixed Gray composition has strictly lower-dimensional inputs.

The arities needed by these constructors are precisely:

- globes for identities;
- suspended globular pasting diagrams for compositions within a hom;
- `ΣD^{m-1} ∨ ΣD^{n-1}` for `G_{m,n}`.

These are pasting contexts from the attachment. No assertion that an arbitrary cell is already the image of a term is used in the generation theorem.

### 4. Exact boundary repair

Assume `ELid_k(Δ)` for `1≤k<d`. Let `v` be a `d`-term with image `c`, and let `t,u` be parallel `(d−1)`-terms with images equal to the source and target of `c`.

Write `∂_k^ε(v)` for the `k`-dimensional globular face of `v`. Set `b_{d-1}^−=t` and `b_{d-1}^+=u`. For `k<d−1`, set `b_k^ε=∂_k^ε(t)=∂_k^ε(u)`; the equality is syntactic because `t,u` are parallel.

The `0`-faces already agree: objects in the free model are exactly the object variables, so semantic equality of object terms is syntactic equality.

Proceed for `k=1,…,d−1`. Inductively, all faces of dimension below `k` have been repaired. Hence `b_k^−` and `∂_k^−(v)` are parallel, as are `∂_k^+(v)` and `b_k^+`. Apply `ELid_k` to obtain

`a_k : b_k^− → ∂_k^−(v)` and `z_k : ∂_k^+(v) → b_k^+`,

both with identity image. Replace `v` by

`1^{d-k-1}(a_k) ⋆_k v ⋆_k 1^{d-k-1}(z_k)`.

Here `1^r` means `r` iterated identity extensions. The operation `⋆_k` is the ordinary CaTT composition whose arity is two d-globes glued at their k-face; its k-source is the first operand’s k-source and its k-target is the second operand’s k-target. Since `k≥1`, this is a composition within a single hom, where the attachment assumes L is CaTT. The generic composition arity makes the new `k`-source and `k`-target exactly `b_k^−,b_k^+`, while preserving all lower faces. Its semantic image is still `c`, because the inserted cells map to the units for semantic `k`-composition.

After the final step, the term has type `t→u` and image `c`. For `d=1` there are no repair steps.

### 5. Relative lifting theorem

**Theorem.** In the setting of the attachment, if `ELid_k(Δ)` holds for all `k<d`, then every semantic `d`-cell with any prescribed syntactic parallel boundary admits a term lift with exactly that image. Thus `FULL_d(Δ)` holds.

**Proof.** Induct on dimension, and within one dimension induct on the finite expression rank from §3. A generator already has a raw term, and §4 repairs its boundary. For an operation expression, use the corresponding pasting arity `P`. Lift its semantic substitution variable by variable in context order. A lower-dimensional variable is lifted using the dimension induction hypothesis. A variable in the output dimension is lifted using the expression-rank induction hypothesis, because its supplied semantic cell is a proper input expression. Each step uses the prescribed-boundary version of the induction hypothesis, so the next assignment is an actual well-typed substitution. The known pasting-context operation supplies a term after this substitution. It has the required image; §4 repairs its resulting boundary. Identity expressions can equivalently be handled directly using `ELid_{d−1}`. Every induction decreases either dimension or expression rank. ∎

Consequently,

`(∀k. ELid_k(Δ)) ⇔ (∀d. FULL_d(Δ))`.

Under either upgrading hypothesis in §1, ordinary EL may replace ELid. In particular this replacement is justified by the attachment's full stated invertibility premise. The generation part is automatic for free Gray-enriched categories. Q2 is thus affirmative under the supplied premises; establishing EL for the contexts in Q1 or the remaining cases of Q3 is the separate unresolved task.

### 6. Precise categorical criterion

Let `π:T_L(Δ)→U𝔉(Δ)` be the globular map from the set of L-terms to the underlying globular set of the free model. Object surjectivity is automatic. Fullness in every positive dimension is exactly the right lifting property of `π` against every boundary inclusion `∂D^d↪D^d` of globular sets. Therefore it is exactly the assertion that this underlying globular map is a trivial fibration in the usual globular lifting sense.

Calling this the desired weak-lax homotopicality criterion requires a specified weak-lax homotopy theory and a proof relating its weak equivalences to this globular lifting property. The RLP reformulation alone does not supply a finite decision procedure or the strong-Steiner sufficient condition.

The external inputs to the generation proof are [S, Example 3.10 and Theorems 5.6, 6.1, 7.1, 7.3]; [AM, Proposition A.8] also states the compatibility of tensor atoms with globe classifying maps. The proof of boundary repair is internal to the supplied L rules and its single-hom CaTT fragment.

## Part II. A strong strict quotient need not give Steiner Gray homs

This proposition refutes one possible proof strategy for the attached problem.
It is **not** a counterexample to EL or FULL.

### 1. The finite L-context

Use three objects `x,y,z` and six 1-generators

\[
 f,g:x\to z,\qquad u,u':x\to y,\qquad v,v':y\to z.
\]

Add five 2-generators

\[
 \xi:f\Rightarrow uv,\quad \alpha:u\Rightarrow u',\quad
 \beta:v\Rightarrow v',\quad \zeta:u'v'\Rightarrow g,\quad
 \delta:f\Rightarrow g.
\]

Choose brackets consistently and define

\[
\begin{aligned}
 S_0&=\xi;\big((u\triangleleft\beta);(\alpha\triangleright v')\big);\zeta,\\
 S_1&=\xi;\big((\alpha\triangleright v);(u'\triangleleft\beta)\big);\zeta.
\end{aligned}
\]

Both have type `f⇒g`. The directed interchanger of the problem, whiskered
by `ξ` and `ζ` within the hom, gives a 3-term

\[
 J:S_0\Rrightarrow S_1.
\]

Add two 3-generators and one 4-generator:

\[
 a,b:S_1\Rrightarrow\delta,\qquad
 c:(J;a)\Rrightarrow(J;b).
\]

The displayed composites are legal single-hom operations in L. Their exact
syntactic bracketing can be fixed once and then used in the declarations.

### 2. Its strict quotient is strong Steiner

The strict quotient sends `J` to an identity, and sends `S₀,S₁` to the same
2-cell `S`. Its chain differential is

\[
\begin{aligned}
d f=d g&=z-x,&d u=d u'&=y-x,&d v=d v'&=z-y,\\
d\xi&=u+v-f,&d\alpha&=u'-u,&d\beta&=v'-v,\\
d\zeta&=g-u'-v',&d\delta&=g-f,\\
d a=d b&=\delta-\xi-\alpha-\beta-\zeta,&d c&=b-a.
\end{aligned}
\]

Give each object augmentation one. Direct calculation gives `d²=0`, and
the iterated positive and negative boundaries of each basis vector have
augmentation one. Every required negative-incidence/positive-incidence
inequality is respected by the total order

\[
x<f<\xi<u<\alpha<u'<y<v<\beta<v'<\zeta<a<c<b<\delta<g<z.
\]

Thus this is a strong Steiner complex K. Every declared variable has the
strict boundary of its corresponding Steiner atom: the 2-dimensional
source of `a,b` is precisely `S`, while the 3-boundaries of `c` are `a,b`.
Consequently the free strict category of this context is `νK`, with its
basis identified with the variables. This uses Steiner's atomic generation
theorem, not merely equality of chain differentials.

### 3. Its Gray hom is not a Steiner category

Let `H=𝔉(Δ)(x,z)`. Its six 0-generators are the six 1-paths

\[
 F=f,\quad G=g,\quad UV=uv,\quad U'V=u'v,\quad UV'=uv',\quad U'V'=u'v'.
\]

Its seven 1-generators are `Ξ,Ζ,Δ`, and

\[
 A_0=\alpha\triangleright v,\quad A_1=\alpha\triangleright v',\quad
 B_0=u\triangleleft\beta,\quad B_1=u'\triangleleft\beta.
\]

Their endpoints are those determined by the displayed paths. In degree two
the only generators are

\[
 I:B_0;A_1\Rightarrow A_0;B_1,\qquad
 A,B:\Xi;A_0;B_1;\mathsf Z\Rightarrow\mathsf\Delta.
\]

Here `I` is the mixed tensor generator, `A,B` are the declared global
3-generators, and `𝖹` denotes the hom 1-generator corresponding to `ζ`.
The only degree-three generator is

\[
 C:J;A\Rightarrow J;B,
\]

where `J` is `I` whiskered by `Ξ` and `𝖹`. No additional mixed generators
arise: the only two positive-dimensional hom generators on consecutive
object intervals are `α` and `β`. All remaining global generators of dimension at least two run from `x` to `z`, and there are no nonidentity arrows
into `x` or out of `z`. Hence H is the free strict ω-category on this
displayed finite polygraph.

In its chain complex,

\[
 dI=A_0+B_1-B_0-A_1,\quad
 dA=dB=\mathsf\Delta-\Xi-A_0-B_1-\mathsf Z,\quad dC=B-A.
\]

The actual globular table of `C`, under the unit `H→νλH`, is

\[
\begin{array}{c|c|c}
\text{degree}&\text{negative row}&\text{positive row}\\\hline
0&F&G\\
1&\Xi+B_0+A_1+\mathsf Z&\mathsf\Delta\\
2&I+A&I+B\\
3&C&C.
\end{array}
\]

The Steiner atom of its degree-three basis vector is instead

\[
\begin{array}{c|c|c}
\text{degree}&\text{negative row}&\text{positive row}\\\hline
0&F&G\\
1&\Xi+A_0+B_1+\mathsf Z&\mathsf\Delta\\
2&A&B\\
3&C&C.
\end{array}
\]

Both tables satisfy the chain conditions. Only the first table is the image
of the declared generator. The second table is a cell `A⇒B` in `νλH`.
There is no cell `A⇒B` in H: its only nonidentity 3-generator rewrites the
2-cell path `J;A` to `J;B`, and the parallel-1-cell rewrite graph is exactly

\[
 S_0\mathrel{\xrightarrow{J}}S_1
 \mathrel{\substack{\xrightarrow{A}\\[-2pt]\xrightarrow{B}}}\Delta.
\]

Thus `C` cannot be applied to the path `A`. No other higher generator or
nontrivial whisker yields such a cell. The unit `H→νλH` is not surjective.
For every Steiner category this unit is an isomorphism (Steiner 2004,
Theorem 5.11), so H is not isomorphic to `νL` for **any** Steiner complex L.

An alternative proof avoids enumerating cells. A freely polygraphic
generating set is the unique basis of the ω-category; its atomicity would
require the supports of the two degree-two boundaries of C to be disjoint.
They both include I. See Ara–Gagna–Ozornova–Rovelli, Proposition 1.23,
Definition 1.24, and Propositions 2.4–2.5.

Notice that `λH` itself is strong Steiner. The failure is atomicity of H's
actual generator boundaries, not acyclicity or unitality of the linearized
complex. Any proposed algorithm must verify actual boundaries before using
linearized loop-freeness.

### 4. A finite test for a supplied hom presentation

Given a finite free polygraphic presentation of a strict hom H, including its mixed generators and their actual composite boundaries, the following checks certify that H is strong Steiner:

1. Form its based linear complex λH by taking the difference of the two declared boundaries of every generator.
2. Check unitality and acyclicity of the strong incidence relation on that basis.
3. For every generator b, calculate the complete table of its actual globular faces in λH. Compare that table with the recursively calculated Steiner atom of [b]. Require equality at every row.

All these are finite calculations on the supplied generator and boundary expressions. If they pass, the unit H→νλH sends the composition-generating set bijectively to the atoms, preserving dimensions. Steiner's Theorem 5.7 makes that unit an isomorphism. Conversely, for a strong Steiner hom its unique freely polygraphic basis is atomic, so the checks pass. The example above passes step 2 and fails step 3.

This is a test for the structural property of a supplied hom presentation. It does not claim that every arbitrary Gray computad has a finite hom presentation, or that the checked structural property alone proves EL for L.

### 5. Scope

This proves

\[
 F(\Delta)\text{ strong Steiner}\centernot\Longrightarrow
 \mathfrak F(\Delta)(x,z)\text{ strong Steiner}.
\]

It does not prove failure of EL or FULL. The hom polygraph above is
positive, and common whiskers alone do not prove a failure of weak/strict
coherence. No assertion about a counterexample to the question's actual
sufficient condition follows from this construction.

The invariant used to exclude every alternative Steiner presentation is [S, Theorem 5.11]. The independent argument using uniqueness and atomicity of the basis uses [AGOR, Proposition 1.23, Definition 1.24, and Propositions 2.4–2.5]. The accompanying `verify_obstruction.py` checks the displayed complexes and the exhaustive finite rewrite argument.

## Part III. Canonical cocone and cylinder homs

This part proves a structural statement about a canonical strict Gray presentation of the cocone and relative-cylinder family. It does **not** prove the requested relative coherence for arbitrary L-terms. To identify this presentation with a specified L-context, its declared boundary terms must evaluate to the canonical faces below. For cylinders this condition includes the mixed corrections in Section 5; it does not follow from the differential in the strict quotient alone.

### 1. Conventions

Write the pasting context as

\[
\Gamma=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_m,
\]

with consecutive vertices \(a_0,\ldots,a_m\), and put \(T_i=\lambda F(\Theta_i)\). Each \(T_i\) is a finite strong Steiner complex. A basis vector \(\theta\in(T_i)_r\) names a variable of global dimension \(r+1\) in \(\Gamma\).

For a based augmented directed complex \(T\), let \(T^\circ\) have the same basis, positive monoids and augmentation, with differential \(-d\) in every positive degree. Its strong incidence order is the reverse of the order of \(T\), and its basis is unital whenever that of \(T\) is unital.

Define

\[
C(T)=(T^\circ\star D^0)^\circ.
\]

Its basis is the disjoint union of the basis of \(T\), a new degree-zero vector \(q\), and vectors \(q_\theta\) of degree \(|\theta|+1\). Its differential is

\[
dq_\theta=
\begin{cases}
\theta-q,&|\theta|=0,\\
q_{d\theta}+(-1)^{|\theta|}\theta,&|\theta|>0.
\end{cases}
\]

The notation \(q_{d\theta}\) means the linear extension of \(\theta\mapsto q_\theta\). Thus, when \(T=D^1\) with \(d\alpha=g-f\), this is the triangle with

\[
q_f:q\to f,\quad q_g:q\to g,\quad
q_\alpha:q_f;\alpha\Longrightarrow q_g.
\]

The sign agrees with the orientation in the attached problem.

### 2. A strong Steiner gluing lemma

Let \(T,H\) be finite strong Steiner complexes and let \(h\in H_0\) be a basis vector. Form the based pushout

\[
J(T,H,h)=C(T)\amalg_T(T\otimes H),
\]

where the second map is \(\theta\mapsto\theta\otimes h\).

**Lemma.** \(J(T,H,h)\) is finite strong Steiner. The maps from both factors are injective on bases. The new apex is a distinguished degree-zero basis vector.

**Proof.** Its basis consists of all \(\theta\otimes z\), with \(z\in B_H\), together with \(q\) and \(q_\theta\). Identifying \(\theta\in C(T)\) with \(\theta\otimes h\) identifies no two distinct basis vectors from either factor. Each basis vector therefore has exactly its former differential and iterated positive and negative boundaries, read through an injective map on bases. Unitality follows.

To prove strong loop-freeness, project \(\theta\otimes z\) and \(q_\theta\) to \(\theta\), and project \(q\) to a new least element \(\bot\), in the ordered set \(\{\bot\}\sqcup B_T\). Every strong incidence edge either projects to a strict inequality or has equal projections. A directed cycle must have constant projection. The fibre over \(\theta\) consists of the tensor vectors \(\theta\otimes z\), ordered as \(H\) if \(|\theta|\) is even and as its reverse if \(|\theta|\) is odd, together with the single vector \(q_\theta\). The latter is connected to the former only through \(\theta\otimes h\): the direction is \(q_\theta<\theta\otimes h\) if \(|\theta|\) is even and \(\theta\otimes h<q_\theta\) if it is odd. Adding a single such vertex and edge cannot create a directed cycle. The fibre over \(\bot\) is a singleton. ∎

The pushout diagram is a separated diagram of based complexes, and its colimit has just been proved strong Steiner. Ara–Maltsiniotis Proposition 3.15 therefore implies that \(\nu\) carries this pushout to the corresponding pushout of strict omega-categories.

### 3. Gray homs of the cocone

Set \(H_m=D^0\), with distinguished basis vector \(q_m\), and define, from right to left,

\[
H_i=C(T_{i+1})\amalg_{T_{i+1}}(T_{i+1}\otimes H_{i+1}),
\qquad 0\le i<m,
\]

where the attachment uses \(q_{i+1}\), and let \(q_i\) denote the new apex.

Then the free strict Gray-enriched cocone has

\[
\mathfrak F(\Delta)(a_i,a_j)
=\nu(T_{i+1}\otimes\cdots\otimes T_j),\qquad i<j,
\]

\[
\mathfrak F(\Delta)(a_i,X)=\nu H_i.
\]

Identity homs are the Gray unit; other reverse homs are empty. Every displayed nonempty hom has a finite strong Steiner basis.

#### Universal-property argument

In a strict Gray-enriched target \(E\), maps of the original pasting computad amount to strict functors \(\nu T_i\to E(a_{i-1},a_i)\). A choice of the leg at \(a_i\) is a degree-zero cell \(q_i\in E(a_i,X)\). The additional cocone variables in the slice \(\Sigma\Theta_{i+1}\) amount to a map

\[
\nu C(T_{i+1})\longrightarrow E(a_i,X)
\]

whose restriction to \(\nu T_{i+1}\) is composition with the leg \(q_{i+1}\). Given the already constructed map \(\nu H_{i+1}\to E(a_{i+1},X)\), Gray composition supplies

\[
\nu(T_{i+1}\otimes H_{i+1})\to E(a_i,X).
\]

The two maps agree on \(\nu T_{i+1}\). The pushout property gives exactly one map \(\nu H_i\to E(a_i,X)\). This right-to-left construction is reversible and introduces precisely the listed cocone generators with their atomic boundaries. It proves the free enriched universal property for this canonical boundary convention.

### 4. Canonical relative cylinders

Put \(D=(\lambda D^n)^\circ\). The homwise relative cylinder has

\[
\mathfrak F(\Delta_n)(a_i,X)=\nu(H_i\otimes D),
\]

while all homs between the \(a_i\)'s stay unchanged. Composition is induced by associativity of the Gray tensor. Its distinguished leg family is the basis inclusion \(D\to H_i\otimes D\), \(c\mapsto q_i\otimes c\).

Equivalently, define

\[
H_m^{(n)}=D,
\]

\[
H_i^{(n)}=
(C(T_{i+1})\otimes D)
\amalg_{T_{i+1}\otimes D}
(T_{i+1}\otimes H_{i+1}^{(n)}).
\]

Tensor product commutes with these based pushouts, so induction gives
\(H_i^{(n)}\cong H_i\otimes D\).
Tensor closure proves that all these hom complexes are strong Steiner in every \(n\).

The total dual is required by the global-to-hom dimension shift. If a global cocone variable \(t\) has degree \(r+1\), its local hom degree is \(r\). The global right-tensor rule uses \((-1)^{r+1}\); the local tensor with \(D^\circ\) uses \((-1)^r(-1)=(-1)^{r+1}\). In particular, the interval cell for a leg is directed from the endpoint labelled 1 to the endpoint labelled 0.

The universal-property proof is the same as above, replacing the chosen leg point by a map \(\nu D\to E(a_i,X)\) and each cone map by a map from \(\nu(C(T_{i+1})\otimes D)\). Its atomic generators are exactly the listed leg/cocone generators tensored with globe basis vectors, together with the structural mixed cells forced by Gray composition.

### 5. Why the chain formula alone does not determine the Gray cylinder

Take one 2-cell \(\alpha:f\Rightarrow g:a\to b\), apex \(X\), and interval parameter. Write

\[
A:q_a^1\Rightarrow q_a^0,
\qquad B:q_b^1\Rightarrow q_b^0.
\]

The tensor of the triangle variable \(q_f\) with the interval has type

\[
Q_f:A;q_f^0\Longrightarrow q_f^1;(f\triangleleft B),
\]

and likewise for \(Q_g\). At the two ends,

\[
q_\alpha^j:q_f^j;(\alpha\triangleright q_b^j)
\Longrightarrow q_g^j.
\]

There is also the directed mixed interchanger

\[
M:(f\triangleleft B);(\alpha\triangleright q_b^0)
\Longrightarrow
(\alpha\triangleright q_b^1);(g\triangleleft B).
\]

The 4-generator \(q_\alpha\otimes e\) has source the composite of three 3-cells:

\[
(Q_f\triangleright(\alpha\triangleright q_b^0));
(q_f^1\triangleleft M);
(q_\alpha^1\triangleright(g\triangleleft B)),
\]

and target the composite of two 3-cells:

\[
(A\triangleleft q_\alpha^0);Q_g.
\]

Associativity and units in these expressions are strict in the enriched semantic model; a weak syntax must choose their bracketings and supply the associated invertible structural terms.

The top chain boundary in the Gray hom is

\[
Q_g-Q_f-M+q_\alpha^0-q_\alpha^1.
\]

The image of \(M\) in the strict omega-category quotient is an identity, so its top chain vanishes there. The strict Leibniz boundary is consequently \(Q_g-Q_f+q_\alpha^0-q_\alpha^1\). Omitting \(M\) before taking the quotient does not yield composable 3-cell faces. Thus the problem's strict chain Leibniz formula must be accompanied by a rule choosing these directed mixed corrections. The homwise construction above gives a canonical semantic choice.

### 6. No nonidentity endocells in these Gray homs

For a strong Steiner complex \(K\), there is no nonzero positive chain \(z\) of positive degree with \(dz=0\). Choose an incidence-maximal basis vector \(b\) with positive coefficient in \(z\). Unitality implies \(d^+b\ne0\). A basis vector \(a\) with positive coefficient in \(d^+b\) satisfies \(b<a\). For its coefficient to cancel in \(dz\), some supported \(c\) would have \(a\in d^-c\), yielding \(b<a<c\), contrary to maximality of \(b\).

Therefore an endocell in \(\nu K\) has zero top chain and is an identity in that dimension. In this family, any EL connector necessarily has identity image. This implication does not hold for arbitrary contexts without a no-endocell hypothesis.

### 7. The unproved bridge

The preceding argument establishes a finite, type-checkable strong Steiner presentation for every hom of the canonical Gray models of all these cocones and relative cylinders. It does **not** establish

\[
\text{homwise strong Steiner free Gray model}
\ \Longrightarrow\ \operatorname{EL}(\Delta).
\]

The given CaTT theorem applies to terms generated by the operations of a single hom. An arbitrary L-term can also use a mixed operation whose arguments lie in different homs. To apply the CaTT theorem, one must construct a comparison between every such term and a CaTT expression over a chosen set of hom atoms, compatible with prescribed weak boundaries. Strict atomic generation supplies only the target expression. It does not supply that comparison.

A structural induction on L-terms needs coherent substitution/naturality when arguments are changed by identity-image equivalences. Reusing the desired EL for those comparisons is circular. The separate comparison in `cone_bridge_final_note.md` resolves the graph-base cylinder family and the uncylindred final-suspension family. It does not prove the unrestricted implication displayed above; no counterexample to that implication is established here.

The external structural inputs are [AM, Proposition 3.15, Corollary 6.21, and Proposition A.3], together with [S, Example 3.10]. The gluing-order proof and the hom recurrence are supplied above. The program `verify_cocone_homs.py` checks their finite instances and the mixed boundary correction.

## Part IV. Relative fullness for every finite globular context

### Status and statement

This note proves an all-dimensional extension of the stipulated pasting-context theorem. It does **not** prove relative fullness for arbitrary computads, strong Steiner computads, or the whole cocone family.

**Theorem.** Let `Δ` be a finite valid L-context such that the immediate source and target of every positive-dimensional variable are variables. They may be equal. Then `FULL(Δ)` holds in every dimension. Consequently every parallel pair of terms with equal Gray images admits a connecting term whose Gray image is an identity.

The condition is decidable by inspecting the declared boundary terms. In particular it permits `f : x → x` and `α : f → f`, but excludes a declaration such as `a : 1_x → 1_x` and excludes the arrow-cone declaration `q_f : q_a → f ; q_b`.

The proof has three parts:

1. The free strict Gray-enriched monad on globular sets has a cartesian comparison to the ordinary free strict ω-category monad.
2. The raw L term monad is a cartesian submonad of the raw CaTT term monad.
3. The stipulated relative fullness on pasting contexts transfers along these cartesian maps.

No homotopical preservation claim about computadic pushouts is used.

### 1. Notation and external inputs

Write `GSet` for globular sets, `F : GSet → ωCat` for the free strict ω-category functor, and `T = UF` for its monad. Write `1_g` for the terminal **globular set**. It has one generator `b_k` in every dimension. Thus `F1_g` is not the terminal strict ω-category. Write `I = D⁰` for the terminal strict ω-category and the Gray tensor unit.

For a strict ω-category, `1^n_k(a)` denotes the iterated identity n-cell on a k-cell `a`. Tensor products below are the directed Ara–Maltsiniotis/Steiner Gray tensor, not the pseudo Gray tensor with inverted interchangers.

The following published facts are used.

* **[Leinster]** The strict monad `T` is cartesian, including its unit and multiplication. Moreover
  \[
  (TX)_n\cong\coprod_{\alpha\in(T1_g)_n}\operatorname{GSet}(P_\alpha,X),
  \tag{1}
  \]
  where `P_α` is the finite globular pasting diagram of the strict arity `α`; it may have dimension less than `n` when `α` is an identity. See *Higher Operads, Higher Categories*, Theorem F.2.2 and Proposition F.2.3, and §8.1. [PDF](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/leinster-book.pdf).
* **[Guetta]** Discrete Conduché ω-functors are the maps with unique lifting of specified identity and binary-composition decompositions. They are stable under pullbacks; as a right orthogonality class, they are also stable under products. If the codomain is free on a polygraph, the domain is free with basis precisely the inverse image of the codomain basis. See *Polygraphs and discrete Conduché ω-functors*, Definition 3.2, Remark 3.3, Theorem 6.11(1). [PDF](https://www.dml.cz/bitstream/handle/10338.dmlcz/153427/HigherStructures_004-2020-2_4.pdf).
* **[Hadzihasanovic]** The Gray tensor of polygraphs is free on pairs of generators, with dimensions added. The iterated version has basis the finite tuples of generators. Tensoring an identity produces the corresponding identity. See *The algebra of entanglement and the geometry of composition*, Remark 1.34 and Theorem 1.35. [PDF](https://arxiv.org/pdf/1709.08086).
* **[CaTT]** The raw CaTT term monad `C` on globular sets has its usual cartesian arity map `χ : C → T`. This follows from Benjamin–Markakis–Sarti, *CaTT contexts are finite computads*, Theorem 6.1, together with Dean–Finster–Markakis–Reutter–Vicary, *Computads for weak ω-categories as an inductive type*, Corollary 7.36, which identifies the induced monad over `T` with Leinster's globular operad. [CaTT PDF](https://arxiv.org/pdf/2405.00398), [computads PDF](https://arxiv.org/pdf/2208.08719).

The problem's item 2 supplies `FULL(P)` for L on every finite ordinary pasting context `P` in every dimension. That is an additional stipulated input, not a conclusion attributed to these publications. For an infinite globular set, terms mean finite derivations over finite sets of generators closed under faces; this defines the finitary term functors used below. In particular, no infinite context derivation is required when evaluating the functors at `1_g`.

### 2. Free strict functors lift factorizations uniquely

**Lemma 2.1.** For every map of globular sets `f : X → Y`, the strict functor `Ff : FX → FY` is discrete Conduché.

**Proof.** We give both kinds of lifting explicitly.

First suppose `a ∈ (TX)_n` and
\[
Tf(a)=b\star_k c,
\qquad b,c\in(TY)_n,
\quad 0\leq k<n.
\]
Regard `b` and `c` as generators of the free strict category on the globular set `TY`. The cell
\[
z_Y=\eta_{TY}(b)\star_k\eta_{TY}(c)\in(TTY)_n
\]
has multiplication `μ_Y(z_Y)=Tf(a)`. The naturality square of the cartesian multiplication `μ` gives a unique `z_X ∈ (TTX)_n` with
\[
\mu_X(z_X)=a,
\qquad TTf(z_X)=z_Y.
\]
The arity of `z_Y` is the two-n-globe pasting diagram for composition at level `k`. Formula (1) forces `z_X` to be the same pasting diagram labelled by two composable cells `b′,c′ ∈ (TX)_n`. Hence
\[
z_X=\eta_{TX}(b')\star_k\eta_{TX}(c'),
\quad a=b'\star_kc',
\quad Tf(b')=b,
\quad Tf(c')=c.
\]
Both the labelled pasting and its labels are unique. This argument remains valid when `b` or `c` is an identity in `TY`: it is still a generator, rather than an identity, when regarded as an element labelling a globe in `T(TY)`.

For identities, suppose `Tf(a)=1^n_k(b)`. Apply the same cartesian multiplication square to
\[
z_Y=1^n_k\bigl(\eta_{TY}(b)\bigr).
\]
Its arity is the k-globe, regarded as an n-dimensional identity arity. Formula (1) forces the unique lift to have the form
\[
z_X=1^n_k\bigl(\eta_{TX}(b')\bigr).
\]
Consequently `a=1^n_k(b′)` and `Tf(b′)=b`. The lower cell `b′` is determined by a face of `a`, so it is unique. These are exactly the two lifting conditions in [Guetta, Definition 3.2]. ∎

**Lemma 2.2.** The inverse image of the generator `b_k ∈ (F1_g)_k` under `F! : FX → F1_g` consists exactly of the k-dimensional generators of `X`.

**Proof.** This is the pullback property of the naturality square of the cartesian unit `η : Id → T`, applied to `! : X → 1_g`. ∎

### 3. A tensor pullback formula

For strict ω-categories `A₁,…,A_r`, write
\[
\rho_A:A_1\otimes\cdots\otimes A_r
\longrightarrow A_1\times\cdots\times A_r
\]
for the canonical comparison. Its i-th projection sends every other factor to the tensor unit `I`.

**Proposition 3.1.** Let `X₁,…,X_r` be globular sets, let `A_i=FX_i`, and let `B=F1_g`. Then the canonical square
\[
\begin{array}{ccc}
\bigotimes_i A_i&\xrightarrow{\ \otimes_i F!\ }&\bigotimes_i B\\
\rho_A\downarrow&&\downarrow\rho_B\\
\prod_i A_i&\xrightarrow{\ \prod_iF!\ }&\prod_i B
\end{array}
\tag{2}
\]
is a pullback of strict ω-categories.

**Proof.** Let
\[
D=\bigotimes_iB,
\qquad
E=\left(\prod_iA_i\right)\times_{\prod_iB}D.
\]
By Lemma 2.1, every `F! : A_i → B` is discrete Conduché. Products and pullbacks preserve this property, so `p : E → D` is discrete Conduché.

By [Hadzihasanovic, Theorem 1.35], `D` is free on the generators
\[
\beta_{\mathbf k}=b_{k_1}\otimes\cdots\otimes b_{k_r},
\qquad n=k_1+\cdots+k_r.
\]
By [Guetta, Theorem 6.11(1)], `E` is free on the inverse images of these generators.

The i-th coordinate of `ρ_B(β_k)` is
\[
1^n_{k_i}(b_{k_i}).
\]
Indeed, applying the i-th tensor projection makes every other positive-dimensional factor an identity; [Hadzihasanovic, Remark 1.34] then gives this iterated identity.

An n-cell of `E` above `β_k` therefore consists of cells `a_i ∈ (A_i)_n` satisfying
\[
F!(a_i)=1^n_{k_i}(b_{k_i}).
\]
Identity lifting from Lemma 2.1 and generator reflection from Lemma 2.2 imply, uniquely,
\[
a_i=1^n_{k_i}(x_i),\qquad x_i\in(X_i)_{k_i}.
\]
Thus the n-dimensional basis of `E` is exactly
\[
\coprod_{k_1+\cdots+k_r=n}
(X_1)_{k_1}\times\cdots\times(X_r)_{k_r}.
\tag{3}
\]
The canonical strict functor `⊗_i A_i → E` sends the tensor generator `x₁⊗⋯⊗x_r` to precisely this basis element. The source has the same basis by [Hadzihasanovic]. Hence this functor is an isomorphism: induct on dimension, using the already constructed inverse on each generator's boundary and then the universal property of a free polygraph extension. This proves (2).

For `r=0`, both tensor and product are `I`, and the statement is the identity pullback. Empty input globular sets cause no additional case: the displayed inverse-image basis is empty in the corresponding dimensions. ∎

This proof uses **free globular inputs**. A generator-preserving map between arbitrary free polygraphs need not be discrete Conduché; [Guetta, Appendix A] explicitly distinguishes these notions. Replacing `FX_i` by arbitrary free computads would invalidate Lemma 2.1's justification.

### 4. The free Gray-enriched monad is a globular operad

Let `M` denote the free strict Gray-enriched monad on globular sets, with comparison `π : M → T`. For `a,b ∈ X₀`, let `X(a,b)` be the shifted globular set whose k-cells are the `(k+1)`-cells of `X` with 0-source `a` and 0-target `b`.

The universal property of the free enriched category gives
\[
MX(a,b)=
\coprod_{a=x_0,\ldots,x_r=b}
FX(x_0,x_1)\otimes\cdots\otimes FX(x_{r-1},x_r).
\tag{4}
\]
Repeated vertices are allowed. The empty path contributes `I` when `a=b`. The corresponding formula for `TX(a,b)` replaces `⊗` by `×`. The comparison `π` preserves the path and is `ρ` on each summand. Formula (4) follows directly by extending a map from the generating globular set first to the free strict homs and then along paths; distributivity of the Gray tensor over coproducts supplies the composition.

**Theorem 4.1.** The natural transformation `π : M → T` is cartesian. Equivalently, for every globular set `X`, the square
\[
\begin{array}{ccc}
MX&\longrightarrow&M1_g\\
\pi_X\downarrow&&\downarrow\pi_{1_g}\\
TX&\longrightarrow&T1_g
\end{array}
\tag{5}
\]
is a pullback of globular sets.

**Proof.** Fix an n-cell `c ∈ TX` and an n-cell `d ∈ M1_g` with `T!(c)=π(d)`. For `n=0`, the assertion is immediate because `M` and `T` leave 0-cells unchanged.

For `n>0`, formula (4) gives the path `x₀,…,x_r` of `c` and its tuple of hom cells. The equation above forces `d` to have the same path length `r` in `M1_g`: distinct path lengths index distinct coproduct summands. On this fixed path, the desired lift is exactly the pullback of Proposition 3.1, with `X_i=X(x_{i-1},x_i)`. Thus there is one and only one lift to `MX`. The constructions respect globular faces, since all maps used are strict ω-functors or globular maps. This proves (5).

Terminal naturality squares suffice: (5) identifies `MX` naturally with `M1_g ×_{T1_g} TX`, so the naturality square for any map `X → Y` is a pullback. ∎

The unit and multiplication are the usual free-enriched-category operations, and `π` respects them. Since `T` is cartesian and `π` is a cartesian monad morphism, pullback cancellation shows that the unit and multiplication of `M` are cartesian too. Thus `M` is a globular operad over `T`.

### 5. The raw L term monad is a cartesian submonad of CaTT

There are two points to verify: L terms really are raw CaTT terms with the same constructor indices, and the restriction on constructors is independent of labels in a generating globular set.

#### 5.1 Support in a globular context

For a CaTT term over a globular set `X`, its support is the finite globular subset of variables used by the term and its type. Its strict image under `χ_X` has exactly the same support. To see this, let `S ⊆ X` be any globular subset. The cartesian naturality square for `χ : C → T` at the inclusion `S → X` says
\[
t\in\operatorname{im}(CS\to CX)
\quad\Longleftrightarrow\quad
\chi_X(t)\in\operatorname{im}(TS\to TX).
\tag{6}
\]
The left side is exactly the statement that every ambient variable in the term and its type belongs to `S`. Intersecting all such subsets gives support equality.

#### 5.2 Every L head is a CaTT head

Proceed by induction on an L derivation. The variable and structural rules are unchanged. The L coherence case has the CaTT full-support condition verbatim, so it is a CaTT coherence head.

Consider an L operation head on
\[
P=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_r.
\]
Put `d_i=dim Θ_i`. In the Gray model its total cell is the tensor of the total cells of the factors, and has global dimension
\[
D=1+\sum_i d_i.
\]
Its strict quotient is the iterated identity on the ordinary total cell of `P`, which has dimension `1+max_i d_i`.

If at least two `d_i` are positive, then `D>dim P`; both faces of the strict quotient are identities on that ordinary total cell and have all variables of `P` in their support. By the derivation induction hypothesis, the proposed endpoint terms are CaTT terms already, and their CaTT strict images are the strict quotients of their Gray images. Equation (6) shows that both endpoint terms and their types use all variables of `P`. Thus this L operation is a CaTT **coherence** head.

If at most one `d_i` is positive, the tensor has no mixed positive-dimensional factor. The total cell is the ordinary total cell of `P`, with its ordinary source and target. Equation (6) gives exactly the two CaTT boundary-support conditions. Thus this L operation is a CaTT **operation** head. The all-zero case is the ordinary path of 1-cells. The zero-dimensional pasting context contributes only the usual higher coherence/identity heads, already covered by the coherence case.

This proves by derivation induction that the literal L syntax embeds in the literal CaTT syntax, and that its composite strict interpretation equals `χ`.

#### 5.3 The inclusion is cartesian

Let `L X ⊆ C X` consist of the CaTT terms whose heads satisfy the L rule and whose recursively used terms do so. A map of globular sets `f : X → Y` changes ambient variable labels. It changes neither a coherence head's generic pasting context `P`, nor its generic type `B`, nor the truth of the L side condition checked in `𝔉(P)`.

Consequently, by induction on the raw term tree,
\[
t\in LX
\quad\Longleftrightarrow\quad
Cf(t)\in LY.
\tag{7}
\]
For the reverse direction, a relabelled coherence term retains exactly its original head. Legality of that head is therefore recovered unchanged; the induction hypothesis recovers L-legality of every term in its substitution. The same structural typing rules then recover the original L derivation. This does not use any claim that the full unary part of L is literally the suspended-arity CaTT subtheory.

Equation (7) says precisely that the naturality square of `L ↪ C` is a pullback. Substitution combines already legal heads and variable terms, so `L` is a submonad. Composing the cartesian inclusion with `χ` proves that
\[
\alpha:L\longrightarrow T
\]
is a cartesian monad morphism.

The interpretation `q : L → M` is a natural monad morphism with `πq=α`. Since `α` and `π` are cartesian, `q` is cartesian as well. Explicitly, given `f:X→Y`, `u∈LY`, and `c∈MX` with `q_Y(u)=Mf(c)`, the cartesian square for `α` first lifts the pair `(u,π_X(c))` to a unique `v∈LX`. Its Gray image equals `c` by the uniqueness assertion in the cartesian square for `π`.

### 6. Relative fullness transfers from pasting contexts

We now prove the boundary-sensitive step; ordinary surjectivity on cells would not suffice.

**Lemma 6.1.** The globular map `q_{1_g}:L1_g→M1_g` has the right lifting property against every globe-boundary inclusion `∂Dⁿ→Dⁿ`.

**Proof.** The zero-dimensional case is immediate. Let `n>0`. Fix a cell `c∈(M1_g)_n` and parallel terms `u,v∈(L1_g)_{n−1}` satisfying
\[
q(u)=\partial^-(c),\qquad q(v)=\partial^+(c).
\]

Let `β=π(c)∈(T1_g)_n`. By (1), there is a finite ordinary pasting diagram `P=P_β` and its generic strict cell `g∈(TP)_n` such that `T!(g)=β`. Cartesianity of `π` gives a unique lift
\[
\bar c\in(MP)_n,
\qquad M!(\bar c)=c,
\qquad\pi_P(\bar c)=g.
\]
Cartesianity of `q` gives unique terms `\bar u,\bar v∈(LP)_{n−1}` with
\[
q_P(\bar u)=\partial^-(\bar c),\quad L!(\bar u)=u,
\qquad
q_P(\bar v)=\partial^+(\bar c),\quad L!(\bar v)=v.
\]
These lifted terms are **literally parallel**. For `n≥2`, the sources of `\bar u` and `\bar v` have equal Gray images by globularity of `\bar c`, and equal images under `L!` because `u` and `v` are parallel. Uniqueness in the cartesian square for `q` forces those sources to be equal. The same argument applies to their targets. For `n=1`, both are 0-cells, so there are no lower faces to check.

The stipulated theorem `FULL(P)` therefore supplies a term
\[
\bar w:\bar u\longrightarrow\bar v,
\qquad q_P(\bar w)=\bar c.
\]
Applying `L!` produces the required lift `w:u→v` with image `c`. ∎

**Theorem 6.2.** For every globular set `X`, the globular map `q_X:LX→MX` has the right lifting property against every globe-boundary inclusion. In particular, every finite globular context has `FULL` in all dimensions.

**Proof.** The cartesian square
\[
\begin{array}{ccc}
LX&\longrightarrow&L1_g\\
q_X\downarrow&&\downarrow q_{1_g}\\
MX&\longrightarrow&M1_g
\end{array}
\]
identifies `q_X` with a pullback of `q_{1_g}`. Right lifting properties are preserved by pullbacks.

Explicitly, let `c∈MX` have prescribed parallel syntactic boundary `a,b∈LX`. Forgetting labels gives a lifting problem over `1_g`; Lemma 6.1 supplies its filler `w₁`. Cartesianity of `q` lifts the pair `(w₁,c)` to one term `w∈LX`. Its source equals `a`, since both have Gray image `s(c)` and image `s(w₁)` under `L!`; uniqueness in the pullback gives literal equality. The same argument gives target `b`. Thus the prescribed syntactic boundary, not merely its semantic image, is retained. ∎

Take `c` to be the identity on the common Gray image of two parallel terms. Theorem 6.2 gives the stronger identity-image form of relative coherence directly.

### 7. Scope and non-extension

This theorem applies to all finite globular contexts, without a loop-freeness assumption. It neither asserts nor implies that all finite computads satisfy relative coherence. The definition of `LX` used above is the free L-algebra on a **globular set**. A generator attached to a composite boundary instead defines a computadic extension of an algebra. Such an extension is not produced by relabelling the generators of a globular set, and its interpretation square need not be a pullback of `q_{1_g}`.

In particular, the arrow-cone declaration `q_f:q_a→f;q_b` is outside the theorem. Extending the result to the cocone family still requires a theorem controlling those non-globular attachments or the associated lifted multitensor. Neither Guetta's theorem nor cartesianity of the operads supplies that missing preservation theorem.

The theorem does close the specific question of relative coherence/fullness on arbitrary finite **globular** presentations, and supplies a concrete syntactic sufficient condition that is strictly broader than the family of pasting contexts.

## Part V. Canonical cocone atoms and proved base cases

This note supplements `cocone_notes.md`. Its basis formulas concern the canonical strict Gray presentation defined there. The last section distinguishes the proved pasting-context base case from a further coherence claim that does not follow solely from the basis formulas.

### 1. Indices and actual context variables

Let

\[
\Gamma=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_m,
\qquad T_k=\lambda F(\Theta_k),
\]

with vertices \(a_0,\ldots,a_m\). A basis vector \(\theta\in B(T_k)\) names an original context variable

\[
x_\theta:a_{k-1}\longrightarrow a_k
\]

of global dimension \(|\theta|+1\); the displayed arrow specifies its zero-dimensional source and target and does not assert that its dimension is one. The new apex is \(X\).

Write \(q_j\) for the leg at \(a_j\), of global dimension one. For each \(\eta\in B(T_{j+1})\), write \(q_\eta\) for the corresponding cocone variable. Its zero-dimensional source is \(a_j\), its zero-dimensional target is \(X\), and its global dimension is \(|\eta|+2\).

A semicolon in a word below separates its terminal cocone variable from its original-variable prefix. It denotes the tensor atom with those entries. It does not denote a sequential globular composition.

### 2. Closed basis formula

The recurrence

\[
H_m=D^0,\qquad
H_i=C(T_{i+1})\amalg_{T_{i+1}}(T_{i+1}\otimes H_{i+1})
\]

has the following disjoint basis:

\[
\begin{aligned}
B(H_i)= {}&
\coprod_{j=i}^{m}
\left\{(\theta_{i+1},\ldots,\theta_j;q_j):
\theta_k\in B(T_k)\right\}\\
&\sqcup
\coprod_{j=i}^{m-1}
\left\{(\theta_{i+1},\ldots,\theta_j;q_\eta):
\theta_k\in B(T_k),\ \eta\in B(T_{j+1})\right\}.
\end{aligned}
\]

When \(j=i\), the prefix is empty. Thus the first term with \(j=i\) is the single basis vector \(q_i\), and the second term with \(j=i\) consists of the basis vectors \(q_\eta\) of the newly adjoined cone.

**Proof.** The based pushout has basis

\[
B(H_i)=\{q_i\}\sqcup\{q_\eta:\eta\in B(T_{i+1})\}
\sqcup\{\theta\otimes z:\theta\in B(T_{i+1}),\ z\in B(H_{i+1})\}.
\]

The three sets are disjoint: the old \(T_{i+1}\) basis in \(C(T_{i+1})\) is identified only with \(\theta\otimes q_{i+1}\), whereas \(q_i\) and \(q_\eta\) are new basis vectors. Substitute the displayed closed formula for \(B(H_{i+1})\). Prefixing \(\theta\) replaces the lower index \(i+1\) by \(i\) and gives exactly the terms with \(j>i\). The remaining terms are precisely \(q_i,q_\eta\). Induction starts at \(H_m=D^0\). QED.

Consequently every hom atom from \(a_i\) to \(X\) is a tensor word with exactly one terminal leg or cocone variable, preceded by exactly one original variable from each consecutive interval from \(a_i\) to that terminal variable's source. No word has two leg or cocone variables. This is a statement about the actual generating basis of the strict Gray hom, not only about generation by composites.

For a word \(w=(x_1,\ldots,x_r)\), where the last entry is its terminal leg or cocone variable,

\[
\dim_{\rm global} w
=1+\sum_{k=1}^{r}(\dim_{\rm global}x_k-1).
\]

Its local hom degree is the sum without the initial \(1\). Thus an original variable of global dimension one contributes degree zero. Higher tensor atoms are required precisely when at least two entries have positive local hom degree.

For completeness, the basis of the hom from \(a_i\) to \(a_j\), \(i<j\), is

\[
B(T_{i+1})\times\cdots\times B(T_j),
\]

with the same local degree sum.

### 3. Relative cylinders

Let \(D=(\lambda D^n)^\circ\), with \((-)^\circ\) negating each positive-degree differential. The hom from \(a_i\) to \(X\) is \(\nu(H_i\otimes D)\). Its basis is therefore

\[
\{w\otimes c:w\in B(H_i),\ c\in B(D)\}.
\]

Using associativity of the tensor product, rewrite each basis vector uniquely as

\[
(\theta_{i+1},\ldots,\theta_j;q_j\otimes c)
\quad\text{or}\quad
(\theta_{i+1},\ldots,\theta_j;q_\eta\otimes c).
\]

The terminal entries \(q_j\otimes c\) and \(q_\eta\otimes c\) are exactly the relative-cylinder generators listed in the context. Their global dimensions are \(1+|c|\) and \(|\eta|+2+|c|\), respectively. The preceding formula for global dimension is unchanged. Hence the one-terminal-variable property holds for every \(\Gamma\) and every \(n\), without replacing the original \(\Gamma\)-variables by generators indexed by \(c\).

This basis formula proves that every atom is built from actual context variables using a generic Gray word operation. It does not compare arbitrary weak terms denoting the same atom.

### 4. A complete base case: a point diagram, every cylinder dimension

If \(\Gamma\) is a point \(a\), then \(m=0\). The cocone consists of \(a,X\) and the leg \(q_a:a\to X\). In the relative \(n\)-cylinder, its positive-dimensional variables are exactly \(q_a\otimes c\), for the basis cells \(c\) of \(D^n\). Their local hom presentation is \((D^n)^\circ\). Therefore the context is, up to renaming of the two hemispherical generators in each non-top dimension,

\[
\Delta_n=\Sigma\bigl((D^n)^\circ\bigr).
\]

The total dual of a globe is a globe after exchanging the negative and positive labels in every non-top dimension. Suspension of a globe is a globe. Thus \(\Delta_n\) is a pasting context; more specifically, it is isomorphic to the \((n+1)\)-globe context. The given hypothesis EL and FULL on every pasting context proves

\[
\operatorname{EL}(\Delta_n)\quad\text{and}\quad
\operatorname{FULL}(\Delta_n)
\qquad(n\ge0).
\]

No extension of the pasting-context theorem is needed here.

### 5. A single suspension at cylinder dimension zero

If \(\Gamma=\Sigma\Theta\), then

\[
\mathfrak F(\Delta)(a,b)=\nu T,\qquad
\mathfrak F(\Delta)(b,X)=D^0,\qquad
\mathfrak F(\Delta)(a,X)=\nu C(T).
\]

The last hom has basis \(q_a,q_\theta,\theta\otimes q_b\). There are no basis tensors with two positive-degree entries. This is an exact structural simplification.

It does not itself identify all L-terms with terms of the single-hom CaTT presentation \(C(T)\). In particular an arbitrary L-term may apply a directed mixed head to a positive-dimensional term in \(a\to b\) and to a non-variable identity-image term in \(b\to X\). The latter has identity semantic image, but it need not be definitionally an identity term. Replacing such specialized mixed heads by homwise CaTT expressions requires comparisons compatible with all their dependent weak boundaries. The given pasting-context theorem supplies comparisons before substitution on an appropriate arity; using them for arbitrary input terms requires a separate substitution/coherence argument.

The absence of mixed semantic atoms alone proves neither EL nor its negation. The separate source-extension interpretation in `cone_bridge_final_note.md`, Corollary 6.4, supplies the required substitution argument and proves EL/FULL for this entire single-suspension subfamily in every output dimension. Corollaries 6.2 and 6.7 there prove further families. The structural simplification in this section is therefore one input to a proved comparison, rather than a replacement for that comparison.

## Part VI. Strong Steiner strict quotients of relative cocone cylinders

### 1. A general collapsed-join lemma

Let \(K,D\) be finite strong Steiner augmented directed complexes. Their degree-zero basis vectors have augmentation one. Let \(I\) denote the one-point complex, with degree-zero basis vector \(X\), and let \(e_D:D\to I\) send every zero-dimensional basis vector to \(X\) and every positive-dimensional chain to zero.

Form the pushout of augmented directed complexes

\[
Q(K,D)=(K\star D)\amalg_D I.
\]

Write \(v\) for a basis vector of \(K\), \(c\) for one of \(D\), and \(q_{v,c}\) for the image of the join basis vector \(v\star c\). The displayed pushout has the disjoint basis

\[
B(Q)=B(K)\sqcup\{X\}\sqcup
\{q_{v,c}:v\in B(K),\ c\in B(D)\},
\qquad |q_{v,c}|=|v|+|c|+1.
\]

Every \(D\)-basis vector of positive degree has been killed. Only the degree-zero \(D\)-basis vectors have been identified with one another. The mixed basis vectors \(q_{v,c}\) remain distinct for distinct ordered pairs \((v,c)\).

Put \(k=|v|\), \(l=|c|\), and let \(r(c)=X\) if \(l=0\), and \(r(c)=0\) otherwise. The differential is

\[
dq_{v,c}=A_{v,c}+(-1)^{k+1}B_{v,c},
\]

where

\[
A_{v,c}=
\begin{cases}
r(c),& k=0,\\
\sum_{v'}[dv:v']q_{v',c},& k>0,
\end{cases}
\qquad
B_{v,c}=
\begin{cases}
v,&l=0,\\
\sum_{c'}[dc:c']q_{v,c'},&l>0.
\end{cases}
\]

Here \([z:b]\) is the integer coefficient of the basis vector \(b\) in the chain \(z\). The original \(K\)-differential is unchanged, \(dX=0\), and every degree-zero basis vector has augmentation one. These formulas follow directly from the augmented join differential

\[
d(v\star c)=dv\star c+(-1)^{k+1}v\star dc,
\]

where a degree-zero differential in the augmented factors means their augmentation.

**Theorem.** \(Q(K,D)\) is finite strong Steiner. Moreover, if \(p:K\star D\to Q(K,D)\) is the quotient map, then for every mixed join basis vector,

\[
\nu(p)\langle v\star c\rangle=\langle q_{v,c}\rangle.
\]

Thus the quotient sends each surviving basis atom to the corresponding basis atom, including all its lower rows. This conclusion does not follow merely from a count of surviving basis vectors.

### 2. Strong loop-freeness

Fix a strong incidence order on \(B(K)\), and adjoin a new greatest element \(\top\). Project the proposed basis of \(Q\) to this ordered set by

\[
v\longmapsto v,\qquad q_{v,c}\longmapsto v,\qquad X\longmapsto\top.
\]

An incidence relation \(u\prec w\) means either that \(u\) has negative coefficient in \(dw\), or that \(w\) has positive coefficient in \(du\). Every such edge of \(Q\) either strictly increases the projection or has constant projection:

- edges coming from \(dv\), in the old basis or among the \(q_{v,c}\), project to incidence edges of \(K\);
- edges coming from \(dc\) have constant projection;
- the edge joining \(v\) and \(q_{v,c}\) when \(|c|=0\) has constant projection;
- the edge \(q_{v,c}\prec X\), when \(|v|=|c|=0\), strictly increases the projection.

A directed cycle must therefore lie in one fibre. The fibre over \(v\) consists of \(v\) and the vectors \(q_{v,c}\). Among the latter the incidence order is that of \(D\) when \(k\) is odd, and its reverse when \(k\) is even. If \(k\) is odd, every additional edge incident with \(v\) has the form \(q_{v,c}\prec v\); hence \(v\) is a sink in this fibre. If \(k\) is even, every such edge has the form \(v\prec q_{v,c}\); hence \(v\) is a source. Adding this single source or sink cannot create a directed cycle. The fibre over \(\top\) is a singleton. Thus the incidence relation is acyclic.

### 3. Unitality and the quotient's complete atom tables

The join \(J=K\star D\) is strong Steiner. In every positive degree, \(p:J_j\to Q_j\) kills exactly the pure \(D\)-basis vectors and is injective on the remaining basis vectors. Therefore, for every integer chain \(z\in J_j\), with \(j>0\),

\[
p(z^-)=(p z)^-,\qquad p(z^+)=(p z)^+.
\tag{1}
\]

This holds even when \(z\) has both positive and negative coefficients: the surviving coefficients are neither added together nor identified. It is exactly the property needed to commute the recursively calculated positive and negative atom rows through the quotient in degrees at least one.

Let \(b=v\star c\), of degree \(N\ge1\), and write \(b_j^-,b_j^+\) for its complete join atom table. Since \(p\) is a chain map and satisfies (1), descending recursion from degree \(N\) down to degree one gives

\[
(q_{v,c})_j^- =p(b_j^-),\qquad
(q_{v,c})_j^+ =p(b_j^+)
\qquad(1\le j\le N).
\tag{2}
\]

At degree zero, (1) need not hold for arbitrary chains because different \(D\)-vertices are identified. We check the actual atom rows rather than apply (1) at that degree. The join atom formula gives

\[
b_0^-=v_0^-\in B(K)_0,
\qquad
b_0^+=c_0^+\in B(D)_0.
\tag{3}
\]

Here \(v_0^-\) is the zero-source basis vector of the atom of \(v\), and \(c_0^+\) is the zero-target basis vector of the atom of \(c\). Formula (3) follows from Ara--Maltsiniotis Lemma 6.14; it is also written explicitly in the proof of their Proposition 6.15.

Both join one-rows have differential

\[
db_1^-=db_1^+=c_0^+-v_0^-.
\]

After applying \(p\), this becomes

\[
X-v_0^-.
\]

These two zero-basis vectors are distinct, since \(X\notin B(K)\). Consequently its positive and negative parts are exactly \(X\) and \(v_0^-\). There is no cancellation at the only degree where the quotient identifies surviving basis vectors. Together with (2), this proves

\[
(q_{v,c})_0^-=v_0^-,\qquad (q_{v,c})_0^+=X.
\]

Each has augmentation one. The same computation proves the claimed equality of complete atom tables. The old \(K\)-basis atoms and the point \(X\) are already unital. Hence the whole basis of \(Q\) is unital, completing the proof of the theorem.

For \(N=1\), the same final calculation applies directly to \(dq_{v,c}=X-v\); no intermediate positive-degree row is needed.

### 4. Strict categorical universal property

The quotient sends every positive-dimensional \(D\)-atom to an iterated identity on \(X\), every \(D\)-vertex to \(X\), every old \(K\)-atom to itself, and every mixed atom to the corresponding \(Q\)-atom by Section 3. Since strong Steiner categories are free on their bases, it follows that

\[
\nu Q(K,D)\cong
\nu(K\star D)\amalg_{\nu D}D^0.
\tag{4}
\]

One can verify (4) without assuming that \(\nu\) preserves an arbitrary quotient. A functor from its right side to any strict omega-category \(E\) consists of a functor \(\nu(K\star D)\to E\) whose restriction to \(\nu D\) is constant at a chosen zero-cell. Such a functor is specified by the images of the \(K\)-atoms, that zero-cell, and the mixed atoms. The complete atom-table calculation says precisely that the boundary constraints on these remaining generators are the constraints defining \(\nu Q(K,D)\). Induction on generator dimension and freeness therefore give a unique functor \(\nu Q(K,D)\to E\), and the construction is reversible. This proves the pushout universal property.

### 5. Application to the relative cocone cylinders

Take \(K=\lambda F(\Gamma)\) for a pasting context \(\Gamma\), and \(D=\lambda D^n\). Their finite strong Steiner bases are the variables of \(\Gamma\) and the globe basis, respectively.

The basis of \(Q(K,D)\) is exactly the original \(\Gamma\)-variables, the untensored apex \(X\), and one variable \(q_{v,c}\) of dimension \(|v|+1+|c|\) for each original variable \(v\) and globe basis cell \(c\). These are the legs and cocone variables tensored with the globe parameter. The differential in Section 1 is precisely their global Leibniz differential with the apex kept constant. For instance,

\[
dq_{a,c_0}=X-a,\qquad
dq_{f,c_0}=q_{b,c_0}-q_{a,c_0}+f
\]

for \(f:a\to b\), and for an interval parameter \(e:c_0\to c_1\),

\[
dq_{a,e}=q_{a,c_0}-q_{a,c_1}.
\]

Thus the interval between legs has the reversed endpoint orientation specified by the global degree-one tensor sign. No total dual is applied to \(D\) in the global join formula. The dual appearing in the local hom formula \(H_i\otimes(\lambda D^n)^\circ\) is caused by the shift from global dimension \(|q|\) to hom dimension \(|q|-1\).

For a canonical valid L-context whose Gray boundary templates lift these strict atom boundaries, its strict quotient is \(\nu Q(K,D)\). Therefore every such relative cylinder satisfies the original problem's sufficient-condition hypothesis: its strict quotient has a finite strong Steiner basis consisting exactly of its context variables. The construction also specifies all strict atom tables and not just a chain differential.

This is a theorem about the strict quotient. It supplies neither the missing Gray-coherence comparison nor a general construction of all weak boundary templates. In particular, the mixed corrections displayed in `cocone_notes.md` remain necessary in the Gray model even though their images vanish in this strict quotient.

The full atom-table calculation uses [AM, Lemma 6.14 and Proposition 6.15], and the freeness argument uses [S, Theorems 5.7 and 5.11]. The accompanying third checker verifies all these rows, including the degree-zero cancellation issue, in the finite instances recorded in Part XI.

## Part VII. An exact comparison for contexts with one directed cut

This note proves an all-dimensional comparison for contexts obtained from a directed graph by adjoining generators across one fixed directed cut. Its consequences include every relative cylinder of a lax cocone over a one-dimensional pasting context, and every uncylindred lax cocone whose higher original generators lie in the final suspension. It also constructs actual L attaching terms for these families. It does not prove Q3 for all pasting contexts and cylinder dimensions together.

The proof uses the all-dimensional theorem proved in Part IV: **FULL holds for L on every finite globular context.** That theorem is a proved dependency of the argument below.

### 1. The class of contexts

Fix a finite directed graph context B: its variables have dimension zero or one, and the endpoints of every one-variable are zero-variables. Loops and parallel edges are permitted in this comparison theorem. Let X be a further zero-variable, distinct from the zero-variables of B.

A **sink extension of B at X** is a finite L-context Delta with the following declarations:

1. The zero-variables are precisely those of B and X.
2. The positive-dimensional variables whose zero-target is not X are precisely the one-variables of B, with their original types.
3. Every other variable has zero-source a zero-variable of B and zero-target X. Its remaining attaching terms may be arbitrary well-typed L-terms over the preceding declarations.

The phrase “zero-source” specifies the iterated globular source of a positive-dimensional variable. It does not assert that the variable has dimension one.

A substitution between two such contexts is **base preserving** when it fixes the variables of B and X. It can send the sink variables to arbitrary CaTT-terms of their required types. The source and target contexts themselves have L-typed declarations.

### 2. The two strict semantics coincide

**Lemma 2.1.** The canonical comparison

\[
\mathfrak F(\Delta)\longrightarrow F(\Delta)
\]

is an isomorphism for every sink extension Delta of a graph B.

**Proof.** Before the sink variables are adjoined, the hom between two vertices of B is the discrete strict omega-category on the directed paths of B between those vertices. Adjoining a variable with zero-target X changes only homs with target X. It cannot create a nonidentity arrow out of X or change a hom between vertices of B. The hom from X to itself remains the tensor unit, and the hom from X to any vertex of B is empty.

For a discrete strict omega-category D(S) and any strict omega-category H, the natural comparison

\[
D(S)\otimes H\longrightarrow D(S)\times H
\]

is an isomorphism: both sides are the coproduct of S copies of H. The same assertion holds with the two factors reversed. It follows either from bicocontinuity of the Gray tensor and its unit, or directly from its generators and relations.

Every nonempty domain of enriched composition in the described free presentation has at most one factor that is not discrete. Consequently Gray composition and cartesian-enriched composition impose exactly the same data and equations. Their free universal properties on the declared generators, including their evaluated attaching terms, agree. Induction through the declarations gives the asserted isomorphism. QED.

This lemma does not assert that F(Delta) is strong Steiner. That is a separate condition used in Section 6.

### 3. Locality and the auxiliary globular context

Every positive-dimensional CaTT-term has a definite zero-source and zero-target. In a valid generic CaTT head over a pasting context P, these are the first and last zero-variables of P. For a coherence head, this follows from full variable support. For an operation head, it follows from the input and output boundary support conditions.

**Lemma 3.1 (sink locality).** Over a sink extension Delta:

* a term with zero-target in B depends only on the variables of B;
* a term with zero-source and zero-target X depends only on X;
* there is no term with zero-source X and zero-target in B.

**Proof.** The third assertion follows by taking the strict one-dimensional boundary: the free presentation has no path from X to B. For the first two assertions, induct on the raw term. Write the arity of a head as

\[
P=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_r,
\]

with consecutive zero-variables p_0,...,p_r. Under any substitution, a transition from X to B would require a one-term from X to B, which does not exist. If the output has target in B, all the p_i therefore map into B. If both output endpoints are X, all the p_i map to X. Apply the induction hypothesis to the substitution arguments. The variable case is immediate from the declarations. QED.

Now consider a CaTT head application H[sigma] with zero-source in B and zero-target X. There is a unique index j for which

\[
\sigma(p_{j-1})=b\in B_0,
\qquad \sigma(p_j)=X.
\]

Before this index all zero-variables map into B; after it they all map to X. The vertices in B need not be distinct or linearly ordered.

Form the finite globular context

\[
P'=B\cup\{X\}\cup\Sigma_{b,X}\Theta_j.
\]

Here the variables of Theta_j are fresh, their zero-endpoints are b and X, and all their positive-dimensional immediate boundaries are the corresponding formal variables. Thus P' is a globular context, although it need not be an ordinary pasting context. It is also a sink extension of the same fixed B.

There is a literal factorization of CaTT substitutions

\[
\sigma=\gamma\circ\beta,
\qquad
\beta:P\longrightarrow P',
\qquad
\gamma:P'\longrightarrow\Delta,
\tag{3.2}
\]

where the direction of a displayed substitution records the direction in which its variables are evaluated. Explicitly:

* on every slice before j, beta is the original sigma-term, now read over B;
* on slice j, beta sends each positive-dimensional variable to the corresponding fresh variable of Sigma Theta_j;
* on every slice after j, beta is the original sigma-term, now read over the single variable X;
* gamma fixes B and X and sends the fresh variables to their original sigma-arguments.

Locality proves that the first and third clauses are well-typed and do not mention sink variables of Delta. The globular declarations of Theta_j prove that the middle clause is well-typed. Equation (3.2) is equality of raw substituted expressions, up to the fixed renaming of the fresh variables.

The crucial uniformity is this: if delta is a base-preserving substitution out of Delta, the factor beta for H[sigma delta] is exactly the factor beta for H[sigma]. Only gamma changes, to gamma delta. This statement concerns the written coefficients in beta, not merely their semantic images.

### 4. A relative interpretation CaTT -> L

**Theorem 4.1.** For every fixed graph B and sink X, there is an interpretation tr of CaTT-terms over all L-typed sink extensions of B at X with the following properties:

1. tr preserves types and dimensions.
2. tr fixes every raw L-term exactly, up to the fixed renaming of bound variables.
3. tr preserves the ordinary strict image in F(Delta).
4. tr commutes with every base-preserving CaTT substitution between these contexts:

\[
\operatorname{tr}(t[\delta])
=\operatorname{tr}(t)[\operatorname{tr}(\delta)].
\tag{4.2}
\]

In particular this is a relative interpretation fixing the specified L-subtheory, rather than a choice of unrelated fillers for individual endpoint pairs.

**Dependencies.** Raw L judgments are raw CaTT judgments with the same syntax and the same strict image. For the mixed operation rule, the two Gray faces have full variable support and hence satisfy CaTT's coherence rule; in the unmixed case they satisfy the ordinary operation rule. The proof also uses FULL on finite globular contexts and Lemma 2.1.

#### 4.1 The recursion

Define tr simultaneously on terms, types and substitutions. The induction is lexicographic on output dimension and, within a dimension, raw term size. Every substitution argument of a CaTT head has dimension at most that of its output. A same-dimensional argument is a proper raw subterm. A substituted boundary has strictly smaller dimension, even when substitution enlarges its written expression. These facts make all recursive calls below well-founded.

Zero-variables and declared positive-dimensional variables are fixed. A type is translated by translating its endpoint terms.

If H is itself a valid raw L head, set

\[
\operatorname{tr}(H[\sigma])
=H[\operatorname{tr}(\sigma)].
\tag{4.3}
\]

It remains to define the interpretation of a CaTT head that is not a valid L head. Let its generic output type be A_H.

First consider an application with zero-source in B and zero-target X. Construct beta, gamma and P' as in Section 3. The terms in A_H[beta] have lower dimension, so their translations are already defined. Let

\[
c_{H,\beta}=\pi_F(H[\beta])\in F(P').
\]

By induction, the translated endpoints have the source and target of c_(H,beta) as their strict images. Lemma 2.1 identifies F(P') with the Gray semantics of P'. FULL(P') therefore supplies an L-term

\[
w_{H,\beta}:\operatorname{tr}(A_H[\beta]),
\qquad
\llbracket w_{H,\beta}\rrbracket=c_{H,\beta}.
\tag{4.4}
\]

Choose this term once for the pair (H,beta), with a fixed convention for the fresh variables. The choice does not depend on gamma or on the eventual sink context Delta. Define

\[
\operatorname{tr}(H[\sigma])
=w_{H,\beta}[\operatorname{tr}(\gamma)].
\tag{4.5}
\]

For an application whose zero-target is in B, use Lemma 3.1 to read the whole application over the finite globular context B. Choose, once for that closed expression, an L lift of its strict image with its already translated boundary, using FULL(B). For an application from X to X, do the same in the one-point context (X). These are the constant cases of (4.4)-(4.5): a base-preserving substitution leaves their raw expressions unchanged.

All choices can be made by a fixed enumeration of L-terms and selecting the first term with the required type and image, when the standard syntax and strict-image algorithms are used. The proof needs only their existence and their fixed indexing by (H,beta).

#### 4.2 Typing of the raw L clause

The following simultaneous structural statement is used: if e is an L-template and sigma is a CaTT substitution into an allowed sink extension, then

\[
\operatorname{tr}(e[\sigma])
=e[\operatorname{tr}(\sigma)].
\tag{4.6}
\]

For a variable this is the definition of the translated substitution. For an L head, it follows from (4.3) and the statement for its substitution arguments. Applied to A_H, it proves that (4.3) has exactly the translated type of H[sigma]. Applied in declaration order, it also proves that the translation of a substitution whose source has L-typed attaching terms is a well-typed L substitution. No equality of weak endpoints is replaced by semantic equality in this argument.

#### 4.3 Typing of the added-head clause

The needed equality is

\[
\operatorname{tr}(A_H[\sigma])
=\operatorname{tr}(A_H[\beta])[
\operatorname{tr}(\gamma)].
\tag{4.7}
\]

It is the lower-dimensional instance of (4.2), since gamma fixes the same B and X, and the factorization is literal. Hence the output in (4.5) has exactly the required translated type. The simultaneous induction proves (4.7) before it is used at the current output dimension.

#### 4.4 Restricted naturality

Prove (4.2) simultaneously by the same induction. The variable case is the definition of tr(delta). The L-head case follows by applying the induction hypothesis to its arguments. The constant cases are unchanged by delta.

For a non-L head ending at X, Section 3 proves that beta and the chosen w_(H,beta) are unchanged by delta. The only change is gamma -> gamma delta. Each positive-dimensional argument of gamma is one of the original proper substitution arguments of H[sigma]. The induction hypothesis gives

\[
\operatorname{tr}(\gamma\delta)
=\operatorname{tr}(\gamma)\operatorname{tr}(\delta).
\]

Substituting this equality in (4.5) proves (4.2). In particular the proof does not choose a fresh filler after applying delta.

#### 4.5 Strict images and the retraction property

The L-head clause preserves the strict image because the L and CaTT interpretations of a raw L head agree, and the arguments preserve their images by induction. Equation (4.4) gives image preservation in the other clauses. Every head and every argument of a raw L-term uses clause (4.3), so induction proves that the entire raw L-term is fixed. This proves all four assertions. QED.

### 5. Why this does not assume arbitrary naturality of mixed operations

The auxiliary context P' may have arbitrarily high-dimensional formal sink variables, and their later substitutions may use composite attaching terms. That causes no change to the proof: their zero-endpoints remain b and X, so the pivot slice and all fixed coefficients remain unchanged under the allowed substitutions.

The proof never transports an existing mixed operation across independently chosen comparison cells. Instead it interprets each missing CaTT head once, in a finite globular context with fixed base coefficients. Lower-dimensional restricted naturality proves exact typing of its later substitutions.

The relevant use of FULL is therefore only on finite globular contexts. There is no appeal to FULL on the arbitrary sink extension being proved.

### 6. All-dimensional coherence and fullness

**Theorem 6.1 (sink-extension sufficient condition).** Let Delta be a sink extension of a finite directed graph B at X. If ordinary CaTT has EL and FULL over Delta, then L has EL and FULL over Delta against its Gray semantics. In particular this holds whenever F(Delta) is nu(K) for a finite strong Steiner complex K whose basis is the declared variables.

**Proof.** Lemma 2.1 identifies the two strict semantics. Given parallel L-terms t,u with equal Gray images, ordinary CaTT EL supplies a CaTT term v:t->u. Theorem 4.1 gives an L-term tr(v) with exactly the same endpoints, because tr fixes t and u.

Given a Gray cell c with prescribed L boundary t->u, view c in F(Delta). Ordinary CaTT FULL gives a term v of that exact boundary and strict image c. Its translation has the same exact boundary and the same image c. This proves FULL directly, without a further lifting argument. The final sufficient condition is the strong-Steiner CaTT theorem stipulated in the input. QED.

The same proof transfers either property separately. It does not prove the converse implication from L coherence to ordinary CaTT coherence on every sink extension.

**Corollary 6.2.** For every one-dimensional ordinary pasting context Gamma and every n>=0, the canonical lax cocone and its relative n-cylinder have EL and FULL in every output dimension.

**Reason.** Gamma is a directed path graph. Every leg, cocone variable and relative-cylinder variable has zero-target the fresh X. The canonical strict cylinder quotient has a strong Steiner basis consisting of the declared variables, as proved in the companion `cocone_strict_cylinder_quotients.md`. Thus Theorem 6.1 applies. For n=0, the strong condition follows already from the stipulated join theorem Gamma star D0.

This is a complete subfamily of Q3: there is no bound on n or on the dimensions of the terms being compared. Corollary 6.4 below gives a different subfamily whose Gamma can have arbitrary dimension.

#### 6.3 Initial extensions: a direct proof in the other order

Fix a finite directed graph B and a fresh zero-variable A. A **source extension of B at A** has precisely the zero-variables of B and A, retains the one-variables of B, and has every other positive-dimensional variable with zero-source A and zero-target in B. Its attaching terms may be arbitrary L-terms. No positive-dimensional variable has zero-target A.

Theorems 4.1 and 6.1 hold for source extensions as well, with substitutions fixing B and A.

Here is the direct argument; it does not use an opposite operation on L. There is no path from B into A. A term whose zero-source lies in B therefore depends only on B, and a term from A to A depends only on A. For a head from A to B, its successive zero-labels first equal A and then lie in B. There is a unique slice j leaving A, with final vertex b in B. Take

\[
P'=\{A\}\cup\Sigma_{A,b}\Theta_j\cup B.
\]

In beta, retain the written A-point terms before j, use fresh formal variables at j, and retain the written B-terms after j. The substitution gamma fixes A and B and evaluates the fresh variables. The factor beta is again literally unchanged by every allowed later substitution.

All homs except those with source A remain discrete. Every composition domain has at most one nondiscrete factor; this time that factor precedes the discrete base factor. Since H tensor D(S) and H times D(S) are both coproducts of S copies of H, the Gray and ordinary strict semantics agree. The auxiliary context is finite globular. The recursion (4.3)-(4.5), the lower-dimensional typing equality (4.7), and the proof of restricted naturality apply without any other change. Ordinary CaTT coherence and fullness therefore transfer under the same strong-Steiner sufficient condition.

**Corollary 6.4.** Let Gamma=Sigma Theta be an arbitrary single-suspension pasting context. Its canonical lax cocone, at cylinder dimension n=0, has EL and FULL in every output dimension.

**Proof.** Write a,b for the two zero-variables of Gamma and X for the cone apex. Take the source A=a and the graph B consisting of b,X and the leg q_b:b->X. Every positive-dimensional original Gamma variable has zero-source a and zero-target b. Every remaining cone variable, including q_a and q_theta, has zero-source a and zero-target X. Thus the cone is a source extension of this graph. Its ordinary strict quotient is the strong Steiner join Gamma star D0, with its declared-variable basis. Apply the source-extension theorem. QED.

This corollary allows arbitrarily high-dimensional Theta. It does not include the relative n-cylinder when n>0: the generators q_b tensor c can then have positive hom dimension and zero-source b, so they are no longer part of a one-dimensional graph B. If Gamma itself is one-dimensional, Corollary 6.2 already covers every n.

#### 6.5 A common extension: generators crossing one fixed cut

The preceding two versions are special cases of a more general statement.

Fix a finite directed graph B and a partition B_0=U disjoint-union V such that B has no edge from V to U. Equivalently, it has no directed path from V to U. Form a finite L-context Delta by adjoining only positive-dimensional variables whose zero-source is in U and zero-target is in V. The adjoined variables may include further one-variables. Their attaching terms may be arbitrary L-terms. Substitutions fix B.

**Theorem 6.6 (one-cut comparison).** Theorem 4.1 holds for these extensions. If ordinary CaTT has EL or FULL on Delta, the respective property holds for L. In particular both hold in every dimension if F(Delta) has a strong Steiner presentation whose basis is the declared variables.

**Proof.** No path goes from V to U. Every term with both zero-endpoints in U, or both in V, depends only on B. This follows from the same raw-term induction as Lemma 3.1: a generic path between two vertices in one part cannot cross to the other part and return, so none of its arguments can use an adjoined variable.

For a head application from U to V, its successive zero-labels cross the cut exactly once. Let that slice be Sigma Theta, with endpoints b in U and c in V. Put

\[
P'=B\cup\Sigma_{b,c}\Theta.
\]

This is a finite globular context in the same class. In beta, retain the original B-terms before and after the crossing slice and leave that slice formal. The later substitution gamma fixes B. Therefore beta is again literally unchanged by every allowed later substitution. A head from U to V is treated by this clause even when its particular arguments happen to use no adjoined variables; that convention is necessary for substitution stability.

The non-discrete homs of either Delta or P' can only have source in U and target in V. A composable sequence of homs has at most one such factor. Consequently every enriched-composition domain has at most one non-discrete factor, all the others being discrete path categories. Gray and cartesian-enriched composition therefore agree by the argument of Lemma 2.1, and the canonical Gray-to-strict comparison is an isomorphism.

Use FULL(P') to choose the fixed w_(H,beta), and repeat the dimension-and-size recursion of Section 4. Terms whose endpoints lie in one part are the constant cases over B. The proofs of exact typing, restricted naturality, fixation of raw L syntax, and strict-image preservation are unchanged. This proves the interpretation. Apply it to ordinary CaTT connectors or prescribed-image lifts exactly as in Theorem 6.1. QED.

The source and sink theorems result by adjoining their isolated fresh vertex to the fixed graph and taking one part of the cut to be that vertex.

**Corollary 6.6a (recognizing the cut).** For a finite L-context, let B be the graph of all its zero- and one-variables. Let S be the set of zero-sources of its variables of dimension at least two, and let T be the corresponding set of zero-targets. There exists a partition satisfying Theorem 6.6 for all the higher variables if and only if B has no directed path from any vertex of T to any vertex of S. Paths of length zero are included in this test.

To construct the cut, compute

\[
U=\{v\in B_0:\text{there is a directed path in B from v to some }s\in S\},
\qquad V=B_0\setminus U.
\]

The condition is exactly T intersection U empty. It gives S subset U and T subset V. If there were an edge v->u with v in V and u in U, concatenating that edge with a path from u to S would put v in U, a contradiction. Conversely, a directed path from T subset V to S subset U would contradict the absence of an edge from V to U. This proves both directions.

Reverse-graph reachability from S computes U in time linear in the number of graph vertices and edges, after the higher-variable endpoints have been read. Thus the cut is not an additional choice that a type checker must guess. Combining this test with the specified strong-Steiner variable-basis check gives a finite sufficient criterion for EL and FULL. It does not characterize all contexts with those properties.

**Corollary 6.7.** At n=0, EL and FULL hold in every dimension for any lax cocone over

\[
\Gamma=\Sigma D^0\vee\cdots\vee\Sigma D^0\vee\Sigma\Theta,
\]

with arbitrary finite Theta. Thus the original pasting context can have higher-dimensional generators in its final suspension; every earlier suspension is one-dimensional.

**Proof.** Write a_0,...,a_m for the original vertices and X for the apex. Let U={a_0,...,a_(m-1)} and V={a_m,X}. Put all zero- and one-variables of the cone in the graph B. All original generators of dimension at least two have zero-source a_(m-1) and zero-target a_m. All cone generators of dimension at least two have zero-source in U and zero-target X. Hence every remaining variable crosses the cut, and there is no base edge from V to U. The ordinary strict quotient is the strong Steiner join Gamma star D0. Apply Theorem 6.6. QED.

This includes the single-suspension corollary and the uncylindred one-dimensional family. It still excludes a higher-dimensional original slice followed by a nontrivial original slice, and excludes the general relative cylinder when the original base has higher-dimensional variables: these configurations can have two composable non-discrete hom factors.

#### 6.8 Constructing actual L attaching terms

The preceding corollaries need not be read as conditional assertions about a previously supplied valid L-context. In the one-cut families, the canonical strong Steiner complex itself determines a terminating construction of such a context.

**Theorem 6.9 (constructive realization across one cut).** Let K be a finite strong Steiner complex with its specified basis. Let B be its full zero- and one-dimensional basis graph. Suppose its zero-basis is partitioned as U disjoint-union V, B has no edge from V to U, and every basis atom of dimension at least two has zero-source in U and zero-target in V. Then one can construct an actual finite L-context Delta_K with:

* one declared variable for every basis vector of K;
* the stated graph declarations in dimensions zero and one;
* chosen L attaching terms for every higher generator;
* an isomorphism of its free Gray model and nu(K) sending each declared variable to its specified basis atom;
* EL and FULL in every dimension.

With fixed encodings and a fixed enumeration of raw L syntax, the attaching terms can be chosen deterministically. The construction supplies weak boundary expressions; it does not leave them as unfilled semantic boundary conditions.

**Proof.** Start with the graph B as a globular L-context. Its strict model is nu(K_(<=1)). The one-skeleton is a based subcomplex of K, hence has a unital strongly loop-free basis. It has FULL by the finite-globular-context theorem; the one-cut theorem also applies to it.

Order the remaining basis vectors by nondecreasing dimension, resolving equal dimensions by any fixed order. Before a basis vector b of degree d is added, its entire strict globular boundary lies in the already constructed based subcomplex K_<b. This is because all positive-degree rows of the atom of b have degree less than d. A based subcomplex with the restricted basis inherits unitality and the strong incidence order, so K_<b is strong Steiner.

Inductively the already constructed L-context Delta_<b has free strict and Gray model nu(K_<b), with its variables mapping to the corresponding basis atoms. It is a one-cut extension of B. Theorem 6.6 therefore gives FULL on this actual context.

For clarity, the common-boundary construction is explicit. Write b_k^- and b_k^+ for the strict k-source and k-target cells of the atom of b, for 0<=k<d. Its zero-rows are single basis vertices by unitality. Set ell_0^- and ell_0^+ to the corresponding declared zero-variables and set A_0=star. For k=1,...,d-1, use the single type

\[
A_k=(\ell_{k-1}^-\longrightarrow_{A_{k-1}}\ell_{k-1}^+).
\]

Globularity says that both b_k^- and b_k^+ have the strict boundary already represented by A_k. FULL on Delta_<b supplies two L-terms

\[
\ell_k^-:A_k,\qquad \ell_k^+:A_k,
\qquad
\llbracket\ell_k^\varepsilon\rrbracket=b_k^\varepsilon.
\]

They are therefore literally parallel: they have the same written type A_k. Define

\[
A_d=(\ell_{d-1}^-\longrightarrow_{A_{d-1}}\ell_{d-1}^+)
\]

and adjoin b:A_d. No comparison between separately chosen boundary types is required. All lower faces are chosen together before either of the next two faces is lifted.

The new variable has exactly the prescribed zero-endpoints in U and V, so the context remains a one-cut extension. Its declared faces evaluate to the source and target of the basis atom b. By freeness of a strong Steiner category on its basis, adjoining this variable gives precisely nu(K_<b plus b). Lemma 2.1's one-cut argument identifies the Gray and ordinary strict semantics. This proves the induction invariant, and Theorem 6.6 supplies EL and FULL for the new prefix. There are finitely many basis vectors, so the construction finishes.

To implement the choices, enumerate finite raw L expressions in a fixed order, type-check them, evaluate their images in the finite strong Steiner model of the current prefix, and retain the first expression with the required literal type and atom-table image. Type checking uses the computable Gray interpretations of finite pasting arities; image equality in nu(K_<b) is equality of the finite chain tables. FULL proves that each of these searches terminates. A complexity bound is not asserted.

If support-local higher boundary templates are desired, the same induction can search in the subcontext consisting of B and the based-subcomplex closure of the strict boundary of b, rather than the whole previous prefix. Declare every earlier generator using this same convention. Then its own attaching terms refer only to its earlier face closure and B, so this smaller subcontext is closed under the already chosen declarations. It is still a strong Steiner one-cut context and has FULL. This variant prevents a chosen boundary template from depending on unrelated earlier higher generators. QED.

**Relative form.** Suppose a based subcomplex A of K has already been realized by a valid L-context with the specified basis variables, their stipulated strict atom images, and the same cut condition. The construction can retain all of its written declarations. Adjoin any missing zero- and one-variables first, and then order the remaining higher basis vectors by dimension. Every intervening basis is face closed and hence strong. The union of the retained declarations with the new graph declarations is a one-cut context, so Theorem 6.6 supplies FULL before the first higher addition. The same bottom-up boundary construction extends it one generator at a time. Thus no previously fixed weak attaching term must be replaced.

**Corollary 6.10.** The all-dimensional results in Corollaries 6.2 and 6.7 include existence of actual L contexts with the canonical semantic boundary convention.

For the one-dimensional-base cylinders, use the strong complex Q(lambda F(Gamma),lambda D^n) from `cocone_strict_cylinder_quotients.md`. Take U to be the original vertices and V={X}. Every higher basis atom has zero-target X. For the uncylindred final-suspension family, use lambda F(Gamma) star D0 with the cut from Corollary 6.7. In each case the basis labels are exactly the requested original variables, legs and cocone or cylinder variables. Theorem 6.9 constructs their L attaching terms.

Original Gamma declarations may be retained with their given globular types. Start with that globular context and all the required one-dimensional leg variables; its basis is a based subcomplex of the same K. Then apply the construction only to the remaining cone or cylinder generators. The same proof applies to every later prefix. Since Gray and ordinary strict semantics coincide throughout these cut families, a lift of the canonical strict atom boundary is also a lift of the canonical Gray atom boundary. Thus no directed mixed correction is being silently discarded in this construction.

For a one-dimensional Gamma, the relative form also constructs the cylinder contexts compatibly with the globe face inclusions. Induct on n. At n=0 construct the cone context. To construct the prescribed boundary of the n-globe cylinder, take the two copies of the already constructed (n-1)-globe cylinder, renamed by the source and target face labels, and identify their already identical lower-face contexts. Their declarations agree on the intersection by the induction hypothesis. Their union is the L-context for the based subcomplex indexed by the boundary of D^n, together with Gamma and X. Apply the relative construction to adjoin only the generators indexed by the top cell of D^n. The retained lower declarations are unchanged. Consequently the face inclusions send variables to their corresponding variables and preserve written types exactly. This gives an actual compatible family, not merely separate realizations of its strict complexes.

### 7. The remaining bridge for higher-dimensional bases

The locality and literal factorization in Section 3 remain valid when B is an arbitrary ordinary pasting context: all original generators remain in B, and all new variables still end at X. The same auxiliary context is then globular, so its L FULL theorem remains available.

The decisive failure is Lemma 2.1. If B has a positive-dimensional hom cell, the auxiliary context can have a mixed tensor atom between that cell and a positive-dimensional formal sink cell. A CaTT head may have endpoint images that are equal in F(P') but unequal in the Gray model. FULL(P') then cannot provide the term required by (4.4), because no such target Gray cell has been specified. The familiar directed interchanger already exhibits this distinction.

Consequently the module interpretation proved here does not extend to all bases merely by adding more generators to P'. The unresolved assertion is a relative mixed normalization theorem that retains the actual Gray image while comparing arbitrary sink-hom syntax with a CaTT presentation of the Gray hom's word basis.

### 8. Assessment of the named-value-package proposal

Freeness of a strict Gray hom on its tensor-word basis supplies a semantic normal form presentation. FULL on generic arities supplies a comparison between a head and an expression for that head's semantic value, when their lower boundaries have been made identical. These statements do not yet show that adjoining all such named values and comparisons is an acyclic enlargement of the CaTT hom presentation.

The exact additional assertion is closure of the proposed equivalence packages under all dependent operations with their already chosen lower-dimensional boundary transports. Naming a comparison and declining to normalize it again is a valid bookkeeping rule; it does not construct a comparison between two different composites of the named comparisons. Such composites arise when an argument is itself a head application or when the same lower face is reached through two substitutions.

In the sink-over-graph theorem, this closure issue is bypassed by (4.2): every chosen filler is indexed by a coefficient substitution that remains literally fixed, and lower-dimensional naturality determines its later boundary. When the base has positive hom cells, the required w_(H,beta) generally cannot be chosen from strict-image equality. Thus strict word-basis freeness plus generic FULL alone does not establish the proposed package-closure lemma. No counterexample to the package lemma is asserted here; its all-dimensional closure remains unproved.

There is a useful partial refinement for a future proof. For a mixed word with a positive prefix generator theta and an input comparison delta in a later sink hom, the generic prism G(theta,delta) has side faces involving G(partial theta,delta). Those side expressions omit theta, and delta cannot use theta because its zero-source is strictly later. An outer induction on base support can therefore handle these side comparisons; for a two-dimensional theta, their contexts fall under the graph-base theorem above. This does not yet prove substitution compatibility. Comparing a generic normalization after substitution with the normalization of the substituted expression can retain theta in both padding paths. That comparison has the same dimension as the EL assertion under construction, and the support argument does not remove theta from it. No general mixed normalization theorem is claimed on the basis of this partial refinement.

## Part VIII. Why nontrivial cocones do not reduce to globular generators by retracts

### 1. Statement and meaning of retract

Let \(\Delta\) be the finite context

\[
a,b,X;\qquad f:a\to b,\quad p:b\to X,\quad q:a\to X;
\qquad \eta:q\Rightarrow f;p.
\]

It is the lax cocone over the one-arrow pasting diagram. Write \(A=\mathfrak F(\Delta)\) for its free strict Gray-enriched category. Its one-dimensional category is the free category on the three displayed arrows. In particular, \(q\) is a one-edge path and \(f;p\) is a distinct two-edge path.

For a globular set \(G\), let \(M(G)\) be the free strict Gray-enriched category on \(G\). Thus the source and target of each generating \(d\)-cell are generating \((d-1)\)-cells, not arbitrarily specified composites.

**Proposition.** There do not exist strict Gray-enriched functors

\[
i:A\longrightarrow M(G),\qquad r:M(G)\longrightarrow A
\]

with \(r i=\mathrm{id}_A\), for any globular set \(G\), finite or infinite. Consequently \(\Delta\) is not a retract, by context substitutions whose composite is the identity, of a context freely generated by a globular set.

The proposition concerns strict retractions. It does not claim that every homotopy-theoretic resolution or comparison by weak equivalences is impossible.

### 2. A path invariant for every free globular Gray model

For a set \(V\), let \(K(V)\) be the directed graph with vertex set \(V\) and exactly one directed edge \([v,w]:v\to w\) for every ordered pair \((v,w)\), including \(v=w\). Let \(P(V)\) be its free category. A morphism in \(P(V)\) is a finite ordered list of such edges. A generating loop \([v,v]\) is distinct from the identity, so the list retains repeated adjacent vertices.

Regard \(P(V)\) as a strict Gray-enriched category whose homs are discrete strict omega-categories. There is a globular map

\[
G\longrightarrow U P(G_0)
\]

defined as follows:

- a zero-cell \(v\) is sent to \(v\);
- a one-generator \(g\) is sent to the single edge \([s_0g,t_0g]\);
- a generating two-cell is sent to the identity on that edge, since its source and target are parallel one-generators and hence have the same two zero-faces;
- every higher generating cell is sent to the corresponding iterated identity.

Globularity makes the last two clauses compatible with all face maps. The universal property of \(M(G)\) extends this to a strict Gray-enriched functor

\[
\ell_G:M(G)\longrightarrow P(G_0).
\]

The one-cells of \(M(G)\) are the paths of generating one-cells. On such a path, \(\ell_G\) forgets the edge names and retains their ordered sequence of source and target vertices.

Since the target homs are discrete, the existence of any two-cell

\[
\zeta:u\Rightarrow v\quad\text{in }M(G)
\]

implies the equality of paths \(\ell_G(u)=\ell_G(v)\) in \(P(G_0)\). Hence \(u\) and \(v\) have exactly the same ordered list of zero-dimensional vertices, including repetitions, and the same number of generating one-edges. This applies to every two-cell, including composites and whiskered cells; no induction over a selected presentation of that two-cell is needed.

### 3. Proof of the proposition

Suppose \(i,r\) form the asserted retraction. From \(r i=\mathrm{id}_A\), the three vertices \(i(a),i(b),i(X)\) are pairwise distinct. Also \(i(f)\) and \(i(p)\) are nonidentity paths: otherwise applying \(r\) would make \(f\) or \(p\) an identity. Write

\[
i(f)=e_1\cdots e_k,\qquad i(p)=e_{k+1}\cdots e_{k+l},
\qquad k,l\ge1.
\]

The vertex after the \(k\)-th edge of their composite is \(i(b)\).

The image of the cone two-cell is

\[
i(\eta):i(q)\Rightarrow i(f);i(p).
\]

Section 2 shows that the path \(i(q)\) has the same vertex sequence as \(i(f);i(p)\). Splitting it after its \(k\)-th edge therefore gives paths

\[
u:i(a)\to i(b),\qquad v:i(b)\to i(X),\qquad i(q)=u;v.
\]

Applying \(r\) gives

\[
q=r(u);r(v),\qquad r(u):a\to b,\quad r(v):b\to X.
\]

Both factors are nonidentity, because their endpoints are distinct. The one-dimensional category of \(A\) is free on \(f,p,q\). A composite of two nonempty paths has at least two generating edges, whereas \(q\) has exactly one. This is a contradiction. QED.

The same proof works if the orientation of \(\eta\) is reversed. The invariant uses existence of a two-cell in either direction.

### 4. Consequence for an operadic theorem on globular generators

Suppose an independent theorem proves that the comparison

\[
T_L(G)\longrightarrow M(G)
\]

has the globular boundary-lifting property for every globular set \(G\), for example from a cartesian operad comparison and contraction on arities. This theorem does not transfer to the arrow cocone by taking a strict retract of a free globular model: the proposition rules out every such retract.

The cone context is formed by adjoining \(\eta\) with target the composite \(f;p\). A map of globular sets cannot identify a generating one-cell with that two-edge path. Such an identification is instead part of an algebraic pushout or coequalizer in which an attaching map uses composition in the free algebra. Cartesianity controls pullbacks and the unique relabelling of generic terms by generators. It does not, without a separate theorem, imply preservation of a boundary-lifting property under this algebraic pushout or coequalizer.

One may unfold the composite \(f;p\) to a fresh one-generator \(h\) and use a globular two-generator \(\eta':q\Rightarrow h\). Returning to the cone requires imposing \(h=f;p\), or coherently comparing \(h\) with \(f;p\). The former is precisely an algebraic identification by a composite, and the latter introduces another non-globular attaching boundary. Neither operation is an ordinary globular-set substitution. Therefore this unfolding does not by itself extend the globular theorem.

For the full cocone family the hom complexes \(H_i\), and for its relative cylinders \(H_i\otimes(D^n)^\circ\), are strong Steiner as proved in `cocone_notes.md`. Their atom bases are tensor words of actual context variables as proved in `cocone_word_basis_and_base_cases.md`. These structural facts leave a precise further requirement: prove that the L-to-Gray comparison retains the globular boundary-lifting property under the particular computad attachments defining these cones and cylinders, with the prescribed weak boundaries. A theorem for free algebras on globular sets alone does not establish that requirement.

### 5. What this obstruction does not prove

The proposition is not a counterexample to EL or FULL for the arrow cone. It only excludes one proposed reduction to the globular-generator theorem. It also does not exclude a homotopical cellular-resolution proof or a theorem proving preservation of the comparison under suitable computad attachments.

### 6. The same obstruction applies throughout the nontrivial cocone family

If a pasting diagram \(\Gamma\) is not a point, it has a one-dimensional variable \(f:a\to b\) with distinct vertices. In every canonical relative cylinder, choose any zero-dimensional globe basis cell \(c\). The context has distinct generators

\[
q_a^c:a\to X,\qquad q_b^c:b\to X,
\qquad q_f^c:q_a^c\Rightarrow f;q_b^c.
\]

The same proof applies with \(q=q_a^c\), \(p=q_b^c\), and \(\eta=q_f^c\). The one-dimensional category is free on the original one-generators and the endpoint legs; in particular \(q_a^c\) cannot equal a path through \(b\). Therefore no canonical relative cocone cylinder with non-point \(\Gamma\) is a strict retract of \(M(G)\) for any globular set \(G\), in any cylinder dimension \(n\ge0\).

This corollary does not require the arrow cone to be a retract of the larger context. It uses only the displayed two-cell and the indecomposability of its source leg in the larger free one-dimensional category.

### 7. Why using the whole underlying globular set does not repair the reduction

Take \(G=UA\), the underlying globular set of the arrow-cone Gray model, and let \(\epsilon:M(UA)\to A\) be evaluation. The semantic one-cell \(f;p\) gives a single generating one-cell \([f;p]\) of \(M(UA)\). The two semantic one-cells \(f,p\) instead give the two-edge path \([f];[p]\). Their vertex sequences are

\[
(a,X)\qquad\text{and}\qquad(a,b,X),
\]

respectively. Section 2 proves that there is no two-cell in either direction between these one-cells of \(M(UA)\), although

\[
\epsilon([f;p])=f;p=\epsilon([f];[p]).
\]

The generator \([\eta]\) has boundary \([q]\Rightarrow[f;p]\); its target is the one-generator label of the semantic composite, not the two-edge composite of the labels. Hence replacing a computad by its entire underlying globular set does not create the comparison needed to recover composite attaching maps. The evaluation coequalizer must add that identification separately. A globular RLP theorem for \(T_L(UA)\to M(UA)\) concerns cells already present in \(M(UA)\) and therefore cannot supply a lift of this absent two-cell.

### 8. A direct Conduché extension cannot cover the arrow cone

The restriction to globular inputs in the proof cannot be bypassed by finding a suitable discrete-Conduché map from a cone to a free globular Gray model.

**Proposition 8.1.** Let `K` be the free strict Gray-enriched category on the arrow cone
\[
a,b,X;\qquad f:a\to b,\quad q_b:b\to X,\quad q_a:a\to X;
\qquad q_f:q_a\Rightarrow f;q_b.
\]
There is no strict Gray-enriched functor `h:K→MY`, for any globular set `Y`, whose induced functor on the underlying categories of 0- and 1-cells is discrete Conduché.

**Proof.** A discrete-Conduché functor of ordinary categories sends each indecomposable nonidentity arrow to an indecomposable nonidentity arrow. If the image were an identity, lifting that identity would force the original arrow to be an identity. If the image had a factorization into two nonidentity arrows, lifting the factorization would factor the original arrow into two nonidentity arrows.

The underlying 1-category of `K` is free on `f,q_b,q_a`; the 2-generator does not impose an equation on 1-cells. Thus all three arrows are indecomposable and nonidentity. Their images in the underlying 1-category of `MY`, which is free on the 1-cells of `Y`, must be paths of length one.

By formula (4), every 2-cell in `MY` has its source and target in the same path summand. In particular their lengths are equal. But `h(q_f)` would have source `h(q_a)`, of length one, and target `h(f);h(q_b)`, of length two. This is impossible. ∎

The same argument applies to every relative cylinder of this cone, using a fixed 0-cell of the cylinder parameter. It is an obstruction to this proof method, **not** an EL or FULL counterexample.


## Part IX. The raw hom comparison as an ordinary CaTT computad

### Status

This note proves a structural reduction of the remaining enriched comparison problem. It does not prove the relative comparison for an arbitrary strong Steiner Gray hom. In particular, atom preservation of enriched composition is not used as a substitute for the missing comparison theorem.

The reduction adapts the constructor argument of Benjamin–Markakis, *Hom omega-categories of a computad are free*, Proposition 10, to the raw L subtheory. The relevant source is https://arxiv.org/pdf/2402.01611, PDF pages 19–21. Their chosen hom structure is the one induced by literal suspension of CaTT operations. The same paper's introduction distinguishes that structure from other operadic hom constructions; no identification with a different hom structure is needed below.

### 1. The literal suspended CaTT action

Let Delta be any L-context, and let a,b be zero-variables of Delta. Let

\[
X_n=\{t\in L(\Delta)_{n+1}:s_0t=a,\ t_0t=b\}.
\]

The variables a,b are allowed to be equal. The globular structure on X is inherited from raw L syntax.

Every ordinary CaTT head on a pasting context P has its literal suspension on the pasting context Sigma P. This suspended head is a valid L head: the relevant Gray hom of Sigma P is the ordinary free strict omega-category F(P), so the suspended rule has precisely the ordinary CaTT interpretation and support conditions. This is also the primitive single-hom assertion stipulated in the input.

Given a CaTT head H over P and a well-typed tuple sigma of cells of X indexed by the variables of P, form the literal suspended head Sigma H and substitute sigma for its positive-dimensional variables, a for its initial zero-variable, and b for its final zero-variable. This defines an ordinary CaTT algebra structure on X. Its algebra laws are the raw substitution laws, so they hold as literal equalities. Denote this CaTT algebra by X_(a,b)(Delta).

This construction does not assert that all raw L hom terms are suspended CaTT expressions in the originally declared variables. A multi-slice global L head is still present after its arguments are substituted into one hom. Such terms will become additional computad generators.

### 2. Indecomposable means a precise syntactic condition

For n>0, call e in X_n decomposable if it is the value of one ordinary CaTT coherence constructor under the action in Section 1. Equivalently, its outer raw expression is

\[
e=\operatorname{coh}_{\Sigma P,\Sigma B}[\sigma],
\tag{2.1}
\]

where both the generic pasting context and the entire generic type are literal suspensions. The restriction on the type is necessary: a head over a suspended pasting context may have a generic boundary term that itself uses a nonsuspended global head. Such a head need not have the form (2.1).

Every zero-cell of X is declared indecomposable, since ordinary CaTT has no constructor producing a zero-cell. For n>0, an indecomposable cell is simply a cell not satisfying (2.1). This definition concerns raw syntax, not the Gray image.

In particular every declared Delta-variable with zero-endpoints a,b is indecomposable. Many global head applications are indecomposable as well.

### 3. Freeness theorem

**Theorem 3.1.** For every L-context Delta and every pair a,b, there is an ordinary CaTT computad R_(a,b)(Delta) and an isomorphism of CaTT algebras

\[
\operatorname{Cell}_{\rm CaTT}(R_{(a,b)}(\Delta))
\cong X_{(a,b)}(\Delta).
\tag{3.2}
\]

Its n-generators correspond bijectively to the indecomposable n-cells defined in Section 2. It need not be finite even when Delta is finite.

**Proof.** Construct the computad and the evaluation map sigma by induction on dimension. In dimension zero, use X_0 as the set of generators and take sigma to be the identity.

Suppose the construction is complete through dimension n-1 and sigma is an isomorphism through that dimension. For each indecomposable e in X_n, its source and target have unique preimages under sigma. Those preimages are parallel: their lower boundaries have equal sigma-images by globularity, and sigma is injective below dimension n. Adjoin one n-generator g_e with precisely that pair of preimages as its attaching type. Evaluate g_e at e. The free CaTT universal property extends this assignment to sigma in dimension n.

This map is injective on generators. A generator is evaluated at an indecomposable cell, whereas a CaTT coherence expression is evaluated at an expression of the form (2.1). Therefore a generator and a coherence expression cannot have the same image.

For injectivity between coherence expressions, use injectivity of the raw global constructor. An equality

\[
\operatorname{coh}_{\Sigma P,\Sigma B}[\sigma]
=\operatorname{coh}_{\Sigma P',\Sigma B'}[\sigma']
\]

forces equality of the written generic contexts, generic types and substitutions. Literal suspension is injective, so P=P' and B=B'. Restricting the substitutions to positive-dimensional variables recovers the hom substitutions. A simultaneous induction on the finite raw expression trees then recovers equality of their preimages. Same-dimensional arguments have smaller raw trees; lower-dimensional arguments are covered by the dimension induction. Hence sigma is injective.

For surjectivity, an indecomposable e is the image of g_e. If e has form (2.1), every substitution argument in the corresponding hom expression has a smaller raw expression tree. The structural induction supplies preimages for all those arguments. They form a well-typed CaTT substitution, since their boundary equalities hold after sigma and sigma is injective in the lower dimensions. The corresponding CaTT coherence maps to e. This proves surjectivity and completes the induction. ∎

The proof uses only the availability of all suspended CaTT constructors and literal constructor injectivity. It does not require a claim that the unary part of the global operad is itself the original CaTT monad.

### 4. The semantic comparison after this reduction

Let

\[
H_{a,b}=\mathfrak F(\Delta)(a,b).
\]

This is a strict omega-category. The Gray interpretation of a suspended CaTT head is its ordinary strict interpretation. Hence the map from raw L terms to Gray cells restricts to a morphism of ordinary CaTT algebras

\[
q_{a,b}:\operatorname{Cell}_{\rm CaTT}(R_{(a,b)}(\Delta))
\longrightarrow H_{a,b}.
\tag{4.1}
\]

It factors through the strict category freely generated by the ordinary CaTT computad R, with the raw attaching terms interpreted strictly:

\[
\operatorname{Cell}_{\rm CaTT}(R)
\longrightarrow F(R)
\longrightarrow H_{a,b}.
\tag{4.2}
\]

The second arrow can identify many generators and can send higher generators to identities. A proof that H_(a,b) is free on a finite strong Steiner basis does not show that the first arrow in (4.2) has the lifting property of interest, and does not identify the composite with the ordinary strong-Steiner comparison for H_(a,b).

The exact remaining theorem is therefore:

> Under the proposed hypotheses on the enriched presentation of Delta, prove that (4.1) has fillers for every prescribed parallel boundary and every specified target cell of H_(a,b).

This formulation includes all raw L hom terms. It avoids the ambiguity of equating a hom's strict basis with its raw syntactic generators.

### 5. Why R itself is not a strong Steiner presentation

The distinction already appears in a pasting context for which the requested result is known. Take

\[
\Delta=(a,b,c:\star;\ f:a\to b;\ g:b\to c).
\]

Choose literal raw one-terms

\[
p=f;g,
\qquad p'=1_a;(f;g).
\]

They are distinct raw expressions with the same strict path image. Both use all variables of Delta. Over this same generic pasting context, the L coherence rule supplies literal two-heads

\[
u:p\to p',\qquad v:p'\to p.
\]

These heads have three distinct generic zero-variables, so neither is a suspended CaTT head. Thus p,p' are distinct zero-generators of R_(a,c)(Delta), and u,v are distinct one-generators forming a directed two-cycle. There is no one-dimensional relation in a free strict category that removes this cycle.

A unital strongly loop-free basis cannot have such a cycle: its order would have to satisfy

\[
p<u<p'<v<p.
\]

Consequently F(R) is not strong Steiner with its displayed raw-generator basis. On the other hand H_(a,c) is the terminal strict omega-category, freely generated by its single zero-cell. The comparison (4.1) is full and coherent here by the given pasting-context theorem. The example therefore obstructs applying the ordinary strong-Steiner theorem directly to R; it is not a counterexample to the desired enriched theorem.

### 6. What an algebraic matching would have to prove

The word basis of a canonical cocone suggests a reduction of the extra generators of R. There are two kinds of candidates:

1. A non-word head is replaced by a hom expression for its generic Gray value.
2. A word head with a nonvariable argument is expanded over the argument's generic arity, replacing that argument by its proper raw arguments.

For an individually chosen generic reduction over a finite globular context, the finite-globular FULL theorem supplies a comparison with the required literal boundary and identity Gray image. The stipulated invertibility theorem supplies an inverse and higher cancellation witnesses in L. Choosing a generic comparison once and then substituting it is essential: a new unrelated choice after substitution is insufficient for a normalization proof.

Three additional facts are needed before this becomes a proof that (4.1) is a homotopical presentation.

**Exact typed targets.** Every proposed replacement must have the same literal source and target as the generator being reduced. An expression for the same strict Gray cell may have different raw boundaries. Its correction cells must be included in the reduction, with an explicit termination argument.

**Treatment of substituted comparisons.** A generic correction eta_t[sigma] need not equal a separately selected correction eta_(t[sigma]). A rule indexed only by the outer head and its literal substitution avoids this discrepancy for a nonvariable root. Substitution into a generic variable changes that root and requires a separate argument. This is relevant when a boundary variable is sent to a composite attaching term of Delta.

**Closure of the equivalence data.** Pairing a generator with one directed comparison does not by itself give an acyclic attachment in ordinary CaTT. The inverse and all cancellation data must be accounted for. In L they may be composite expressions using further nonsuspended heads, hence further generators of R. One must either supply an acyclic presentation for the entire package, or give a normalization induction that handles those further heads without invoking the very lifting property being proved.

Semantic atom preservation does not verify these three facts. It says that enriched composition sends designated tensor basis elements to designated target basis elements. It does not determine the literal types or reductions of the extra generators of R.

## Part X. What the literature supplies and what still needs proof

Part IV now establishes the missing algebraic prerequisite: L is a normalized globular operad over the cartesian strict Gray-enriched monad M. Batanin–Cisinski–Weber's multitensor lifting theorem therefore produces an algebraic enrichment in algebras for L's unary part. The relevant statements are Definition 3.4 and Proposition 3.6, Lemma 5.21, and Theorem 7.3 of *Algebras of higher operads as enriched categories II*, arXiv:0909.4715v2, [primary text](https://arxiv.org/pdf/0909.4715).

That result does not settle Q3. Corollary 7.16 and Proposition 8.5 identify the lifted relative contraction at **free unary-algebra inputs**. A hom computad with a generator attached to a composite boundary is not such an input. To use the collapsed joins, tensors, and separated pushouts in Parts III and VI, one still needs a theorem that this particular lifted multitensor and these computadic attachments preserve the required comparison.

The full unary syntax also must not be identified silently with the suspended-arity CaTT fragment. A head indexed by several zero-dimensional intervals can be substituted with identity terms on some intervals. Its raw head remains indexed by the original arity. Part IV deliberately proves cartesianness without deleting such heads. Part VII gives an exact interpretation accounting for them when at most one hom factor along a path is nondiscrete. The same proof does not apply when two such factors can compose.

One direct normalization attempt expands a mixed head over the wedge of its input arities, uses FULL on that ordinary pasting context, and substitutes the actual inputs. Its generic expansion can be given exact boundaries by padding with lower-dimensional comparisons. But those padding comparisons remain actual L-terms after substitution; replacing them by unrelated chosen hom comparisons can leave a same-dimensional loop. Assuming EL for that loop while proving EL in that dimension is circular. Retaining a designated comparison together with each named head avoids one repetition, but a proof must still show that every higher operation acts coherently on those designated comparisons. That preservation statement is not established here.

The published strictly-unital rehydration theorem does not supply the missing arbitrary-context statement: Finster–Reutter–Rice–Vicary, *A Type Theory for Strictly Unital ∞-Categories*, Theorem 52, explicitly assumes a pasting context. [Primary text](https://arxiv.org/pdf/2007.08307). Likewise, a syntactic cone or cylinder construction is not a proof that all terms in its context satisfy relative Gray coherence.

Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for Higher-Dimensional Path Types*, arXiv:2501.11620v3, constructs naturality for upward-closed sets with depth at most one in the context and in the term; its introduction explicitly excludes greater depth. Its cylinder and cone composition constructions do not assert arbitrary-depth mixed dependent naturality for L. [Primary text](https://arxiv.org/pdf/2501.11620).

Benjamin–Champin–Markakis, *Computads with invertible generators for weak ω-categories*, arXiv:2606.30254, supplies full presentations of invertibility data and a coreflection to ordinary computads preserving the generated weak categories. This is useful for writing the equivalence data required in Part IX. It does not by itself establish that all proposed elimination steps preserve the required comparison. The related paper of Fujii–Hoshino–Maehara, *ω-equifibrations between strict and weak ω-categories*, explicitly leaves the essential uniqueness of the relevant walking-equivalence witnesses beyond its scope in its introduction. Accordingly, neither paper is used as an acyclicity theorem for those elimination steps. [Marked-computad text](https://arxiv.org/pdf/2606.30254), [equifibration text](https://arxiv.org/pdf/2511.09849).

Campion’s Theorem 4.21 proves contractibility of the relevant subdivision posets for torsion-free complexes. Theorem C/Corollary 5.12 gives preservation of specified pushouts when the strict categories in the square are free on torsion-free complexes. These are results about ordinary strict and weak higher categories. Their use for L still needs a comparison between the particular two-tier syntax and weak Gray enrichment. [C]

Campion’s tensor paper constructs the weak Gray tensor using suitable sites, including strong Steiner complexes. Chanavat extends the pasting theorem to directed complexes with frame-acyclic molecules and gives a monoidal result in Theorem 3.29. Neither cited statement itself identifies the term model of L on arbitrary computads. [C⊗; Ch]

Three more recent papers give relevant semantic structure. Gepner–Heine define strict oriented Gray-categories in Definition 3.5.1 and obtain weak-to-strict oriented localizations in Remark 3.5.4. Their Street–Roberts paper develops Steiner presentations and geometric models, and their colimits paper develops oriented colimits. These provide a possible setting for the missing comparison theorem. They do not make a proof that this L-term model realizes the required free weak oriented presentation unnecessary. [GH1–3]

In particular, the safe pushout statement used here is Campion’s own theorem with its torsion-free hypotheses. The broader wording of [GH2, Proposition 2.6.9] cites Campion’s Theorem C, whose stated hypotheses include that restriction. This document does not use an unrestricted version of that pushout statement.

Mikhail’s construction concerns CaTT cones and higher morphisms between cones; it is not a proof of the missing relative Gray coherence statement. [M]

### References

- **[S]** Richard Steiner, *Omega-categories and chain complexes*, Homology, Homotopy and Applications 6(1), 2004. [Primary text](https://arxiv.org/pdf/math/0403237). Relevant statements: Example 3.10; Theorems 5.6, 5.11, 6.1, 7.1 and 7.3.
- **[AM]** Dimitri Ara and Georges Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv:1607.00668v4. [Primary text](https://arxiv.org/pdf/1607.00668). Relevant statements: Proposition 3.15, Corollary 6.21, Propositions A.3 and A.8.
- **[AGOR]** Dimitri Ara, Andrea Gagna, Viktoriya Ozornova and Martina Rovelli, *A categorical characterization of strong Steiner ω-categories*, arXiv:2204.12962v2. [Primary text](https://arxiv.org/pdf/2204.12962). Relevant statements: Proposition 1.23, Definition 1.24, Propositions 2.4–2.5, Theorem 2.30.
- **[C]** Timothy Campion, *An (∞,n)-categorical pasting theorem*, arXiv:2311.00200v1. [Primary text](https://arxiv.org/html/2311.00200v1). Relevant statements: Theorem C, Theorem 4.21, Theorem 5.11, Corollary 5.12.
- **[C⊗]** Timothy Campion, *The Gray tensor product of (∞,n)-categories*, arXiv:2311.00205v1. [Primary text](https://arxiv.org/html/2311.00205v1). Relevant statements: Examples 2.2 and 3.2, Section 3.
- **[Ch]** Clémence Chanavat, *A strengthened (∞,n)-categorical pasting theorem*, arXiv:2603.22242v2. [Primary text](https://arxiv.org/html/2603.22242v2). Relevant statement: Theorem 3.29.
- **[M]** Thomas Jan Mikhail, *A type-theoretic definition of lax (∞,∞)-limits*, arXiv:2412.13310v2. [Primary text](https://arxiv.org/html/2412.13310v2).
- **[GH1]** David Gepner and Hadrian Heine, *Oriented Category Theory*, arXiv:2510.10504v2, revised June 15, 2026. [Primary text](https://arxiv.org/html/2510.10504v2). Relevant statements: Remark 3.1.2, Definition 3.5.1, Remark 3.5.4.
- **[GH2]** David Gepner and Hadrian Heine, *An Oriented Street–Roberts Conjecture*, arXiv:2606.29373v1. [Primary text](https://arxiv.org/html/2606.29373v1). Relevant section: 2.6.
- **[GH3]** David Gepner and Hadrian Heine, *Colimits in Oriented Category Theory*, arXiv:2608.02592v1. [Primary text](https://arxiv.org/html/2608.02592v1). Relevant sections: 3.2 and 4.3.

## Part XI. Reproducible checks

The evidence archive needs Python 3.10 or newer and the standard library. From its extracted directory, run:

```bash
python3 verify_obstruction.py
python3 verify_cocone_homs.py
python3 verify_strict_cylinder_quotients.py
```

All three programs were run successfully. The first two write JSON beside their scripts; the third writes `strict_cylinder_results.json` in the working directory unless its output argument is supplied. The archive also includes the input problem, this report, the new standalone proof notes, and a SHA-256 manifest.

### The obstruction certificate

The first program checks all 17 strict basis vectors and all 17 basis vectors of the linearized Gray hom. It verifies the chain equations, augmentation, unitality, strong incidence orders, the actual boundary table of the top generator, and the different table of its Steiner atom. It also enumerates the five nonidentity local 2-cell paths from the relevant parallel-path graph and its single possible nonidentity 3-cell rewrite. There is no rewrite from A to B.

The program validates the finite calculations used in Part II. The mathematical identification of those calculations with the free Gray hom is the universal-property and generator argument in Part II, rather than a claim that the program implements the whole type theory.

### The cocone and cylinder checks

The second program enumerates every ordered rooted tree with at most six edges: the counts by size are 1, 1, 2, 5, 14, 42 and 132, totaling 197. It interprets each tree as a Θ-shaped pasting scheme and checks:

| Calculation | Number checked |
|---|---:|
| Pasting complexes | 197 |
| Total duals | 197 |
| Cone/join sign identities | 197 |
| Initial cone complexes | 197 |
| Cocone hom complexes | 625 |
| Hom tensor cylinders, n = 0,…,4 | 3,125 |
| Independently built recursive cylinder complexes | 3,125 |
| Explicit isomorphisms between the two cylinder constructions | 3,125 |
| Original Gray hom complexes | 804 |
| Gluing with other distinguished degree-zero basis vectors | 198 |

For these complexes it checks d² = 0, compatibility of augmentation, unitality, disjoint opposite atomic rows, and acyclicity of the strong incidence relation. The largest basis has 711 vectors; the largest hom dimension is 10.

For the interval over α:f⇒g, the corrected prism has 21 basis vectors, distributed as 6, 9, 5 and 1 in hom degrees 0, 1, 2 and 3. Removing the mixed term M from its top differential leaves

\[
d^2(q_\alpha\otimes e)
=gB-fB+\alpha q_b^1-\alpha q_b^0\ne0.
\]

The checker rejects this omission. These are bounded verification results. The assertions for every Γ and every n in Part III rest on the general gluing and tensor proofs.

### Complete atom tables in collapsed joins

The third program constructs the full join, constructs its quotient by collapsing the parameter to one vertex, independently constructs the quotient from the displayed differential, and compares all surviving atom tables. It checks 197 pasting shapes for Γ against five globe parameters and nine additional pasting parameters:

| Calculation | Number checked |
|---|---:|
| Globe-parameter pairs | 985 |
| Additional pasting-parameter pairs | 1,773 |
| Joins and their corresponding strict quotients | 2,758 of each |
| Mixed atoms | 174,122 |
| Full-table rows, including collapsed parameter atoms | 837,568 |

The largest quotient has 131 basis vectors and dimension 11. Every quotient passes the chain, augmentation, unitality, disjoint-row, and strong incidence checks. Every mixed atom has its zero-source in Γ and its zero-target at the new apex. These checks validate the formulas in Part VI; the general theorem follows from its proof.

## Part XII. Exact unresolved obligations

1. **The main sufficient condition.** Prove or refute EL for every finite L-context whose strict quotient has the specified strong Steiner basis. Part IV settles all finite globular contexts; Part VII settles a class of composite-boundary attachments across a directed cut. Part II proves that the general statement cannot be justified simply by asserting that every Gray hom is strong Steiner.

2. **The remaining cocone cases.** Prove that every L-term in the genuinely mixed presentations of Part III can be compared, with its prescribed boundary and identity semantic image, to a CaTT expression in the word basis of Part V. This would combine with the supplied CaTT theorem and Part I to establish EL and FULL for the whole family. Part VI proves that every canonical relative cylinder meets Q1's strong strict-quotient hypothesis; Part VIII rules out a direct globular retract or discrete-Conduché reduction. Part VII proves EL and FULL for all one-dimensional Γ and all n, and for n=0 when higher original generators are confined to the final suspension. The specific cases Γ=ΣD¹∨ΣD⁰ at n=0 and Γ=ΣD¹ at n=1 remain unproved.

3. **The homotopicality characterization.** Specify and prove the comparison between the free L-model and the intended weak oriented/Gray-enriched structure, and then prove that the relevant weak equivalence of units is equivalent to the required term-lifting property. Naming the unit condition does not prove the equivalence or yield a finite test.

Q2 is resolved under the supplied invertible-witness premise. The new globular, directed-cut, and collapsed-join theorems are complete results. They do not supply the requested full resolution of Q1 or of Q3 for every Γ and every n.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial.**
- Q2 is resolved under the stated premises. Free Gray-enriched categories are generated by variables, identities, hom compositions and universal tensor cells. Identity-image EL below d gives FULL in dimension d.
- New all-dimensional sufficient tests for Q1: FULL and identity-image EL hold on every finite globular context, and on strong-Steiner computads obtained from a graph by adding generators across one directed cut, composite attaching boundaries allowed.
- Q3 holds in all dimensions for relative cylinders over one-dimensional Γ, for every Γ = ΣΘ at n = 0, and at n = 0 when higher generators lie in the final suspension.
- Open: the general strong-Steiner condition, and the mixed cocone cases with composable positive-dimensional hom cells. Examples: Γ = ΣD¹ ∨ ΣD⁰ at n = 0, and Γ = ΣD¹ at n = 1.

- *Scripts.* The evidence zip is in `tools/researcher-checks/gray-catt-relative-coherence-evidence.zip`. I copied it to a separate run directory and ran three scripts with `python3 -B` from there; all exit 0.
  - `verify_obstruction.py`: the 17-variable context whose strong-Steiner strict quotient does not give Steiner Gray homs (`actual_hom_not_isomorphic_to_nu_lambda: true`).
  - `verify_cocone_homs.py`: atom tables of the canonical cocone homs.
  - `verify_strict_cylinder_quotients.py`: strict quotients of the relative cocone cylinders are strong Steiner; the largest has a basis of 131 and dimension 11.
- *Checked at argument level.* Part I: the tensor generation theorem (via Steiner 7.1, 7.3 and the tensor basis formula) and the free-model generation theorem. The EL ⇒ ELid upgrade uses the stated invertible-witness premise, and the response flags that dependence. For Parts IV (globular theorem) and VII (one-cut comparison) I read the structure but did not re-derive them in full.
- *Consequence for S37(e′) (unitality of the transposed cocone context).* The covered cocone families are listed above. The remaining cases are mixed computadic contexts. A strict retract or discrete Conduché map onto the globular case is impossible (Part VIII), so a new comparison argument is needed. Whether to pose a follow-up is up to ORPH (owner of S37(e′)), under standard 11.
