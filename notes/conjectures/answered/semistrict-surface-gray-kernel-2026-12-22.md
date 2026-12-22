# Which strict laws can a Gray-enriched variant of CaTT absorb definitionally?

## 1. Setting

**CaTT** is Finster–Mimram's type theory for weak ω-categories (*A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv:1706.02866).
- Contexts are finite computads, written as lists of typed variables.
- Types are ⋆ or `t →_A u`.
- Terms are variables or `coh_{Δ, A}[σ]`, where Δ is a pasting context (`Δ ⊢ps`), A = `t →_B u` is a type over Δ, and σ : Γ → Δ is a substitution.
- The rule for `coh` has a side condition on (Δ, A) alone. There is no definitional equality: types are compared syntactically.

**The Gray variant CaTT_G.**
- Every pasting context decomposes uniquely as Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ over objects a₀, …, aₙ, with each Θᵢ a pasting context of lower dimension.
- Let 𝔉(Δ) be the free category on Δ enriched in strict ω-categories with the lax Gray tensor. Its homs are 𝔉(Δ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), with ν, λ as in Steiner (*Omega-categories and chain complexes*, Homology Homotopy Appl. 6, 2004) and ⊗ the Steiner / Ara–Maltsiniotis tensor (Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, Mém. SMF 165, 2020). For an arbitrary finite computad Γ, 𝔉(Γ) is the free such enriched category on Γ.
- Every well-typed term t over Γ has an image ⟦t⟧ ∈ 𝔉(Γ): a variable goes to its generator, and `coh_{Δ,A}[σ]` goes to σ_*(c) for the cell c ∈ 𝔉(Δ) named by the side condition below.
- CaTT_G has CaTT's syntax and rules, with the `coh` side condition read in 𝔉(Δ). The head (Δ, t → u) is accepted iff one of:
  - (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, where τ_Δ is the total cell (the tensor of the composites of the Θᵢ); then c = τ_Δ;
  - (coherence, variable form) ⟦t⟧ = ⟦u⟧, and t and u each use every variable of Δ (together with their type); then c is the identity on ⟦t⟧.
- In 𝔉, composition is strictly associative and unital, and **interchange inside one hom is strict**. The interchanger of two cells in *adjacent* homs (composable along a 0-cell) is a non-invertible generator. Example: over Δ = ΣD¹ ∨ ΣD¹, with α : f ⇒ f′ : a₀ → a₁ and β : g ⇒ g′ : a₁ → a₂, the coherence of type (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β) is accepted, its reverse is not, and no term at all has the reverse type.

**Words and binary semistrict surfaces.** *Words* over a pasting context are terms built from variables, identities, vertical composition and whiskering (CaTT_G has no horizontal composite of positive-dimensional cells in adjacent homs). Consider the laws:
- A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z), for every k;
- U: 1 ∗ₖ x = x = x ∗ₖ 1, and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b;
- I_j: interchange along j-cells, in whiskering form: for j-composable cells a, b of dimension > j, (a ∗ⱼ s b) ∘ (t a ∗ⱼ b) = (s a ∗ⱼ b) ∘ (a ∗ⱼ t b), with s, t the source and target one dimension below and ∘ composition along them, together with the analogous laws for cells of unequal dimension.

Write **I⁺** for the family I_j with j ≥ 1 (interchange inside a hom) and **I₀** for interchange along 0-cells (across objects). For a set S of laws, **≈_S** is the smallest congruence on terms and types, stable under well-typed substitution (Γ ⊢ σ : Δ), containing:
- (i) w ≈ w′ for all words w, w′ over a pasting context that are equal in the free algebra (globular set with composites and identities) satisfying exactly the laws in S;
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted.

In (i) the two words need not have literally the same type: for example (f ; g) ◁ β ≈_{A} f ◁ (g ◁ β), although their sources (f ; g) ; h and f ; (g ; h) differ. Write **≈ʳ_S** for the smaller relation in which (i) and (ii) are restricted to *raw-parallel* words, those whose types are syntactically equal. Then ≈ʳ_S ⊆ ≈_S. For raw-parallel words, equality in the free algebra with A and U forces equal bracketing below the top cut, so ≈ʳ_{A,U} only ever reassociates top composites; ≈_{A,U} also reassociates whiskerings and composites at lower cuts.

**Conservativity.** CaTT_G + ≈_S is CaTT_G with the conversion rule "from Γ ⊢ t : A and A ≈_S B infer Γ ⊢ t : B". It is *conservative in Γ* if every CaTT_G-type over Γ inhabited in CaTT_G + ≈_S is inhabited in CaTT_G.

## 2. What is known

1. **I₀ is never conservative.** Over ΣD¹ ∨ ΣD¹, ≈_{I₀} identifies (f ◁ β) ; (α ▷ g′) with (α ▷ g) ; (f′ ◁ β), so the accepted interchanger converts to the reverse type, which CaTT_G leaves empty. Hence every S ∋ I₀ fails in dimension 3.
2. **Full image equality is not conservative.** Let ≡_𝔉 identify terms with equal images in 𝔉(Γ). In the context Σ(x, a : 1ₓ → 1ₓ) (objects s, t, an arrow f : s → t, a 3-cell z : 1_f → 1_f), the suspension of the Eckmann–Hilton braid E(a, a) and the suspension of 1_{a∗a} are parallel 4-terms with equal 𝔉-images that no 5-term joins in either direction. The two are not ≈ʳ_{A,U,I}-equal in CaTT: a weight model separates them. Whether the wide relation ≈_{A,U,I⁺} identifies them is part of Q1.
3. **Pasting contexts.** In a pasting context, any two parallel terms with equal 𝔉-images are joined in both directions by coherences (variable form). Hence every ≈_S whose clause (i) holds in 𝔉 is conservative at every pasting context, in particular ≈_{A,U,I⁺}.
4. **Over CaTT.** Strict units (Catt_su; Finster–Reutter–Rice–Vicary, *A type theory for strictly unital ∞-categories*, LICS 2022, arXiv:2007.08307) and strict units and associativity (Catt_sua; Finster–Rice–Vicary, arXiv:2302.05303) are conservative on pasting contexts. Rice's thesis (arXiv:2502.17068) recovers CaTT terms from strict ones on pasting contexts.
5. **Dimension 3, semantically.** Every tricategory is triequivalent to a Gray-category, whose homs are strict 2-categories and whose interchange across objects is weak (Gordon–Power–Street, *Coherence for tricategories*, Mem. AMS 117(558), 1995; Gurski, *Coherence in Three-Dimensional Category Theory*, CUP 2013). That is the semantic analogue of absorbing A, U and I⁺ while keeping I₀ weak, but with invertible I₀ and in dimension 3 only.
6. **Image equality in low dimensions and in homotopical contexts (proved, unpublished).** Let ≡_𝔉 identify terms with equal 𝔉-images; it contains ≈_S for every S ⊆ {A, U} ∪ I⁺ (with clause (i) in the wide form), because 𝔉 is strictly associative and unital and each hom is a strict ω-category.
   - In every finite context, any two parallel CaTT_G-terms of dimension ≤ 2 with equal 𝔉-images are joined, in both directions, by CaTT_G-terms whose images are identities.
   - For a finite context Γ, the same holds in every dimension iff the strictification unit η_Γ : A_Γ → R𝔉(Γ) (from the free CaTT_G-algebra on Γ to the underlying algebra of 𝔉(Γ)) is a homwise weak equivalence of ω-categories in the sense of Fujii–Hoshino–Maehara (*ω-weak equivalences between weak ω-categories*, arXiv:2303.14907), fixing objects. This holds, for example, when the source and target of every variable of Γ are variables (loops allowed), and when Γ is obtained from a directed graph by adding generators across one directed cut and presents a strong Steiner complex. It fails in Σ(x, a : 1ₓ → 1ₓ) in dimension 4 (item 2).
   - Joining cells below dimension n give conservativity through types of dimension n, by whiskering a term along the joining cells one boundary level at a time; conversely, conservativity of ≡_𝔉 at Γ forces the joining cells. Hence CaTT_G + ≡_𝔉, and so CaTT_G + ≈_S for every S ⊆ {A, U} ∪ I⁺, is conservative in every finite context for types of 3-cells and below, and in every dimension in every context where η_Γ is a homwise weak equivalence.
   - **So a counterexample to Q1 must be a type of dimension ≥ 4 (a type of 4-cells or higher) over a context where η_Γ is not a homwise weak equivalence**, such as a context with a cell whose source and target are the same composite, or with an identity in a boundary. In such contexts ≡_𝔉 can fail (item 2) while the binary relations may still be conservative.
7. **Effective witnesses.** Wherever ≈_S is conservative in every finite context and the S-free word problem is decidable, enumerating finite CaTT_G derivations and checking each gives a terminating procedure that returns a kernel inhabitant of any ≈_S-inhabited type, with a total recursive bound.

## 3. Questions

**Q1 (main).** Is CaTT_G + ≈_{A,U,I⁺} conservative over CaTT_G in every finite context and every dimension? Give a proof, or a counterexample in some finite context. (≈_{A,U,I⁺} is the relation with clause (i) for all words, not only raw-parallel ones; a proof for it covers ≈ʳ_{A,U,I⁺} too.)

**Q2.** Determine the maximal conservative binary surfaces over CaTT_G in every finite context and dimension: for which sets S of laws drawn from A, U, I₀ and the individual I_j (j ≥ 1) is CaTT_G + ≈_S conservative? (By item 1, any S containing I₀ fails; by downward closure in S, it suffices to find the maximal S.) If the answer to Q1 is negative, identify the first failing j and dimension, and say whether every S ⊆ {A, U} ∪ {I_j : j ≥ j₀} is conservative for some j₀.

**Q3.** For each conservative S found, give an algorithm that computes, from a CaTT_G + ≈_S derivation of Γ ⊢ t : B, a CaTT_G term of type B, with a complexity bound better than the generic one of item 7 if possible (for example, a normalization or "rehydration" procedure in the style of Rice's thesis extended to arbitrary finite contexts).

**Fallback (only if Q1 and Q2 are out of reach).** Settle Q1 for S = {A, U}: is CaTT_G + ≈_{A,U} conservative in every finite context and dimension? If only the raw-parallel relation ≈ʳ_{A,U} can be handled, say so. A proof independent of the method of Q1 is welcome even if Q1 is answered.

## 4. What counts as an answer

A proof or counterexample valid in every finite context and every dimension. By item 6 only types of dimension ≥ 4 over contexts where η_Γ is not a homwise weak equivalence remain; an argument may restrict to those. Degree-by-degree results are welcome as supporting evidence but not as the main answer. Either form of the coherence side condition (the variable form above, or the form requiring full support in the Steiner bases) may be used if stated; results for both are most useful.

# Responses (received 2026-12-22)

*Six parts, filed in the order: analysis (diagonal braid, bounds, classification), wide A,U, exchange, associative, overlap. Evidence: `tools/researcher-checks/semistrict-surface-2026-12-22/` (`semistrict-surface-gray-kernel-braid.ktt`, `semistrict-surface-gray-kernel-check.py`). Cross-references in the text to "the companion", "the A,U note", "the exchange note", "Two orders of a shared boundary" etc. are to the parts below.*

---

## Part: analysis

### Wide units and the diagonal braid

## Answer and scope

**Q1 is false. The first inner cut is 1 and the first failing type dimension is 5.** More generally, for every $j\ge1$, already $U,I_j$ fail in dimension $j+4$. Thus no tail of inner interchanges works with units, even without associativity. The example and separation work for both support rules. The lower bound and positive results below use the variable rule.

The companion *Wide associativity and units by separate composition cuts* proves the fallback in all dimensions, including the return at compound attaching maps. It also proves the dimension bound used below. The classification in §4 uses the immediate-face reading of the exchange rule and specifies the convention on applied coherences.

## 1. An explicit raw term

Use local dimensions, then suspend $j$ times. Thus a local object is a global $j$-cell and local horizontal whiskering uses cut $j$. Take a globe with top $x$, put $e=1_x$, and adjoin $a,b:e\Rightarrow e$. We will identify the two generators only after constructing a raw term. Write $;$ in execution order, $h=e;e$, and
\[
 R,L:h\Rightarrow e,\qquad D:e\Rightarrow h
\]
for the right and left unitors evaluated at $e$, and the backwards right unitor evaluated there. Use separate generic right and left unitor heads over an arrow. Put
\[
 X_a=a\mathbin{\triangleright}e,\qquad Y_b=e\mathbin{\triangleleft}b .
\]
Both are endomorphisms of $h$. The following instructions specify the heads, including where to form them. A double arrow in the instructions supplies a local 3-cell in either required direction, chosen independently.

* Over the generic 2-disc $c:p\Rightarrow q$ take the coherence
  \[
  R_p;c\ \longleftrightarrow\ (c\triangleright 1);R_q .
  \]
  Use its left analogue too. These faces literally agree in type, have equal strict value and use the whole disc. At the scalar they give $R;a\leftrightarrow X_a;R$ and $L;b\leftrightarrow Y_b;L$.
* Over the local point take $R\leftrightarrow L$ and $D;R\leftrightarrow 1_e$. They are parallel there. By composing and whiskering the first comparison with the left analogue, obtain $R;b\leftrightarrow Y_b;R$.
* Over the two horizontally adjacent 2-discs take the usual exchange between the two orders of the whiskered steps. Specialize to obtain $X_a;Y_b\leftrightarrow Y_b;X_a$. This is an inner square. Its strict image is the identity on the full paste.
* Use only binary pastes, ordinary binary associators and unitors in both orientations, and whiskering of comparisons. These structural comparisons are taken on the generic string or disc, respectively.

Here is the complete path up to the indicated rebracketings. Write $P(a,b)=a;b$. A link through a subexpression uses its surrounding whiskers.
\[
\begin{aligned}
 P(a,b)&\leftrightarrow 1_e;(a;b)
 \leftrightarrow (D;R);(a;b)
 \leftrightarrow D;(R;(a;b))\\
 &\leftrightarrow D;((R;a);b)
 \leftrightarrow D;((X_a;R);b)
 \leftrightarrow D;(X_a;(R;b))\\
 &\leftrightarrow D;(X_a;(Y_b;R))
 \leftrightarrow D;((X_a;Y_b);R)\\
 &\longrightarrow D;((Y_b;X_a);R).
\end{aligned}
\]
Follow the prefix backwards with the events in the opposite order, moving $Y_b$ past $R$ first in the *forward* prefix for $P(b,a)$, then $X_a$. This gives $E(a,b):P(a,b)\to P(b,a)$. Fix left-associated binary composition of the links. All these heads are on single outer hom arities after suspension. In particular even the full-support test sees the whole ordinary generic cell in each case.

## 2. Why the wide calculation works

Only U and the specified exchange are needed.

1. Generic unitors, their backwards versions, and the exchange are identities by (ii). For the exchange use $I_j$. In particular $R,L,D$ all convert to $1_e$. The head over the point comparing $R,L$ now has, by congruence in its generic type, the type of the endo head on $1_e$. That head collapses by (ii). The same calculation applies to $D;R\leftrightarrow1_e$.
2. **Before specializing** the naturality head, its left face converts to $c$ by (ii) on the unitor and the temporal unit. Its right face converts to $c$ by those rules and the wide equation $c\triangleright1\approx c$. The common type converts to the type of $c$. Thus the head is congruent to the endo head on the disc variable, which is its identity by (ii). The argument works on the other side and in reverse. This is where literal equality of types would block the proof.
3. One must still handle the rebracketings. **With A**, their generic heads collapse directly by (ii). **Without A**, a generic associator need not collapse. The following detail supplies the requisite higher cell instead.

For the third step, work in the converted theory. Every rebracketing displayed above contains $D$ or $R$, each convertible to a temporal identity. A generic associator with one factor an identity, compared to the identity on the resulting two-factor string, has a local 4-cell in either direction **in the surface**. Indeed specialize first on the arity of the remaining two composable 2-discs. The two 3-terms are parallel by U and have the same strict value. Take the coherence at that converted type. The common value uses both discs, including for full support. Substitute the actual two factors. This also works if both surviving factors later specialize to identities. Use the same argument for any binary unitor at a converted identity. In matching a particular associator to this application, use congruence on its whole tuple, including the entries $h\approx e$, $X_a\approx a$, $Y_b\approx b$. Thus the two surviving arguments can be supplied as a literally composable pair. Every lift is performed before the possibly nongeneric substitution.

To see explicitly that this suffices, every vertex up to the exchange converts to $a;b$, every vertex on the other side to $b;a$, and these convert by the specialized exchange equation and wide U. A whiskered replacement of a link by an identity lifts one dimension by whiskering the comparison by the fixed factors. Identity preservation in U turns the resulting whiskered identity into the identity on the whole vertex. The successive links in a composite can be changed one at a time, using binary whiskering of 4-cells and composition. U reduces the composite of identities. No equality between two parenthesizations of three surviving nonidentity factors is used. Hence on the diagonal we get a surface 4-cell
\[
                   E(a,a)\longrightarrow 1_{a;a}.
\]
With A the two ends are even definitionally equal. This argument uses the surface rule allowing a head with a surface-typed generic type. For the A case all the equality calculations can be done using raw heads.

## 3. Separation at the very same boundary

Here is a model proof independent of the particular writing of the braid. In global dimension $n=j+2$ interpret cells as finite lists of colours, in dimension $n+1$ as colour-preserving bijections of positions, above that by identities only, and below $n$ by singletons. It is a model of the **raw** kernel. We recall the verification because a word problem in the strict image cannot separate the terms.

Project each generic Gray value to its ordinary strict value by tensor-to-product. On a tree this is a tuple recursively over the columns traversed. A strict $n$-cell uses an ordered collection of generating $n$-positions, with concatenation at the temporal cut. Use those positions to concatenate input lists, choosing any fixed order for other generic heads. A generating $n+1$-cell relates two positions. In each class joined by such cells, modulo the equalities between parallel bijections forced by $n+2$-cells, the generating transport is a string. Each strict $n$-cell uses at most one position per class, and the two $n$-faces of any higher cell use the same classes. To check these assertions, desuspend in each column of the ordinary free hom product until the positions are objects. In a tree its successive object pairs have a string of parallel edges linked by 2-cells given by the objects and edges of the desuspended column. The 2-cells force their bijections equal. An object selects just one position there. Reassembling products keeps the columns separate. Equivalently, in dimension zero use the whole connected tree as one class, then pass to disjoint classes in the individual columns at each suspension.

Give the entries at one position per class distinct temporary colours, disjoint across classes, transporting them along those bijections. Evaluate an $n+1$-head by matching temporary colours on its two boundary lists. The preceding facts guarantee existence and uniqueness. This is independent of temporary names and commutes with every recolouring. For an $n+2$-head the two bijections agree since both preserve the distinct temporary colours. Higher heads are forced. This verification is inductive on formation, using additivity of strict generating counts under substitution and evaluation of a head on its argument tuple. At $n$ use temporal order for binary composition. The chosen matching for an identity fixes every position.

On two distinct singleton colours the value of $E(a,b)$ must exchange the two positions. Recolour them alike. The underlying exchange persists, whereas the identity fixes both positions. Neither orientation has a raw filler. The final finite context has only the $j$-globe and one extra scalar. In particular the obstruction does not use an object-level Gray exchange.

### Which braid?

The problem's description by source and target does not prescribe a constructor tree. The binary writing above collapses for $A,U,I_j$. For the writing with a single unbiased five-input outer composite the answer to the **definitional** question is no, even wide. Give a term of dimension $n+1$ the sum of weights of its arguments of that dimension, plus one for an arity of five temporal $n+1$-discs. Take natural-number weights, singletons below and unique fillers above. The binary operations add contributions and identity has weight zero. The laws hold by commutativity and the unit of addition. A head collapsed by (ii) in this dimension has no $n+1$-slot, since its tag is an identity on the tree, with support of dimension at most $n$. The weight ignores the generic type, so head congruence preserves it. At every assignment this separates the five-input writing from the identity. The unbiased paste itself compares to the corresponding bracketed paste by the generic string coherence. Definitional separation of a specified spelling is different from separation by absence of a higher inhabitant.

## 4. Bounds and decision regions

For $I_0$ the two walks of the directed Gray square give the reverse 3-type by conversion. No raw reverse exists by the directed square. Through dimension two every type inhabited after conversion has an ordinary strict witness by projection. An ordinary edge path lifts by composing edges, and an ordinary 2-path lifts as a string of whiskered generating steps, fitting the intermediate 1-path writings by coherences over their flattened lines. Thus three is sharp.

Without $I_0$, for types through dimension $j+3$ when the least exchange is $I_j$, only the wide A,U equations are needed. The rank argument in the companion proves this assertion. In particular the lower bound is four **inclusive** for Q1. Combining the bounds gives the following results.

### Q2

For precision I read the two unequal cases of the stated one-step law with $k=\min(|a|,|b|)-1$ as the common cut of execution, using the iterated $k$-faces of the higher argument. For (ii) I take the axiom on the displayed application of the accepted generic coherence, including when the tuple is typed using conversion. No arbitrary untyped substitutions are used. The distinction matters in the last two negative cases. Write $J$ for the positive exchange cuts present.

| Laws, in order of precedence | Universally conservative? | Reason |
|---|---|---|
| $I_0$ present | No | Directed square, first failure 3 |
| U present | Exactly when $J$ is empty | A,U companion and §§1–3, first failure $\min J+4$ when nonempty |
| No U, A present | Exactly when $\#J\le1$ | *Associativity with one inner interchange* and the first example in *Two orders of a shared boundary* |
| Neither U nor A | Exactly when $J$ contains no $a<b<c=b+1$ | *One or two inner exchanges without unit or associativity equations*, §5 and the second example in *Two orders of a shared boundary* |

Thus the maximal sets are $\{A,U\}$, each $\{A,I_j\}$, and the inclusion-maximal positive exchange sets avoiding the displayed triples. Equivalently for the latter, start with an infinite increasing sequence of positive integers. Its first gap may be one, each later gap must be at least two. Keep exactly those sequences in which no missing positive integer can be inserted preserving these inequalities. This is a local test at the proposed insertion and the first gap. Finite sequences always allow a large new cut.

**Scope of the answer.** With the additional restriction to *kernel-typed tuples in the axiom (ii) itself*, the two no-unit negative results need another argument. Kernel substitution closure by itself is sufficient for the uses of substitution in the proofs. If “analogous” is expanded to impose exchange even at all smaller common cuts, the positive proof for arbitrary triple-avoiding $J$ uses a height condition that no longer holds. For that enlargement the no-A, no-U sets of at least three cuts avoiding the displayed triples are left open. The main answer, the sharp first failure for Q1, the no-tail result and the fallback are independent of both choices.

### Q3 and checks

For any of the positive rows use the algorithm of §8 of the A,U note. A certificate uses only finitely many laws. Collect their indices, check the corresponding positive condition and use that finite theory. This works even for nonrecursive maximal sets when laws are supplied in the proof. With explicit equality proofs the maximum over all accepted strings of bounded length is a uniform total recursive time bound. No improvement on the generic bound is established.

The companion source named *semistrict-surface-gray-kernel-braid.ktt* gives the binary path at $j=1$. The native checker accepted all 33 items including both diagonal checks. This checks raw typing. Conversion, nonexistence and the general theorems are paper arguments. The occurrence proof adapts the list argument of Response 1 and the weight invariant there. The terminal rank argument adapts Response 19 of round 3. Pinned sources for these inputs are in the A,U note.

The standalone check *semistrict-surface-gray-kernel-check.py* enumerates the orbit of each two-row disk by ordinary flips, checks the edge set and all its proper faces above the gluing cut, and checks the seam and stationary-side calculations of both overlap families. Run with Python 3.10 or later and assertions enabled. It gives 686 disks (133 with all flips at their highest common cut), 5,488 writings, 6,860 undirected edges and 64 overlap contexts. In the overlap tests the two intermediate faces are required to differ literally before the specified lower equation. This tests precisely the reason for the qualification on (ii).

---

## Part: au

### Wide associativity and units by separate composition cuts

**Theorem.** For the variable rule, the wide surface with A and U reflects inhabitation of raw types in every finite computad, in all dimensions. This includes congruence inside a coherence's generic type. It implies the same assertion for every subset, and for the raw-parallel versions.

This is a paper argument. The homotopy-theoretic inputs and the parts adapted from earlier arguments are identified in §8. The point of the construction is that one can keep the different composition cuts separate. At a fixed output rank they share the nullary identities. Even on a scalar their binary products are independent. Imposing exchange in this construction would invalidate the free product calculation.

## 1. A slightly stronger target

Work with typed syntax, imposing equations also on converted tuples. Write $V_r$ for the following theory with equations through dimension $r$, with $V_0$ raw. All dimensions of heads are retained. In increasing dimension impose

* strictly associative and unital temporal composition,
* for a lower cut $i>0$, strictly associative composition, with iterated identities on $i$-cells as units, and $1_a *_i 1_b=1_{a *_i b}$,
* at cut zero above dimension one, commuting left and right actions of the category of arrows, preserving identities in the sense $f\triangleleft 1_a=1_{f\triangleleft a}$ and dually (use arrow composition on arrows),
* for an identity-valued head with equal generic faces in the lower theory, its identity on that common face.

Use identity padding to implement unequal ranks at a positive cut. More explicitly a mixed binary head is equated to the corresponding equal-rank product with iterated identities on the shorter argument. At zero use only the actions by arrows. Each displayed rule is imposed at its output rank. There is no functoriality equation distributing a lower product over a temporal string.

The required binary products at a positive cut have raw heads. On two equal discs glued at that cut take the binary operation with faces given by the lower products, using outside endpoints at the temporal cut. They lie in one hom and their strict tag is the total paste. For an action use a globe and an arrow. These descriptions also specify the standard generic types if a notation for mixed whiskering is primitive. A head on that arity with that same generic type class gets the same interpretation. There is no conflict with the identity prescription, since on the generic discs the operation's faces have distinct strict images. The face rules follow by restriction, using the preceding rank for identity padding, units and associativity. Thus imposing rank $r$ affects no lower equality. Equivalently build the term algebra successively by rank as in §3, adding free heads above the bound.

Every word equality of A,U holds in this target. At any cut a flattened list, omitting factors degenerate to that cut, can be read with the shorter entries raised to the output rank. Identity preservation commutes with this reading. At zero there is at most one factor above arrow rank in a composable block. Alternatively the operations directly satisfy the given axioms. In (ii) the common strict image has no nonidentity endomorphism on the generic tree. Hence the identity prescription applies. This also proves soundness for the generated congruence by induction, including substitution and changes to bound types. We only need this inclusion, not a presentation theorem for the least relation.

## 2. Arity comparison used below

Let $H$ denote the free raw algebra, $F$ the free strict Gray algebra, and $W=V_{r-1}$. The arities used for the proof are **finite globular sets** $P$, including trees and their skeleta. They have variable faces. On these arities
\[
                   H(P)\longrightarrow W(P)\longrightarrow F(P)
\]
are weak equivalences of raw algebras. Here and below the assertion for the second arrow means the raw reduct. We give details since one cannot apply this assertion to the given computad.

Use the cartesian arity map from $F$ to the ordinary free strict monad $T$ on globular sets (§8). A cell of $T(P)$ has its tree of positions with a globular labelling in $P$. For $W$ there is likewise unique lifting through a relabelling given a lift of the ordinary positions. Here is the verification.

* A generic head has ordinary shape its entire tree. For an operation this follows by column projection and for an identity head by the variable condition and the support induction. On a tree the strict ordinary support is its positional subtree. Substitution concatenates the position trees along their common faces. This is cartesian multiplication of $T$. Thus an expression lifts by lifting its tuple, retaining the generic head. At a shared face the two lifts agree by uniqueness one dimension lower.
* In passing to equality classes, each generating equality on its generic arity has identical labelled ordinary positions on the two sides. For an instance on a tuple the lift uses the same lifted subtuple at each shared position. For a generic identity prescription the common face uses the entire tree, so its lifted instance is precisely the identity on the lifted face. For a unit the absent branch consists only of the common face with identities. Padding and reassociation simply regroup the same positions. These checks also apply to the action axioms. Thus a step in either direction lifts to an equality at the prescribed new positions. For congruence use this on the affected tuple entries, and for substitution first decompose the prescribed lift by cartesian multiplication. Equality in a bound type is internal to the fixed head arity. This proves the assertion by simultaneous induction on expressions and equality proofs, or by the rank presentation of §3 followed by free head formation. No freeness of the substituted **values** is asserted.
* On a tree, equal-image parallel $W$-terms restrict to the common positional subtree by the preceding lifting property. Their restrictions are parallel by uniqueness and have equal Gray image by cartesianness. Each uses that whole subtree. Take the variable-form coherence there, in either direction. This gives comparisons with identity tag. For a required strict cell start with a raw representative, available by raw arity fullness. Fit its boundaries successively from dimension zero upwards by these comparisons, composing on the left from the prescribed source and on the right to the prescribed target. Above a changed dimension use the binary wings at that cut, so the same change is made on both higher faces. The strict tag is unchanged. This proves lifting at any prescribed $W$-boundary on the tree.
* For general globular $P$ unfold the proposed strict cell on its ordinary positions, lift the two written faces there by their prescribed position maps and apply the tree assertion. Their common faces agree by uniqueness. Relabel back. Thus $W(P)\to F(P)$ lifts globes at prescribed boundaries. The raw case follows in the same way. Use two-out-of-three.

In particular neither the free algebra of the old computad nor a homotopy fibre over a compound attachment has been assumed contractible.

## 3. The rank operad

Put $d=r-1$ and fix the data $L$ through dimension $d$ of any $W$-algebra. A sort is a pair of parallel $d$-cells, with any two objects allowed for $d=0$. At output rank $r$ a head type involves only lower ranks. Each top input is maximal, and its sort is fixed by the lower tuple. Use the following nonsymmetric coloured operads. Inputs are ordered occurrences, even when sorts agree.

1. $O_d$ has the composable strings of top slots, including the empty string at each $d$-cell.
2. For $0<i<d$, an $O_i$ operation is a list of top slots with a $d$-cell in each gap, including the outside gaps. All entries are $i$-composable. A gap $a$ denotes $1_a$. Empty gaps are represented by the cut unit in dimension $d$. Output faces multiply the gaps and the corresponding faces of the slots. Composition splices lists and multiplies meeting gaps, including through nullary substitutions. The nullaries are exactly $1_a$.
3. If $d>0$, $O_0$ has a unary operation for a left and a right arrow acting on one slot, allowing unit arrows. Nullaries are $1_a$ for $a$ a $d$-cell. On inserting a nullary, act on $a$ in $L$. For $d=1$ this uses arrow composition.
4. Adjoin a free operation for each remaining rank-$r$ head class with fixed lower tuple, including nullaries. The identity prescription and word heads have already been accounted for.

Write $C$ for just the operadic units and the constants $1_a$. Take the coproduct of the cut operads over $C$ and freely add item 4. Denote the result by $O(L)$. Its algebras are exactly the rank extensions described in §1. In particular there is no relation between operations of different cuts beyond the common constants and operadic units. To check the assertion, evaluate a list by products and identity padding. The list composition rule follows by the laws of that cut. Conversely recover the products from the lists with unit gaps, the actions from the unary lists and the identities from the constants. These two assignments are inverse since a gap is the insertion of a constant. For a globular $Q$ of height at most $r$, the top terms at their formal sorts form the free $O(L_Q)$-algebra on its top variables, where $L_Q=W(Q_{\le d})_{\le d}$. This follows also by the universal property of adjoining the generators, since no head of lesser rank can involve them.

## 4. Resolving one cut at a time

Here is the extra step needed for the **wide** equations. A gap labelled by a lower composite need not admit a lift of its chosen factorization along a change of coefficients. We retain all subdivisions, functorially.

For $0<i<d$ replace each gap by an actual finite list of composable $d$-cells, possibly empty. An arrow subdivides each entry into a consecutive sublist with that product. Record the partition, including empty blocks. The slots stay fixed. Composition of arrows substitutes partitions. For the temporal cut just use the discrete operad of strings. For the action cut subdivide the two arrow gaps of a unary operation in the same way. A nullary action chart has a left arrow list, a **distinguished** $d$-cell, and a right arrow list. A subdivision of the distinguished cell must have exactly one distinguished cell with the old value after the two actions. This convention applies even when $d=1$. Splicing at a slot concatenates the lists and retains the distinguished cell of a nullary child. These instructions define operads in categories by associativity of concatenation and substitution of partitions.

Take nerves to obtain $K_i$. The augmentation $K_i\to O_i$ is a profilewise weak equivalence. Over a fixed operation there is an **initial** chart, a single entry per gap, even for a unit, or just the distinguished cell for an action nullary. Its arrow to any presentation is unique. In particular this argument works over arbitrary lower algebras. No claim about unique factorization of a lower cell is needed.

A chart has a generic arity $J$. Read a slot as an $r$-disc, a coefficient as a disc of its stated dimension, and glue successively at the cut. Use the cut globe for an empty list and $D_d$ for an empty temporal string. There is an output $D_r\to J$ in the category of $V_r$-substitutions, given by the list product, an identity for an all-coefficient list. In this category arrows point from the variables being specified to the context containing their values. A subdivision gives $J\to J'$ by the indicated lower products. A graft gives maps from the parent and child charts to the spliced chart. Send the replaced parent slot to the child readout, and the child and retained positions to their occurrences. At a temporal empty insertion identify the seam and use the identity there. These maps commute for all successive grafts and subdivisions. On a coefficient this says that nested products equal the product of the concatenated list. On a substituted slot it is the list composition law, including the identity-preservation law when no slot survives. Other positions are faces of those specified. This proves the compatibility as actual substitutions, before evaluating in $L$.

Use the simplicial Boardman–Vogt resolution $B_i=W_{\rm BV}K_i$ with interval $\Delta^1$. Mark $C$ by the operadic unit and the single-cell presentations of the constants (empty temporal strings at the temporal cut). A tree has lengths on internal edges, zero meaning composition and one meaning grafting. A unary operadic unit transmits the edge, combining lengths by maximum. A tree therefore has the generic chart of its flattened list, ignoring lengths. A simplex uses the **last** chart of its subdivision flag. A face maps into that chart by the subdivision map. A graft uses the chart maps just described. In particular a length-zero contraction does not change the chart. A unit vertex has the single slot as chart.

Form $B(L)$ by coproduct over $C$ of the $B_i$ and the same free generators as in §3. Then
\[
                         B(L)\longrightarrow O(L)
\]
is a profilewise equivalence. Here are details about the amalgamation. The individual augmentations are equivalences by interval contraction and the initial charts. For the coproduct, reduce planar trees by composing adjacent vertices of the same factor, transmitting units and evaluating a common constant at its parent, in any factor. Regard the free factor as the free operad with the shared constants adjoined. Include the isolated common constants and units at stage zero. Reductions terminate and have unique result. The overlaps within one factor are operad associativity and units, including insertion of a common constant. A shared constant has no children. At a shared unary unit the two unit reductions transmit the same edge. Disjoint reductions commute. Thus in each simplicial degree one obtains alternating trees with no vertex in $C$. Filter by vertex number. Each new tree contributes the product of its factor labels attached on the union of coordinate subspaces where a label belongs to $C$. On this union the reductions land in lower stages. This is a pushout along a monomorphism, and the comparison on unions is an equivalence by finite gluing on the intersections. Induction and filtered union prove the assertion. The entire construction is natural in lower assignments. In particular a map need not preserve reduced trees.

## 5. A compatible action on spaces

We spell out the comparison with higher attachments. Rectifying a single family of spaces without this comparison would not suffice. We use the arity nerve, path and return constructions of round 3, Responses 5–6, with the following site and operations.

Fix $Y$ a $W$-algebra and $L=Y_{\le d}$. Use the site of finite globular $P$ with $V_r$-substitutions and specified lower labellings $b$ in $L$, respected by arrows. Restriction to either lower skeleton is functorial by the rank bound on heads. Under the raw reduct of $W(P_{\le d})$ take a functorial Reedy cofibrant cosimplicial resolution of the constant $F(P)$, factoring from that constant base by a cofibration and a trivial fibration. Map it into $Y$ with the specified base map. This gives a Kan-valued presheaf $X(P,b)$.

On the raw site this is naturally equivalent by a zigzag to the raw tuple nerve $A$ of a right frame of $Y$, with the specified lower assignments held constant. Indeed the source
\[
 W(P_{\le d})\amalg_{H(P_{\le d})}H(P)
\]
in raw algebras is cofibrant under the base and maps by a weak equivalence to $F(P)$ by §2 and left properness. Mapping it into the frame gives precisely those tuples. For naturality pull the resolution back along this source over the constant $F(P)$ and take a Reedy cofibrant replacement under the base. The common resolution compares both mapping complexes by the diagonal of maps into the frame (the usual two-frame comparison). All factorizations start at the specified base and are functorial for commutative squares. This argument only needs raw arrows for the common resolution. In particular, if $J$ has height at most $r$,
\[
 X(J,b)\longrightarrow V_J=\prod_{\text{top slots }z} G_{s(z)},\qquad
 G_s=X(D_r,s)
\]
is an equivalence, including the empty product. Indeed the corresponding map for $A$ is an isomorphism. Here $s$ denotes the entire input sort.

**Action and paths.** For any chart $J$ just described, put
\[
 E_J=V_J^{\Delta^1}\times_{\mathrm{ev}_1,V_J}X(J,b),\qquad
 M_J= V_J\amalg_{E_J\times\{0\}}(E_J\times\Delta^1)
\]
using path start. The inclusion of the terminal copy of $E_J$ is a trivial cofibration. It is monic, and path start is an equivalence by the tuple equivalence and contraction of paths to their end. A map $M_J\to G_s$ with prescribed terminal value the chart output readout gives an operation on inputs and an output path from that operation to the readout when supplied paths from inputs to the diagram slots. Over any formal substitution out of the chart, use its pullback on diagrams. This is the path data needed below.

Choose the map once for the common identity at each $a$ on $D_d$, using Kan lifting. For the operadic unit take the input and its path. For a free generator use its own head arity and the same lift. For each $B_i$ extend over the trees of the interval construction. More explicitly, for a tree of vertex labels (simplices of $K_i$) use the product of their parameter spaces and one interval per internal edge. On the zero faces use the contracted operation. On the one faces use the graft, restricting the final diagram to each constituent chart by §4 and feeding the child path into the parent. At a unit vertex use transmission. The output of a child ends at the required input since the parent slot maps to its readout. On all intersections these prescriptions agree by the composition checks in §4 and the maximum rule for the interval. For a unit between a zero and a one edge this simply retains the one edge. For a terminal or initial unit use the remaining tree.

For precision, induct first on vertex count, then on nondegenerate simplex dimension in the product of vertex labels and length cubes. The locus of unit labels or of a length constantly zero or one is a simplicial subset, already prescribed by smaller trees. On each remaining simplex of dimension $m$ use the final flattened chart $J$. Pull an earlier last chart forward to $J$ by subdivision, i.e. pull the diagram back and keep its input paths. The face prescriptions then agree because partitions compose. The lifting inclusion is
\[
 (\partial\Delta^m\times M_J)\cup(\Delta^m\times E_J)
          \hookrightarrow \Delta^m\times M_J ,
\]
with $E_J$ at time one. It is a trivial cofibration by the pushout-product axiom. Prescribe output readout there at time one. Extend into the Kan output sort. Repetitions use degeneracy. This constructs a simplicial action, including paths, with the specified common constants. In particular a subdivision ending in an empty gap uses the actual quotient map of arities. It does not require a strict choice of inverse to a Segal map.

The same path instructions act on **formal** arrows in any labelled low arity $Q$. Use $B(L_Q)$, relabel to $L$ for the operation and use the formal labels and input terms in $Q$ for its chart substitution. A subdivision becoming a repetition on relabelling has identity partition and hence was already a repetition on formal coefficients. A unit list with no coefficients has the same shape before relabelling. The marked common constants have identical charts and paths in all factors. Thus the instructions respect each factor's relations, and the universal property gives the amalgamated action. This also explains why the path need not be chosen using any factorization of $b(a)$ not present in $Q$.

## 6. Strict evaluation on the whole low site

We include the mapping-space argument to distinguish naturality on formal terms from a choice of values on generators. Write $C_Q$ for the free discrete $O(L_Q)$-algebra of §3. Choose a cofibrant replacement $T_Q\twoheadrightarrow C_Q$ over $B(L_Q)$ by attaching all free simplicial boundary lifts, functorially also for change of coefficients and substitutions. Indeed a map of operads and compatible algebra map send each lifting square to an indexed lifting square at the next stage. Put
\[
 D_G(Q,b)=\operatorname{Map}_{B(L_Q)}(T_Q,b^*G).
\]
For a simplex $x$ of $X(Q,b)$ form at each sort the family, indexed by formal arrows $u$ of $C_Q$, of paths ending at $u^*x$ in the corresponding globe space. Use products with the simplex for further parameters. These form an algebra over $C_Q$ by the path instructions of §5. Path start is an algebra map to the family with constant fibre $b^*G$.

Adjoin to $x$ a lift of $T_Q\to C_Q$ to this path algebra. Forgetting the lift gives a trivial fibration of simplicial sets. In the lifting test for a simplex boundary the path restriction is sortwise a trivial fibration, by the inclusion of the end and vertical boundary into the prism and Kan fibrancy. Apply cofibrancy of $T_Q$. Path start maps this enlarged presheaf to $D_G$, naturally in all substitutions. It is an equivalence. In fact choose lifts of the free variables for this object of the site. The free $B(L_Q)$-algebra on them maps by a weak equivalence to $T_Q$ since the composite to $C_Q$ is the coproduct of the profilewise equivalences with all lists of variable labels. This uses nonsymmetric operations. Mapping out gives the variable restriction equivalence for $D_G$. The chosen paths give a homotopy there to variable restriction from $X$, which is an equivalence by §5. Only the test for equivalence used these objectwise choices.

Apply the Berger–Moerdijk comparison theorem to the symmetrizations of $B(L)\to O(L)$. The symmetric actions are free, units are cofibrations, and the base is simplicial sets. Thus $G$ is linked through fibrant algebras by sortwise equivalences to the restriction of a strict $O(L)$-algebra $N$ with Kan sorts. Mapping out of $T_Q$ preserves these equivalences. Extension of $T_Q$ to $O(L_Q)$ is cofibrant and maps by an equivalence to $C_Q$ by the same Quillen equivalence at $L_Q$. Since $C_Q$ is free and cofibrant, adjunction now identifies $D_N$ up to natural equivalence with
\[
            \operatorname{Map}_{O(L_Q)}(C_Q,b^*N).
\]
This is precisely the presheaf of top tuples with **strict** substitution. The use of $L_Q$ before $b$ is essential when $b$ identifies two poles.

## 7. Higher dimensions and return

Restrict $X$ to the $r$-skeleton by the natural map $X(P,b)\to X(P_{\le r},b)$. Change the base of this map along the zigzag of §6 evaluated on skeleta. Compose along forward equivalences, replace by objectwise fibrations and pull back along backward equivalences. Right properness gives a presheaf $X_N$ equivalent by zigzags to $X$, mapping to the strict low tuples, by equivalences in low degrees. Sum over the discrete lower labellings. Use the discrete lower cells and the Kan sorts of $N$ for the globes through rank $r$. For each higher globe factor the map from $X_N(D_m)$ to the already constructed sphere space as a trivial cofibration followed by a Kan fibration, giving the new globe space. Denote the resulting globular object by $G'$. The globe maps are equivalences and all matching maps fibrations. For each arity the tuple map from $X_N$ to tuples of $G'$ is an equivalence. The tuple limits compute homotopy limits by the matching fibrations, and the cone on variables compares on the raw site with the tuple isomorphism of $A$. The latter has matching fibrations by the frame property at the free boundary inclusions, also after fixing the discrete lower data.

For a higher head use the cylinder $M_J$ of §5 with the entire matching tuple of $G'$ for $V_J$ and $X_N$ as diagram presheaf. On the terminal copy prescribe its actual diagram readout. On the cylinder the boundary is already prescribed by evaluation of its generic faces and their paths. On low terms these are strict evaluation and pointwise evaluation on paths, compatible with the terminal readout by the map to strict tuples. For a nested higher application pull the diagram back along its generic tuple substitution and apply the already chosen operation with the argument paths. Thus the terminal prescriptions agree by site composition. Lift along the output matching fibration, once per generic type class in order of formation. All root equations stop at $r$. This gives a $V_r$-algebra on vertices.

Finally represent the raw-site zigzag from $A$ to $X_N$ by a span of equivalences, using projective cofibrant replacement and objectwise fibrant targets. Call its middle presheaf $Z$. In dimension order factor its joint globe map by a trivial cofibration to $S_m$ followed by a fibration to
\[
 S(\partial D_m)\times_{(A\times G')(\partial D_m)}(A\times G')_m .
\]
Here $A$ on globes means its globular restriction. Each separate relative matching projection is a fibration and a weak equivalence, by induction on the sphere, since the other side has matching fibrations and both whole globe maps are equivalences. The cone argument gives the tuple equivalences for $Z\to S$. Repeat the cylinder lift for raw heads into this joint fibration prescribing both endpoint operations and paths. On $A$ use the actual frame operations, on $G'$ those above. The terminal compatibility is raw substitution on the first side and the raw-to-surface site map on the second. There are no equations on a raw head choice. On vertices we obtain
\[
                         Y\ \longleftarrow\ S^{\rm vert}\
                         \longrightarrow\ (G')^{\rm vert}
\]
in raw algebras, both maps lifting globes at arbitrary prescribed boundaries. Here the middle notation means vertices in **every** globular degree.

Start with the free raw algebra of the actual computad. Repeat the rank step to the finite bound of the derivation. Carry the assignment forward, lifting each declaration at its already assigned boundary. Evaluate the derivation at the final assignment. Going back, the original raw boundary already has a specified evaluation at the middle assignment of each span. Lift the result at precisely that boundary and project left. The resulting cell in the initial algebra is the required raw term. No extension of a generic coherence to a compound arity was presumed.

## 8. Terminal ranks, effectiveness and sources

**Rank bound.** Suppose the least inner exchange is at $j$ and there is no outer exchange. Work first in the stronger $V_{j+1}$. All equation instances of the proposed surface through $j+1$ hold there. An exchange needs two dimensions above its cut. Its lower faces either agree or are the lower exchange or unit/associativity instances. Equivalently, to test the free low word algebra extend it above $j+1$ by one cell per parallel boundary. The exchange at $j+2$ has identical boundary on the two sides, and higher exchanges hold by the face rules. This includes unequal dimensions, whose faces at the lower moving dimension give the ordinary exchange.

Here are the details for retaining the same old query in dimension $m+1=j+3$. Let $Y$ be free for $V_{m-1}$ on the raw context. Keep it below $m$. At each fixed boundary take mutual reachability classes of $m$-cells, using $(m+1)$-cells for reachability. At degree $m+1$ take one arrow exactly for each ordered comparable pair, above that one cell per parallel pair. The map out of $Y$ is defined on cells by these prescriptions. It respects the raw operations with the following choices.

A head of degree $m$ is monotone in each top slot. Thicken that disc to a disc one higher with two copies of the original slot as ends. The original two applications have common lower faces and are joined in the thickened tree by the cell obtained by varying that slot in the total. Indeed a top slot forces the operation case and only one active outer column for $m>1$, by the sum of the column dimensions. In that hom the ordinary total visits the slot once. Replace that occurrence by the thickening and keep the other factors stationary. Its faces are exactly the two totals. The arity lifting of §2 gives the comparison at the required writings. Thus rank-$m$ heads act on the classes by representatives.

Expressions of rank $m$ in a surface tuple or generic boundary can be represented before imposing the rank-$m$ equations, since their input types and their own types are of lower rank and all lower equations already hold. For (i) of rank $m$ the two faces are parallel in the lower theory, including for a wide pair by taking faces in the word algebra. They have equal strict values on their own tree. Hence §2 gives comparison both ways before substitution. For (ii) the same applies to the head and the identity since the two lower endpoints have already been identified. These comparisons imply equality of classes on every tuple. For a head of rank $m+1$ represent its two generic faces as above. They are parallel and the head test is unchanged by strict soundness and the support formula. Choose representatives once per rank-$m$ input position. Each required comparable pair has a witness at those exact representatives by pre- and postcomposition. Evaluating the represented head proves comparability of the output. Uniqueness then interprets the head, and all higher choices are forced. This verifies the surface algebra and the raw map. An inhabitant at the old boundary now gives a $V_{m-1}$ witness at the exact original pair. Apply §§1–7. For lower queries the same model suffices (at rank $m$ take a representative). This proves that the first possible failing dimension is $j+4$.

**Q3 for the positive theorem.** There is a uniform total recursive algorithm, independent of a presentation of the subset of A,U. Carry the derivation as a certificate in the larger decidable theory, accepting explicit finite equality proofs. Enumerate finite raw derivations by increasing encoding length until one with precisely the input context and type is found. Check generic heads on their own trees by finite Steiner tables. The theorem proves termination. To bound the running time on certificates of size at most $s$, check all such strings, run the algorithm on the valid ones and take the maximum including checking time. If word equalities were given as a test instead of traces, use the flattened A,U core test of §1 for inclusion into the larger theory (or elaborate the finite proof certificates first). This is a recursive bound, with no useful elementary estimate claimed. The proof via spaces does not compute choices in the raw model category.

**Inputs and provenance.** The use of spaces is relative to the following existing paper results.

* The raw model structure with all targets fibrant, free boundary cofibrations and trivial fibrations detected by prescribed globe lifting is in the unit-condition answer, round 5, Response 1. Left properness is the relative separated-presheaf argument of round 6, “Properness and comparison of model structures”. For the variable rule use the transfer in *The raw homotopy theory for variable-form two-tier L*. The same left properness argument uses only the raw free head presentation, the frame and realization comparison there, and separation of substitutions by their values on globes. These hold for that transfer as well. The new heads are still freely chosen in formation order and the relative extension in the cylinder proof only prescribes their faces.
* For the positional input see the Gray relative-coherence answer, Part IV, Theorem 4.1 and §5, and *Lax side-condition completeness*, §4. For the ordinary tree multiplication use the cartesian free strict monad as there.
* The method in §§5–7 follows the arity comparison and path algebra in the semistrict answer, round 3, Responses 5 and 6. The terminal ranks use Response 19. The independent gap subdivisions, single-cut interval actions and amalgamation in §§3–5 replace the raw-parallel rank presentation. The operad comparison used in §6 is Berger–Moerdijk, *Resolution of coloured operads and rectification of homotopy algebras*, Theorems 2.1 and 4.1, <https://arxiv.org/abs/math/0512576>. The interval model is described in Berger–Moerdijk, *The Boardman–Vogt resolution of operads in monoidal model categories*, <https://arxiv.org/abs/math/0502155>.

Pinned texts, in the order used above and including the braid argument's sources

* <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/conjectures/answered/catt-models-unit-condition-r5-2026-11-20.md>
* <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/conjectures/answered/catt-models-unit-condition-r6-2026-11-20.md>
* <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/raw-homotopy-variable-form.md>
* <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md>
* <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/lax-sc-completeness.md>
* <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/conjectures/answered/semistrict-surface-conservativity-r3-2026-11-27.md>
* <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/conjectures/answered/semistrict-surface-conservativity-2026-11-24.md>

---

## Part: exchange

### One or two inner exchanges without unit or associativity equations

**Theorem.** The wide surface for any set of at most two positive exchange cuts reflects inhabitation in every dimension and every finite context for the variable rule. This use of the rank argument is independent of strictifying A,U. In particular, adding U to this conservative surface can destroy conservativity.

Use the rank comparison of *Wide associativity and units by separate composition cuts*, §§2 and 5–7. We specify and verify the replacement rank presentation, resolution and generic chart action here. Work with independent mixed-rank binary operations, with their usual globular face rules. A stationary operand of rank $k$ in a whisker is that operand itself. No identity padding equations are imposed.

## 1. Equations and free extensions

Keep the generic endo prescription and freely interpret the remaining non-word heads as in §1 of the companion. For $k>j$ use the following equations, for all ranks $p,q>k$ and $a,b$ of respective ranks $p,q$ composable at $j$,
\[
 (a *_j s_k b)*_k(t_k a *_j b)
   =(s_k a *_j b)*_k(a *_j t_k b).
\]
Here $s_k,t_k$ are the globular $k$-faces. This includes both unequal-rank placements. If the word convention uses only the highest common cut, allowing all the displayed instances is harmless for the implication to the requested surface. All binary heads used here are inner. Each equation is realized by words on the pair of discs glued at $j$. The strict values agree. Its $k$-ends agree literally and restriction to a higher proper face gives the same equation with the moving arguments restricted where necessary. For example, restriction to dimension $l>k$ keeps an argument of dimension $\le l$ unchanged and takes the signed $l$-face of a higher argument. This checks the lower-rank condition. Inductively the resulting algebra satisfies the word laws, so (i) holds. The endo prescription gives (ii) as before.

Use the equations through rank $r$ as a larger typed theory $V_r$, writing $W=V_{r-1}$. The positional verification of §2 of the companion still works. On the generic pair the strict ordinary positions coincide and are the two entire discs with the common face. Thus an exchange lifts on the same two arguments in both directions. This is the only new case. In particular the comparison with the strict image on globular sets and the arity nerve of §5 are available.

Take as $Y$ the **free** $W$-algebra of the given raw context. We need the rank step only for this $Y$, and for low globular arities with their free lower syntax. Return an inhabitant one rank at a time, starting with the highest rank used, each time to the free preceding algebra on the same original raw context. No claim of a presentation for arbitrary quotient lower data is needed.

At a fixed free lower algebra $L$, take a generator for each rank-$r$ head class at each lower tuple, with one input for each top slot, including nullaries. A generic endo prescription stands for its identity generator. Each word operation is represented by the designated head at its generic type class. Explicitly a product with one input below $r$ is a unary generator with a fixed coefficient, and a product of two rank-$r$ inputs is binary. Use the symmetric operad freely generated by these ordered operations, since exchange can reorder the inputs. The only rank-$r$ equations are the displayed exchanges with $\max(p,q)=r$, evaluated at the fixed lower tuples. Call the quotient $O(L)$. The free algebra on the top variables gives the formal top terms by the same rank argument as in the companion.

In free syntax a positive binary product at cut $j$ is injective in its two arguments, with their ranks recoverable. Indeed at every rank the only exchange at the root has cut **strictly above** $j$. A binary head on its generic discs cannot be an endo. Root congruence for this product therefore compares only its arguments. This remains true when a declaration has a compound attaching map. It is a generator, with no equation at its root. Presence of a chosen $j$-product at the root, its two operand dimensions and its factorization are consequently determined in the free lower data.

## 2. An interval for each exchange

In the free rank operad, an exchange occurrence has a root $*_k$ and its two children are $*_j$ products. When an entire child has rank below $r$, it is a fixed lower coefficient of the root. In that case test and decompose it in the lower data by the preceding injectivity. One child has moving operand on the left and the other on the right. Their moving dimensions exceed $k$, and their stationary dimensions equal $k$. The stationary entries must be the specified faces, a test entirely on lower data. Thus at any root there is at most one applicable exchange, with unique moving subtrees and a unique one of the two orientations. At least one moving argument has rank $r$.

The occupied vertices are the root and its rank-$r$ product children. Two different occurrences are disjoint on occupied vertices. A child cannot be an exchange root, since its cut is $j$. Any properly nested occurrence lies in a moving subtree. Furthermore flipping one occurrence neither creates nor suppresses any other. The only potentially affected ancestors inspect the root of the flipped subtree as a possible $j$-child, which fails on both sides, or use its fixed lower faces, which agree. At the new root one sees exactly the reverse flip. The two new $j$-children again cannot be roots of flips. All moving subtrees reappear intact. The same reasoning applies when the other moving operand is a lower coefficient.

Attach a simplicial interval of operations for each generic rank exchange at its lower labels, with separate formal inputs in the order $a,b$ for those at rank $r$. At the endpoints impose the two displayed trees, using the indicated permutation at the second endpoint. Include all reindexings equivariantly. Let $B(L)$ be the resulting simplicial operad. It maps to $O(L)$ by collapsing the intervals.

This augmentation is a profilewise weak equivalence with free symmetric actions. To see the entire fibre, contract all occupied patterns in a vertex tree to special nodes labelled by the exchange and carrying their moving subtrees in the fixed order. Retain the input names. The result is invariant under flips. Conversely expanding any subset at either endpoint gives all the corresponding presentations, since uncontracted vertices outside those patterns are unaffected. In particular each component of vertices has a unique all-first expansion, including its input names. At simplicial degree $m$ a special node is assigned a monotone map $[m]\to[1]$, with a constant map spelling the corresponding endpoint. Arbitrary trees of generators and interval labels have this description by expanding the constant labels and contracting the visible patterns. For a nonconstant label its output root behaves just like a $k$-root for the ancestor test. No other identification is imposed. Consequently the component is a product of one interval per special node. This proof uses positions, so also applies when all lower labels or both input sorts coincide. A permutation fixing a simplex must fix the ordered input names of its all-first expansion.

## 3. Operations, paths and return

For a generator use its arity as a chart and the vertex operation and path lift of §5 of the companion. For an exchange interval use the pair of moving discs glued at $j$, labelled on the lower skeleton, with the rank-$r$ variables as the separate slots. In the unequal case the lower disc is labelled by the actual lower argument. Its boundary gives the correct stationary entries. Each endpoint tree has a substitution from each constituent chart into this pair, sending its inputs to the indicated subwords or faces. Use these substitutions and the endpoint compositions of the chosen paths. Their terminal values agree because the displayed equation holds in $V_r$ on this very pair.

On the terminal end of the mapping cylinder prescribe this common readout throughout the interval. On the two interval endpoints use the preceding prescriptions. Extend by the pushout-product lift of §5 with $m=1$. Choose once for the indicated input order and use reindexing for permutations. There are no further relations on the intervals. Grafting with the common simplex parameter gives the action on $B(L)$. At a formal arity $Q$, an interval at the formal coefficients maps to an interval at the actual coefficients, and its chart map into $Q$ uses the formal arguments. Both endpoint maps compose literally as substitutions. This proves compatibility of the path algebra with $B(L_Q)$, including substitutions at repeated sorts. The augmentation and the free operations on discrete input variables satisfy the comparison of §6. In the symmetric free-algebra formula take orbits of operations with their variable labels. The comparison is still an equivalence since the actions on both collections are free (equivalently choose orbit representatives of the discrete all-first trees). The Berger–Moerdijk hypotheses hold by the same freeness.

The higher-head construction and the joint matching span now apply verbatim. Lift the original telescope into the span and return the witness at its raw boundary. Repeating down the rank bound proves the theorem.

**Effectivity.** Finite proof certificates give the same total recursive search bound as in §8 of the companion. For bare word tests one can also use the all-first tree recursively in increasing rank, treating identities as ordinary constructors. No exchange compares a product directly to an identity. Equality of the two normalized syntax trees, including leaf labels, tests the displayed exchange theory. Checking a larger exchange theory suffices if fewer unequal-rank instances are used.

## 4. Two exchange cuts

The disjointness argument by itself stops at one cut. With **two** cuts $0<i<j$ one can add disks as follows. Use the same theory with the exchange of §1 for either cut. In particular every exchange has a specified root $k$ strictly higher than the cut it exchanges across. Do not assume associativity.

Here and below the root of a product, including its cut, is invariant under the equations. Its operand ranks can switch. Cut $i$ is injective on ordered operands, by the previous argument. At a $j$-root only an $i$-exchange is possible. Therefore, modulo equations strictly below that root, it has either one presentation or the following two:
\[
 (x *_i s_j y)*_j(t_j x *_i y),\qquad
 (s_j x *_i y)*_j(x *_i t_j y).
\]
The two possibilities are distinct since the two operand ranks at the first $i$-node switch between $>j,j$ and $j,>j$. This holds in the free lower data as well, by induction on rank. In particular if exactly one operand at $j$ has dimension $>k$ and the other has dimension $k>j$, there is **at most one presentation with the high operand on a given side**.

### The only loop at a root

Fix a $k$-product, modulo equations inside its two operands, and draw an edge for each possible exchange at its root. If either child has no product root, or the roots differ, there is no edge. If both have cut $i$, the single-cut argument applies. For two $j$-children ($k>j$), write a possible edge as
\[
 (a *_j s_k b)*_k(t_k a *_j b)
       \ \longleftrightarrow\
 (s_k a *_j b)*_k(a *_j t_k b).
\]
The two displayed operands of $*_k$ will be called rows. At the left vertex, another edge would have to move in the opposite placement, by the uniqueness just proved. Thus **both** rows must admit an $i$-exchange. Suppose the first row has
\[
       a=x *_i s_j u,\qquad s_k b=t_j x *_i u
\]
where $|x|>k$, $|u|=k$. There is also the reflected case with the two $i$-positions interchanged and the corresponding opposite faces. Since
$t_k a=(t_k x)*_i s_j u$, injectivity at $i$ forces the second row's presentation to use the same placement and the moving left entry $t_k x$. Hence $b=t_j x *_i y$ with $s_k y=u$ and $s_j y=s_j u$. Conversely exactly these data give the two flips. This calculation uses $t_j t_k x=t_j x$ and $s_j s_k y=s_j y$. In the reflected case start with $a=s_j u *_i x$, $s_k b=u *_i t_j x$ so the first row reads $(s_j u *_i x)*_j(u *_i t_j x)$. Thus $b=y *_i t_j x$ with $s_k y=u$, $t_k a=s_j u *_i t_k x$. This is the other placement of the same two independent factors.

Consequently a double incidence is precisely the following generic configuration over the two $i$-composable discs $x,y$. For a path changing $x$ then $y$ at cut $k$, take the two pairs
\[
                 (x,s_k y),\quad(t_k x,y).
\]
For the other path take $(s_k x,y),(x,t_k y)$. Read each pair $(v,w)$ in either order at $j$ by the two displayed $j$-root presentations with $v,w$ in place of $x,y$. At each path there are two independent row flips. The all-first presentations on the two paths are joined by a root flip, as are the all-second presentations. This proves that the two root edges have **the same opposite vertex**. The converse computation at that vertex gives all its edges. No root flip can be a self-loop. Indeed in a self-loop the first row would admit both placements. The first-row calculation then forces the moving term $a$ to have an $i$-root with the high coordinate on one side, and the alternative first row to have its high term on the other. For equality of the rows the $i$-exchange would have to move the high term to the opposite $j$-position while keeping its high $i$-coordinate, whereas the root flip would place $b$ there. More explicitly in the first placement the exchanged first row is $(s_j x *_i s_k y)*_j(x *_i t_j y)$, whereas the root-flipped first row has second operand $t_j x *_i y$. These have different operand ranks at $i$. Here writing $y$ presupposes the second row also flips, which is necessary for a self-loop. The reflected case has the same rank test on the first $i$-coordinate. This proof does not require distinct labels after specialization.

### The resolution

As before freely attach an interval for each root exchange on its independent moving arguments. For each generic configuration just described attach **one disk**. Its boundary goes along one root flip, changes both rows to the other presentations, returns along the other root flip and undoes the row changes. Change rows in their written order. Use one indexing by the ordered $i$-pair $x,y$, starting with the path changing the left $i$-factor first. This counts a double edge once because at its two ends the first change at $k$ is in opposite $i$-coordinates, and the $i$-factorization above recovers both moving terms uniquely. Take the boundary as a polygon of six simplicial edges with their actual orientations, and its simplicial cone for the disk. The cone extension can equally be made one nondegenerate simplex at a time. Adjoin all input permutations equivariantly.

Here is a check that the resulting simplicial operad has contractible components, including for nullary operations. Work in a profile of independent named inputs and in one discrete equivalence class. Induct on the number of rank-$r$ generator vertices in a writing. A flip preserves this number because the two high operands, or the one high operand in the mixed case, retain exactly their moving subtrees and the same number of product vertices. A face supplied by a lower coefficient contributes no rank-$r$ vertex.

* With the root fixed, the space of fillings of each root presentation modulo its child classes is the product of the two child components, using a point for a lower operand. The assignment of input names to the children is part of the presentation. Non-product generators simply have the corresponding product of their input components. All these products are contractible by induction.
* Each exchange at the root attaches an interval times the product of the moving components along its two ends. These components are strictly smaller. The placement and the child classes determine them by the unique splittings above. At a double edge a single disk times the product of the two innermost moving components attaches along its boundary. Its two root segments traverse the two different interval pieces once, and the row segments lie in the vertex pieces.
* This is an actual pushout description. In the free operad with cells attached at their boundaries, inspect the outermost node in each simplex. It is an ordinary generator, an interval simplex off its ends, or a disk simplex off its boundary. At a boundary use the specified tree of operations. Replacing boundary labels from the leaves upwards gives the same expression as first replacing a parent, since the attaching map acts by operadic substitution with every input used once. There are no other relations. Thus intersections with earlier stages use exactly the indicated attaching parts, including when faces of a disk meet the same vertex piece.
* Collapse the vertex pieces, compare the interval pieces with intervals and finally the disk with a disk. These are weak equivalences on the pieces and attaching domains. Gluing along the boundary inclusions preserves them, and the last attaching loop goes once around the two-edge circle. The result is a point, an interval, or a circle filled by one disk, up to homotopy.

The proof also gives unique transport of independent input positions. Inside a vertex use induction. Across a lone edge use its permutation. Around the double edge use the generic two-factor calculation, in which the two composites have exactly the same $x,y$ occurrences in the terminal presentation. In particular on forgetting names no word can acquire a nontrivial permutation of its independent inputs by a closed sequence of equations. The symmetric actions on the quotient and resolution are free. This can also be checked by running the same root graph calculation with the names forgotten first, and then lifting names along its edges. At each vertex the two placements are distinguished by ranks, regardless of labels.

### Action of the disk and conclusion

Use the same interval actions as in §3. For the disk the chart is the one pair of $i$-composable discs. Every row interval and both root intervals have substitutions into it, given by the explicit face and binary expressions above. In mixed placements the two row ends can differ by an exchange on the $k$-face. They agree in the rank theory, which is where the chart substitutions live. When one row is entirely below $r$ its flip is already an equality of coefficients, so that segment of the polygon is constant. Its two readouts are the same formal lower arrow even before evaluation at the actual coefficients. The polygon agrees on its vertices as actual trees of **substitutions**. In particular the two root intervals use the two different $j$-placements, and the two paths between them are made of row intervals. All their terminal readouts in the chart coincide by the displayed exchanges. Prescribe that readout on the terminal end, use the polygon on the boundary and lift by the pushout-product of the polygon inclusion into its cone with the terminal-cylinder trivial cofibration. This is the chart action of the disk, including paths. Its reindexing to formal coefficients is exactly as for the interval since the formulas use just faces and products. The comparison and return of §3 prove conservativity for $\{I_i,I_j\}$.

For a decidable test, recurse into the children, then compute the root graph by the placement test. At most two vertices are reached. To expose a child at a lower cut, run the same test on its smaller expression. An exchange preserves the number of product nodes at the current rank. The coefficient tests descend in rank. For the total recursive certificate bound one may just use explicit finite equality proofs as in §8 of the companion.

## 5. Arbitrary sets with the highest common cut

For the question's immediate-face rule take $k=\min(p,q)-1$ in §1, i.e. take the highest dimension at which both cells move. This gives the stated one-step rule on equal ranks and its two mixed versions. Then the proof works for **every** set $J$ of positive cuts with
\[
                  a<b,\ b,b+1\in J\quad\Longrightarrow\quad a\notin J.
\]
Here are the changes needed for arbitrarily many cuts. The root cut is invariant as before. In any exchange at a root $k$, a child at $j<k$ has one argument of rank $>k$ and one of rank $k$. An exchange at the root of that child is therefore impossible unless $k=j+1$. When it is possible its own children have the same cut $i<j$ in $J$, and one argument of rank $>j$ and one of rank $j$. **These particular $i$-products have unique splittings.** Indeed a change at their root would require $j=i+1$ and an exchange cut $a<i$ in $J$, excluded by the hypothesis. A product at which no root change is initially possible cannot acquire one by interior equations in this argument, since those preserve its operand ranks. This is the only injectivity needed in §4, including for the lower coefficients and the reflected case. The possible row flip is therefore unique modulo its moving subterms, and if both rows flip the common $k$-face forces the same $i$ by root invariance.

Use the intervals at the stated heights and the disks of §4 exactly when both row flips exist. The displayed configurations still have both root edges, since the ranks of the moving terms are unchanged and the row swaps occur at $j=k-1$. The graph and cell argument is unchanged. For an isolated edge the two child classes with the required placement determine the moving terms uniquely by the preceding rank test. The chart substitutions, freeness and comparison apply as before. This proves sufficiency. Necessity is the second construction of *Two orders of a shared boundary* with the convention there on applied coherences.

If one instead imposes exchanges at **every** smaller common cut, the injectivity test of this section is unavailable. Sections 1–4 still apply to one or two cuts without a height restriction.

---

## Part: associative

### Associativity with one inner interchange

**Claim.** With the variable rule, $A,I_j$ for a single $j>0$ reflect inhabitation in all finite contexts and all dimensions. Use the whiskering equations of §1 of *One or two inner exchanges without unit or associativity equations*, including the mixed instances there. We prove the claim for this possibly larger family. In particular no equation distributes a whisker over a composite. This last distinction matters for the proof.

Use the rank argument of *Wide associativity and units by separate composition cuts*, §§1–2 and 5–7, on the **free** preceding algebra as in the exchange note. Impose the same generic identity prescription, associativity of mixed products at each cut and the one family of exchanges. Identities are ordinary nullary operations at their output rank. No unit, padding or identity-preservation equations are imposed. At cut zero use only the allowed strings (at most one factor above dimension one). The lower-face and positional checks are the separate checks for associativity and exchange in the two notes. In particular every word equation is true and (ii) holds. We give the rank operad, a resolution with its chart maps and the proof of the profile equivalence. These are the parts of the argument that depend on this choice of equations.

## 1. The discrete operad

Fix rank $r$, with lower coefficients in free syntax $L$ through rank $r-1$. Use top slots at fixed sorts, free remaining heads and the mixed products as in the exchange note. Denote the operad modulo the stated equations by $O(L)$. An expression may be viewed as a tree with all maximal lower expressions already evaluated in $L$. To inspect a coefficient one may work with its own expression at the earlier rank. A declaration with a composite boundary is still atomic. The following description applies also with no free variables, and with independent input names forgotten.

Flatten consecutive occurrences of the same product cut. Each list has at least two entries of ranks strictly above the cut. In a lower coefficient expose the full list at that cut if it has such a root. The outer cut of a product is invariant, since exchanges at its root preserve that cut. For cut $j$ the flattened factors are unique modulo equality inside the factors. The only root equation there is associativity. In particular the $j$-string of **any** cell above $j$ is well defined and nonempty, using a singleton for another root. These assertions follow by induction on an equation proof, expanding a lower coefficient by its preceding-rank description. In a list at cut $k>j$ the remaining root equations are adjacent exchanges. To see precisely which exchanges can occur, use the following representation.

1. Read the initial $k$-face as its $j$-string. A factor of the $k$-list will be called an event. Read its $j$-string and take the interval from the first through the last entry of rank $>k$, including any intermediate entries. There is at least one. The remaining prefix and suffix have ranks at most $k$. The interval, as a list of actual factors, is its label.
2. Replace the consecutive string of source $k$-faces of that interval by the string of target $k$-faces, flattening at $j$ and keeping terms of rank at most $k$ unchanged. Each of the two strings is nonempty. The unchanged outside strings are exactly the prefix and suffix. The event is recovered by adjoining these strings to the label. For a factor with another root this convention takes the entire factor as a singleton label and the entire string as input.
3. Retain wires from each output position to its next use, including the initial and final positions. Order events by the transitive closure of these dependencies. A swap of neighbours is possible precisely when the second event uses none of the outputs of the first. Indeed one implication follows by displaying the two operands of the exchange. Conversely, the outputs of the first occupy a nonempty interval, so the second input is wholly on one side. Cut between the two intervals, allocating the gap to either side. On each side take the active label with all the stationary entries on that side. This is the required pair of terms for the exchange. All choices of cut in the gap give the same opposite rows by associativity. Both rows have a stationary factor from the other event, so they retain their $j$-root. In particular a factor of the $k$-list cannot become a further $k$-list by this change.
4. Thus the wiring and labels are unchanged, and the orders of execution are exactly the linear extensions. Indeed any desired first minimal event can be brought forward across the preceding events, and then one continues on the suffix. The swap test is unchanged after a disjoint swap. Equivalently at each stage the enabled events occupy disjoint consecutive input intervals, and firing any of them leaves the other intervals intact. There is no ambiguity on repeated labels. An automorphism fixing the initial ordered wires fixes the events consuming them, then their ordered outputs, and so on, since every event has an input. Alternatively recover the events of any given writing in turn from their leftmost input wire.

For rigour in the recursive description, an exposed $k$-factor either has another root, or is already atomic. In a $j$-row the high entries of the label, stripped of their outside padding, are retained as individual $j$-factors. One recurses into those factors, not into a recomposition of the label. A lone factor with no $j$-root is itself a proper subterm of the $k$-list. For the descent at fixed rank use the following invariant measure. Give a top leaf or non-product head weight one plus the weights of its top inputs. At a product take the sum on rank-$r$ operands, plus one if both have rank $r$. This is invariant but may tie on unary products. Break ties by the number of **changes of cut** on the longest top branch (count the first product block, count a head as a separator). In a swap, each moving term of rank $r$ retains the surrounding $k,j$ blocks, as both rows always have outside padding. Use this second measure only when passing through a full root block to a different root. Thus the recursion terminates. The same description at a lower rank includes equations entirely inside lower runs. A contiguous lower run of events is specified by its product in $L$, hence by exactly its own labelled wiring, with its order immaterial up to the same swaps. These observations prove the description in both directions, by checking each generator of equality and then realizing each change of order.

They also give decidability on finite words and free symmetric actions. Transport the input names through the wiring and recursively through each label. No return to an unlabelled expression can permute its independent top occurrences. The absence of empty strings in step 2 is essential.

## 2. A category of presentations

We construct a simplicial operad $B(L)$ by taking nerves. Objects are freely grafted trees. The following are the elementary nodes.

* Use the free heads of the rank presentation.
* Use a list at any one cut, with rank-$r$ inputs and individual lower coefficients, at least one top input and at least two entries.
* At $k>j$ allow a simultaneous group of $m\ge2$ events. Its data are one $j$-list of individual entries (top inputs or lower coefficients) in spatial order. Mark its entries of rank $>k$ by event numbers $1,\ldots,m$ in weakly increasing order, all numbers used. Other entries are stationary. There is at least one top input. Read the group in any serial order at $k$. For an event keep its own entries, use the target $k$-faces of earlier events and source $k$-faces of later events, and retain the stationary entries. Multiply the row at $j$. Multiply the rows at $k$. The result in $O(L)$ is independent of the order by §1.

Inputs of a node are always independently named and all permutations are allowed. There is also the operadic unit, the tree with no nodes. Each node has a globular chart. For a list take its consecutive discs glued at its cut. For a group take the **one spatial list** of discs glued at $j$, including stationary discs. For heads use their original arities. The readout of a group is the preceding serial formula, valid in the rank theory on that chart. Keep the lower labelling of every chart.

An arrow expands nodes. The choices below specify a single expansion from one node. The trivial expansion is allowed. A lower-only product in an expansion is stored as **one coefficient**. Its value must be the indicated product. Coefficients are never arbitrary factorizations of a prescribed entry.

* A head stays fixed. A list can be bracketed into lists at the same cut. Group consecutive lower entries by products as desired. Each node with a top input still has at least two entries.
* For a simultaneous group take an ordered partition in **time** of its events into nonempty subsets. Within each part retain the original spatial order. For a part use the spatial list with outside events replaced by the indicated faces, each face kept as **one entry**. For a singleton use a $j$-list. For a larger part use the simultaneous node on the remaining events. Allow bracketing at $j$ underneath either node, grouping consecutive spatial entries. At a simultaneous node a grouped entry may contain moving entries of only one remaining event. A part entirely below rank $r$ is evaluated in $L$. Combine the successive parts by a bracketing at $k$, allowing consecutive lower parts to be evaluated together. If there is just one part there is no surrounding $k$-product.
* For the record of a partition, consecutive lower-only parts at the same coefficient are recorded just by the set of events they evaluate. Their ordering does not enter the expansion. They are independent on the spatial list. In the chart use the common value of the product in the rank theory.

Retain the indicated consecutive blocks and allocation of events in these instructions. In particular a grouping does not infer a splitting from a coincidental equality of values in $L$. Expanding a tree means expanding each node independently and grafting along the existing edges. Composition substitutes bracketings and refines the ordered parts, taking unions at merged lower entries. When a grouped entry becomes stationary, its face is precisely the product of the corresponding faces. It can therefore be grouped as one entry in the composite expansion. This verifies closure and associativity, including a further expansion of a simultaneous part. Each expansion gives substitutions **from the new node charts into the original chart**. They use only the indicated expressions, with lower-only runs evaluated as formal products in the original chart. They match on internal edges and compose literally in the rank theory by the same associativity, face and exchange calculations. In particular an arbitrary factorization of a fixed input face in $L$ does not induce a map of charts.

## 3. Topology of the presentations

We give details of the nerve comparison, since a graph of serial swaps alone would have loops.

For a fixed operation with root $k>j$, use its finite partially ordered set of events from §1. Mark events of rank $r$. There is at least one marked event. A schedule records an ordered sequence of times for the marked events, allowing ties, and for every other event its coincidence with one of these times or its location in an open gap, including the two outer gaps. Require strict increase on dependencies, meaning a schedule is realizable by such real times. Order schedules by **refinement**, splitting ties and retaining existing strict comparisons with marked events. For an event tied to a marked time that splits, this allows positions between or immediately outside its resulting times. A gap has no internal ordering recorded. The schedule poset has contractible nerve. Indeed decompose the open convex region of real time assignments strictly increasing on dependencies by the hyperplanes comparing each marked time with every time. The relatively open cells are precisely the schedules with this face order. To see the nerve assertion directly, first use **all** time comparisons. Clip to the unit cube and include its boundary faces, then discard faces on the cube boundary or violating strict comparisons. The remaining face poset models the open region by barycentric subdivision and renormalizing the weights on the retained vertices (discarded faces within the weak inequalities form a subcomplex). Forget the comparisons between unmarked times. Over the refinements of any schedule the full orders are exactly those retaining its specified strict comparisons, another nonempty open convex region by the same argument. Quillen's Theorem A gives the assertion.

Send a presentation to the schedule obtained by flattening the outer $k$-lists. A group contributes one tied time. A lower coefficient in the list contributes its lower run. An ordinary rank-$r$ row contributes one marked time. The assignment is a functor. In particular inserting a $j$-subtree at a moving entry does not split its event. For other cuts with no root exchange, and for heads, take the one-point schedule.

We use the following elementary nerve test. For every chain of schedules, including repetitions, take the category of lifts of the chain to presentations with natural transformations over the identity chain. If all these categories have contractible nerve, the functor is a weak equivalence on nerves. Indeed form the bisimplicial set of rectangular diagrams with constant schedule vertically. Vertically the comparison to the schedule nerve is an equivalence in each horizontal degree by the test. Horizontally, at any fixed vertical height one has the nerve of strings of vertical arrows with arbitrary commuting horizontal maps. Evaluation at the initial object of a string is a homotopy equivalence to the presentation nerve, by the constant string and the natural transformation given by the string arrows. Taking diagonals proves the test.

Here is the verification for a chain. We detail the bookkeeping for lower-only entries and for a moving input with composite faces.

**Independent subtrees.** Expose the full outer $k$-block. In its marked rows expose the $j$-block of each row if present, including $j$-bracketings below simultaneous nodes. What remains on top inputs is the family of subtrees for the individual rank-$r$ factors of the event labels in §1. A row with no $j$-root has its single subtree instead. The cuts at these boundaries are invariant. Every expansion transmits these subtrees intact except for expansions internal to them. This includes a subtree whose root is $k$ below a nonempty $j$-block. They therefore give independent strings of arrows in their own presentation categories. All ways of grafting them back are allowed, since the external data use only their fixed sorts. Their string categories are contractible by induction on the measure in §1 and initial evaluation. We describe the remaining external category with these subtrees represented by named slots.

**Outer brackets.** In any lift, keep a $k$-list boundary exactly where forced by the schedule history. Initially flatten the outer $k$-lists to a single list, or to the sole group if there is just one. Each time a tied group splits into two or more successive parts, keep its new outer $k$-list as a subtree at that position for the rest of the chain. Keep a single list there, flattening all further optional brackets within that list. A split includes separating a nonempty lower interval from a marked time. A segment with just one marked part and no separated events retains its group or row. Existing list edges cannot be lost in an expansion, so each of the specified boundaries is present in every lift. A boundary persists even if the two sides have adjacent lower runs. Keep the actual lower entries in each list for now.

This flattening is a functor with a natural arrow to the original lift. Indeed a map of lifts over fixed schedules only brackets lists, groups lower entries and brackets at $j$ within rows or groups. It cannot introduce a temporal split. After flattening, each of its lower groupings still groups consecutive entries in the same retained list. The horizontal maps of the chain still expand previously tied nodes at their positions. Restoring the optional brackets commutes with these maps by substitution of consecutive blocks. This gives the stated natural arrow even when extra brackets were introduced partway along the chain.

Now merge every consecutive lower run **within each retained list** to one coefficient. There is a natural arrow from the flattened lift to this lift. At creation of a list its lower runs are either initial gaps or specified sets of newly separated lower events. At subsequent stages any new separation is inside a new retained child list. Thus the runs at an existing list stay fixed as products, and all earlier groupings map to the merged ones. For a lower-only run the product is independent of the order chosen in that gap by §1. The event allocation at a split is determined by the chain since the events previously tied there have specified subsequent times or gaps. Each such gap at this split is a single run, even if the schedule forgets its division from a neighbouring list's gap. The preceding time fixes this division uniquely. These observations give naturality on the recorded allocations as well as on the trees.

**Spatial brackets.** With those temporal lists and merged entries fixed there is an initial spatial choice, as follows. Initially write out each marked row or tied group in its full $j$-factors. For a group this means the spatial list of the disjoint labelled intervals with the actual stationary strings in the intervening gaps. The intervals are uniquely located by the input wires at that time. In a subsequent split use the projected spatial lists of §2, with **one unsplit entry per projected factor**. Continue to project these lists at further splits. Retain stationary entries as they stand. At no stage split the face of a factor, even if its value admits a long $j$-factorization. Use no optional spatial brackets. A row which was an opaque single event cannot be part of a nontrivial tie, since it uses the entire nonempty string.

This prescription defines a lift. Every other lift with the specified temporal lists receives a unique bracketing from it. Initially this is unique factorization at $j$, with the brackets specified by the target tree. During a split, a block already grouped by the target which ceases to move projects to the product of the individual projected entries. A surviving block retains its previous grouping. Further target brackets only group consecutive entries on those lists. This proves by induction that the prescribed map exists at every stage, including when the newly stationary entry has a composite value. A lower grouping cannot straddle two still moving events at a simultaneous node. Its endpoints are forced by the nonzero lengths of the individual $j$-strings and their order, even with repeated equal letters. At a temporal split the event sets of the lower entries were already fixed. Thus the maps commute with the recorded expansions, and are unique. This proves initiality. In particular separately taking the finest spatial factorization at **each** time, ignoring the preceding projections, would not give this proof.

The two natural arrows on brackets and the initial spatial choice give contractibility. For an ordinary list root with no exchanges the same argument simply flattens that cut and merges lower runs (or uses the full factorization and brackets from it). For a free head only the independent input subtrees occur. The induction starts with slots and nullary heads. The nerve test proves the profile equivalence $B(L)\to O(L)$. The name transport of §1 shows freeness on both sides.

## 4. Action and return

At each simplicial degree a chain of expansions is freely grafted from chains beginning at individual nodes. Indeed all edges in its initial tree persist, and the expansion instructions specify the restriction to each initial node at every stage. For such a chain use the chart of its **first** node. On dropping the first vertex use the graft of the remaining chains, pulling the diagram back to their charts by the first expansion. For the other faces compose or truncate the expansion instructions. These maps agree on intersections by the chart calculation of §2. A repetition gives the degenerate operation. The terminal value throughout is the initial readout.

Consequently the cylinder lift of §5 of the A,U note defines operations and paths by induction on nondegenerate simplex dimension, extending the boundary and the terminal prescription into the Kan output sort. For a many-node initial tree graft the operations and feed the paths through its edges. The construction commutes with permutation by choosing the indicated spatial or list order, with the original slot order for a free head. It works on formal coefficients before evaluation as well. A change of lower labelling keeps the explicitly supplied lists, blocks, event allocations and chart substitutions. Whether a step is trivial depends only on those instructions, not on equality of specialized labels. The canonical maximal factorizations used in §3 are **only** for the proof of equivalence. They are never required to be natural.

The mapping-space comparison, higher heads and joint return of §§6–7 of the A,U note now apply with the free symmetric actions as in §3 of the exchange note. Return one rank at a time to the original context. This proves the claim. The discrete description gives a word test, or one may use explicit equality traces and the total recursive bound of §8 of the A,U note.

---

## Part: overlap

### Two orders of a shared boundary

This argument uses the variable rule. There are two obstructions without unit equations.

* $A,I_a,I_c$ with $0<a<c$.
* $I_a,I_b,I_c$ with $0<a<b<c=b+1$.

Write $d=c+1$, $n=d+1$. The failing type is in dimension $n+2$. The argument uses the mixed exchange at the highest common cut, even in the second example. The second example also uses the ordinary equal-height exchange there.

**Convention on (ii).** I use the displayed axiom on an application $\operatorname{coh}_{P,w\to w'}[\sigma]$ for the accepted pair, with a well-typed tuple in the theory in which the application is formed. In particular one application below has a tuple typed by conversion. All instances of (i) needed below, and all substitutions used to generate further equalities from equality proofs, can be taken kernel-typed. If (ii) *itself* is restricted to kernel-typed tuples, the last argument does not establish these two negative rows for that restriction. This is separate from allowing arbitrary ill-typed substitutions, which we never do.

## 1. Two contexts

Juxtaposition in a formula with a specified cut means binary composition there. Write $s_l,t_l$ for faces. Take independent $d$-globes $u,v$, replacing each top by a parallel pair $u_0,u_1$ and $v_0,v_1$. They are put in consecutive positions along cut $a$ as detailed below. All lower faces within a globe are the ordinary distinct globe faces, subject only to the specified gluing. Write $u^-,u^+$ for their common $c$-ends, and similarly for $v$. Call the resulting globular context before adding changes $G$.

**Associative case.** Insert another globe $g$ of dimension **$c$** between the two at cut $a$. Adjoin the two $n$-variables
\[
 X:u_0 *_a g\longrightarrow u_1 *_a g,\qquad
 Y:g *_a v_0\longrightarrow g *_a v_1 .
\]
The following are two pairs of rows in execution order, each pair to be composed at $c$:
\[
 H=(X *_a v^-,\ u^+ *_a Y),\qquad
 K=(u^- *_a Y,\ X *_a v^+).
\]
The intermediate $c$-faces agree by A, as do the two outer $c$-faces across the orders. These are ground equations on $G$.

**Three exchanges.** Glue the two pairs directly at $a$. Write $L_e(z)=z *_a v_b^e$, $R_e(w)=u_b^e *_a w$, where $u_b^-,u_b^+$ and $v_b^-,v_b^+$ are the $b$-ends. Adjoin
\[
 X:L_-(u_0)\longrightarrow L_-(u_1),\qquad
 Y:R_-(v_0)\longrightarrow R_-(v_1).
\]
Use
\[
\begin{aligned}
 H&=(X *_b R_+(v^-),\quad Y *_b L_+(u^+)),\\
 K&=(Y *_b L_+(u^-),\quad X *_b R_+(v^+)).
\end{aligned}
\]
Here and below the ground equalities on $G$ are
\[
 L_-(z)*_b R_+(w) = R_-(w)*_b L_+(z)
\]
for $z,w$ the indicated $c$-faces or $d$-cells with at least one $c$-face. These are $I_a$, since $c=b+1$. In particular they match the intermediate and outside $c$-faces as required.

**The four sides.** In either case write $H=(p,q)$ and $K=(p',q')$. Each gives a square. Its four corners are the $c$-products of one $d$-face of each row. Its edges are the $c$-products of one moving row and one face. Index the corners by $(i,l)$ for $u_i,v_l$. Call the two routes $P$ (change $X$ then $Y$) and $Q$ (change $Y$ then $X$), composing at $d$.

The corresponding edges of the two squares are opposite orders of an exchange, modulo the indicated ground equations. In the first case the $X$-edge compares the orders of $X,v_l$ at $a$, using $u^\pm *_a (g *_a v_l)=(u^\pm *_a g)*_a v_l$. The $Y$-edge uses $u_i,Y$ and the other reassociation. In the second case the $X$-edge compares the orders of $X,R_+(v_l)$ at $b$. For instance the stationary partner
$R_-(v_l)*_b L_+(u^+)$ is $L_-(u^+)*_b R_+(v_l)$ by the ground equation. For the $Y$-edge take $Y,L_+(u_i)$, using the reflected equation. In both cases the two moving inputs of each edge comparison are **raw composable**, of dimensions $n,d$, exchanged at $c=d-1$. The four corner equalities are the same exchanges with the moving $n$-variable replaced by its $d$-face. Include these ground corner equalities in both examples. This exhausts the needed lower equations.

## 2. Making those seams exact

Here is a way of doing the calculation at a convenient lower presentation without changing the eventual query. Use $H_0$ for the free raw algebra functor. Let $M$ be the algebra over $G$ of terms allowing the preceding **ground** word equations by conversion. Include the equations on faces and their restrictions to subdiagrams, retaining the words with their particular variables. We give details of what is needed of $M$ to avoid any global strictification assumption.

In this example every ordinary strict position tree on $G$ embeds in $G$. Indeed at the bottom of each iterated hom there is a globe with alternative parallel tops, and the only concatenation of columns is the indicated line at $a$. A positive-dimensional choice in each globe is a single generator or identity there. There is no composable pair of successive nonidentity arrows within a globe at any level. The same assertion holds in every positional subtree. The specified word equations have identical positions on the two sides. On a subtree containing those positions each is still an instance of the word axiom, with its actual variables.

One explicit construction of $M$ is to work simultaneously on these subtrees and $G$. Use variables and all raw operations on tuples matching modulo the ground equations. Allow in addition a generic coherence on a subtree between any two already constructed parallel terms of identical strict value using the entire subtree, applied at the inclusion of this subtree. Take the least closure by formation. Compare expressions by the ground equations and constructor congruence, keeping the extra generic heads fixed. One may use typed tuples with all their lower components displayed. All these terms evaluate in the surface by induction, including the extra heads, whose generic types are formed on their own tree. The same induction gives an interpretation in surface terms after adjoining $X,Y$. Only inclusions of subdiagrams are needed for these extra heads. Equality of their instances requires no replacement of the generic type.

Every term restricts to the subtree of its ordinary positions. For raw operations this follows by union of the argument positions, as in §2 of *Wide associativity and units by separate composition cuts*. For an added coherence it is true by its support condition. A ground equation preserves this union, so every equality restricts as well. More explicitly each step in a subexpression uses only variables of that subexpression, and the entire positional subtree of a tuple entry is included in that of the application. Thus matching of a restricted tuple is preserved. On a common face the restrictions are literally the restrictions of the same written expressions modulo the restricted equations. It follows that parallel equal-image terms in $M$ have comparisons both ways with identity image. Start with a raw representative of any strict cell on $G$ and fit its boundaries by these comparisons in increasing dimension. This is the arity lifting argument of the A,U note, so $M\to F(G)$ is a raw trivial fibration. In particular $H_0(G)\to M$ is a weak equivalence.

Let $Z$ be the free raw extension of $M$ by $X,Y$ with the displayed attaching maps. The map
\[
                       H_0(\Gamma)\longrightarrow Z
\]
is a weak equivalence by left properness, pushing out along the two free boundary attachments. The inputs here and for the return below are identified in §8 of the A,U note. The algebra $Z$ maps to surface terms modulo conversion on $\Gamma$ by the preceding interpretation and freeness. For this last map only a **raw** algebra on surface terms is needed. At each fixed interpreted type take surface terms at that type modulo the relation, transporting along convertible types. To apply a raw head choose representatives of the tuple at the prescribed types, using conversion. Congruence on the components makes the result independent of the choices. Raw generic type formation and substitution into a surface tuple use only the raw constructors. Equivalently one can evaluate expressions of the free extension recursively by the same instructions.

## 3. Two paths and their images

In $Z$ all the rows in §1 fit literally at the level of algebra elements. Use the generic $I_c$ **comparison head** on the two $n$-discs glued at $c$, oriented from $P$ to $Q$ in both cases. Call the resulting $(n+1)$-cells $H_*,K_*$. Use the generic mixed comparison heads of §1 to relate corresponding edges of the two squares from $H$ to $K$. They have the correct faces in $Z$ by the ground equations. Whisker and compose them in route order to get
\[
                 P_*:P_H\longrightarrow P_K,\qquad
                 Q_*:Q_H\longrightarrow Q_K.
\]
All comparisons exist as raw heads, since their cuts are positive and the two orders use their full generic paste. The two parallel cells of interest in $Z$ are
\[
                      H_*;Q_*,\qquad P_*;K_* .
\]

In the surface, corresponding edges are definitionally equal by (i) on the raw tuples of §1. Hence $P_H\approx P_K$ and $Q_H\approx Q_K$. The edge comparisons are identities by (ii). After this conversion $P_*,Q_*$ each compare in both directions to the identity of their route. Indeed over two composable $n$-discs the composite of whiskered identities compares to the identity of the composite by a full-support coherence. Apply it to the two route edges. The two tiles themselves are convertible to each other by (ii), each equalling the identity on its $P$-route. This last use concerns the actual tuple of rows, matched by the lower conversions. It suffices that the two tiles have the same converted source and the same converted target. There is no need to infer equality of the boundaries of an identity by inversion of term equality. Whisker the two comparisons for $P_*,Q_*$ and use the ordinary temporal unitors to obtain a surface comparison of the displayed cells. Here the unitors are cells, with no unit axiom assumed.

## 4. A raw separating model

Here is a direct way to check the obstruction, including at nonconsecutive cuts in the associative example. Use ordinary strict labels in the free strict category on $\Gamma$, projecting Gray values to cartesian ones. In an $n$-label there is at most one occurrence of each of $X,Y$. They cannot occur in two different factors of any composition at a cut **below $c$**. We verify both facts.

* In the associative example project the hom line at $a$ onto its middle column. That column is a globe of dimension $c$ in global degrees. Each change requires the top $g$ there. Two disjoint factors below $c$ cannot both contain it. At cut $a$ this follows by the intervals of the line, above $a$ by restriction to the middle globe, and below $a$ by suspension. More formally send the changes to identities on their common middle projection, collapsing the other columns and identifying their alternative tops. For the count of $X$ project instead onto the first column, taking $u_0\to u_1$ as a single generating $n$-disc, and similarly use the last column for $Y$. A top disc occurs at most once.
* In the three-exchange example the same two outer projections count $X,Y$. Each uses **both** columns at $a$. Between $a$ and $b$ both require the transition through the same lower globe boundaries in each column. At $b$ the two column states form the directed square of pairs of signs. A factor containing $X$ must traverse the first step from $(-,-)$ to $(+,-)$ and one containing $Y$ must traverse the first step to $(-,+)$. Whiskering can extend either path but cannot start either required step after the other. To formalize this test, evaluate through dimension $b+1$ in the ordinary product of the two globe columns, identifying alternatives above that dimension. On the two-column interval the hom at $b$ has just those four objects with the coordinatewise order. The two indicated steps persist in every containing path by composition, with higher compositions preserving the $b$-endpoints. There is no further cut below $c=b+1$.

Keep the strict labels below $n$. At $n$ give a label also a serial order of its changes. At $n+1$ allow any integer between two such orders of the same strict label. Above this use identities only. There are no generating strict cells above $n$. Interpret an $n$-head by reading its ordinary positions in a fixed recursive order, with temporal concatenation in execution order. Within a position use the input order. A single change has unique order. For two changes put $e(XY)=0$, $e(YX)=1$.

The following rule defines the integer of an $(n+1)$-head. Sum the input integers over its ordinary $(n+1)$-positions. Add
\[
                \epsilon\,(e(\mathrm{target})-e(\mathrm{source})),
\]
where $\epsilon=1$ precisely if there are two changes in **distinct** $n$-tracks of the generic tree, separated at cut $c$ with $X$ in the first and $Y$ in the second. In all other cases the extra summand is zero. A track identifies $n$-positions joined by $(n+1)$-generators. Use the ordinary tree after projection. The tracks have distinct occurrences, irrespective of equality of the assigned cells.

For clarity, the checks that this defines a model are as follows. In an ordinary tree a track is obtained by descending through the ordered columns $n$ times and then taking the connected string of objects. Every higher cell has the same tracks on its two $n$-faces. The input changes on one track are constant since each $(n+1)$-input has identical strict endpoints. Two tracks have a well-defined first separating cut, the depth of their first different ordered columns. It cannot be below $c$ by the preceding factor test, and at cut $d$ the temporal order is forced. At cut $c$ its spatial orientation is unchanged on restricting to any subpaste containing both. These assertions follow also by decomposing an ordinary tree into products of hom columns one level at a time.

For a substituted expression over this tree the integer is the sum on its strict $(n+1)$-positions plus the same correction computed on the ambient tracks. Indeed grouping positions adds the integers by strict multiplicity. If the two changes are together in a substituted $n$-track, all variation in their serial order occurs inside that track. The successive inner corrections telescope along its string of $(n+1)$-steps. The external correction is then zero. If separate, no inner term with only one change contributes a correction and the separating cut and orientation are preserved by flattening. If both belong to a single original track there is no correction at all. This proves the formula by induction, including identities and a track carrying both changes from the outset. For an $(n+2)$-head the two sums agree because in the ordinary tree each generating $(n+2)$-position equates the integers on its two parallel $(n+1)$-faces, and composition adds these equalities. The corrections have the same endpoints and same track data. Thus the two integers are equal, as required. Higher heads are forced.

The lower interpretation extends over $M$ since all its data come from $G$, with no changes, so the extra orders are empty, all integers zero and the ground equations hold. Therefore we have a raw map from $Z$ into this model. The four edge comparisons have value zero since they see a single change. Their whiskerings and pastes contribute zero as well because changes added by a temporal neighbour have separating cut $d$. The two tiles both go from $XY$ to $YX$. The first has the spatial order $X,Y$ and contributes one. The second has spatial order $Y,X$ and contributes zero. Temporal composition of comparisons just adds. Hence the displayed two cells have distinct integers and admit no higher comparison in either direction.

## 5. Return to the requested kind of type

For precision, the weak equivalence of §2 suffices even though it need not lift cells on the nose. One can use the following standard model-category argument. Factor it as a trivial cofibration into $B$ followed by a trivial fibration onto $Z$. Retract the trivial cofibration using fibrancy of the free raw algebra. Lift the entire parallel pair in $Z$ into $B$ by the trivial fibration, including its common boundary. Project by the retraction to get a raw parallel pair. A raw filler would give a filler between the lifted cells up to invertible transport, since the inclusion followed after the retraction is homotopic to the identity on $B$. Projecting to $Z$ contradicts §4.

Here is the transport detail in both directions. A homotopy of the two maps on $B$ gives an equivalence of the two diagrams of the **parallel pair**, by precomposing with its free cofibrant globular arity. It remains an equivalence after mapping into any fibrant target. Existence of an extension to the next globe is constant on components of this diagram space since restriction from the globe is a fibration on derived mapping spaces using a right frame and the free sphere cofibration. Vertices are actual maps. Apply this first in $Z$, then in the raw algebra of surface terms. The latter has the extension by §3, so it has one on the image of the projected raw pair. Its type is exactly the image of the old raw type. A representative gives a surface term there by conversion. This proves failure in dimension $n+2$ over the specified finite $\Gamma$ without presuming that a surface tuple already had literal kernel seams.

The two-order construction is motivated by the middle-wire example of Response 3 in <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/conjectures/answered/relative-coherence-all-dimensions-r6-2026-11-20.md>. The integer calculation replaces the geometric separation for these examples.

---

## Verification (2026-12-22, thread "Settle what the surface may identify")

**Verdict: accepted, with scope qualifications. Q1 is false (wide relation). The fallback holds in the wide form in every finite context and dimension (variable rule), read at construction level. Q2 is answered under the response's two readings, which match the project's definitions (below). Q3: only the generic recursive bound.** Independently checked 2026-12-22 (`../../reviews/semistrict-surface-answers-2026-12-22.md`); originally: an independent check has been requested (ledger S65).

**Reruns (all pass).**
- `kcheck` (native checker, `checker/`) on `semistrict-surface-gray-kernel-braid.ktt`: 33 items, 0 failed, including both diagonal checks. The braid is a raw two-tier L term `braid(a, a) : seq(a, a) → seq(a, a)` over (s, t : ⋆, x : s → t, a : e(x) → e(x)), every composite binary.
- Agda cross-check (Agda 2.6.3, `--safe`): `kcheck --agda` exported all 57 coherence heads of the braid file and the heads degeneracy file, with 111 mark claims, and the certified checker (`SupportG ∅ ccV`'s `sideG`, `CheckWith`) proves each native verdict by evaluation. **Result: type-checks** (5 min). Reproduce from `checker/`: `./target/release/kcheck --quiet --agda agda/BraidCross.agda ../tools/researcher-checks/semistrict-surface-2026-12-22/*.ktt && cd agda && agda BraidCross.agda`. The generated module is not committed.
- `semistrict-surface-gray-kernel-check.py` (Python 3, assertions on): 686 disks (133 immediate), 5,488 writings, 6,860 edges, 64 overlap contexts, as stated.

**Q1, the diagonal braid (analysis §§1–3), checked at argument level.**
- *Conversion (§2).* Checked against the project's definition of ≈_S (clause (i) wide; clause (ii); congruence for coh comparing the head type over its own arity; well-typed substitution). Step 1: R, L, D are coherence-case coherences between U-equal words, so they are ≈ 1 by (ii) and wide U. The heads over the point comparing R and L, and D ; R with 1_e, are then congruent (coh congruence in the head type) to the endo coherence on 1_e, and that is ≈ 1 by (ii). Step 2: the naturality head R_p ; c → (c ▷ 1) ; R_q over the generic 2-disc has both faces ≈ c. This uses the wide unit law c ▷ 1 ≈ c, whose two sides are not raw-parallel, so it is exactly where the raw-parallel relation ≈ʳ blocks the argument. The head is then congruent to the endo head on c, which is ≈ 1. Step 3 (rebracketings): with A, the generic associators collapse by (ii). Without A, the surface 4-cell argument is plausible but was read only at construction level. Q1 contains A, so the negative answer to Q1 does not depend on it. The "U, I_j fail" row of Q2 does.
- *Separation (§3).* This adapts the list/bijection model of round-1 Response 1 (checked 2026-11-24 for CaTT) to two-tier L by projecting Gray values to ordinary strict values. Read at argument level. The crux is that every raw head of dimension n + 2 relates equal bijections. That follows from evaluating on the generic arity with distinct temporary colours, with at most one position per class. Not re-derived in full.
- *Consistency.* The failing context (a j-globe and a scalar on an identity) is not homotopical for L, and the failing type has dimension j + 4 ≥ 5. This agrees with `strict-surface-two-tier.md` Corollary 3: no failure through dimension 3, and none at homotopical contexts. It also sharpens that note's §3 remark, which guessed that the suspended Eckmann–Hilton pair is not ≈_{A,U,I⁺}-equal. That guess holds for the specific braid of round 1 but not for every writing: the binary writing of the analysis collapses (§3 "Which braid?").
- *Over CaTT (remark, not in the response).* The same calculation at j = 0 uses only data available in plain CaTT. So wide ≈_{U,I} should fail over CaTT in dimension 4 at (x, a : 1ₓ → 1ₓ). This is consistent with round 3, whose R3.2–R3.5 concern the raw-parallel relation ≈ʳ_{A,U,I} (round-3 prompt, clause (i) "raw-parallel"). [argued by analogy, not checked]

**Fallback, wide A,U (A,U part), read at construction level.** The proof is a rank induction with one coloured operad per composition cut, amalgamated over the shared identities, with no exchange imposed. Gap subdivisions ("charts") are kept functorially, so that no factorization of a lower cell is chosen. The rank operad is rectified by Berger–Moerdijk, and the return goes along a span of raw globular trivial fibrations.
- This is route 4.1 of `wide-au-surface.md`, with the two gaps noted there and in `strict-surface-two-tier.md` §5 closed. (a) The operad is built from lower data with all subdivisions retained, not from a quotient that identifies cells across arities. (b) No exchange is imposed, so the Eckmann–Hilton loop that blocks rectification with U and I does not arise. That loop is in fact what Q1's counterexample exploits.
- *Inputs:* the raw model structure for the variable rule (`raw-homotopy-variable-form.md`, independently checked 2026-12-16); left properness (unit-condition r6); the positional input (Gray relative-coherence r1 Part IV, verified 2026-12-14); round-3 Responses 5, 6 and 19, whose method is adapted. **Round-3 R3.5–R3.6 and R3.19 were never independently verified** (ledger S19). This response re-states the parts it uses (§§5–7) rather than citing their conclusions, but the independent check should treat §§5–7 as new.
- *Rank bound (§8).* With least inner exchange I_j and no I₀, types through dimension j + 3 need only the wide A,U equations, so every surface ≈_{A,U} ∪ {I_k : k ≥ j} is conservative through dimension j + 3 in every finite context. For j = 1 this is dimension 4. That improves `strict-surface-two-tier.md` Theorem 2 (b) (dimension 3) for the binary relations, though not for full image equality.

**Q2 (classification), read at construction level.** The table in analysis §4 and its three supporting parts (exchange, associative, overlap). The checks were the script counts and the reasons for each row. The positive rows reuse the rank argument with different operads: the exchange intervals of the exchange note, and the event wirings of the associative note. The negative rows are the two overlap contexts and the braid.

**Which readings match the project's rules.**
- *Clause (ii).* The response applies (ii) to every application whose tuple is well typed in the theory where the application is formed, including tuples typed only by conversion. This matches the project's surface (`surface-conservativity.md` §1.2: the surface coh rule types its arguments in the surface, and ≈ is used in (conv) throughout). It is also the relation that the containment proof of `strict-surface-two-tier.md` Lemma 1 covers: the partial-evaluation relation R contains (ii) at surface-typed tuples. The project's prompt fixed only the substitution closure (well-typed, R1 of `reviews/strict-surface-two-tier-2026-12-16.md`), not the tuples in (ii). The narrower reading, (ii) at kernel-typed tuples only, is a variant. Conservativity is downward closed, so every positive result transfers to it. The two no-unit negative rows do not.
- *Exchange at unequal heights.* The project's text says "with the analogous laws for cells of unequal dimension" (`surface-conservativity.md` §1.2: "its higher analogues"), and fixes no cut. In 𝔉 every reading holds, so the choice is a convention about the surface, not a fact of the kernel. The response's reading (the immediate common cut k = min(|a|, |b|) − 1) is the minimal one. Under the enlargement (exchange at all smaller common cuts), only the no-A, no-U row for three or more cuts is open.
- *For the design* (coherence insertion T₁, `two-tier-redecisions.md` §1.1) neither choice matters. T₁ concerns {A, U} gaps, which are positive under both readings, and the negative result for U with inner exchange holds under both.

**Consequences (carried through in this PR).**
1. S66(b) closes in the wide form, given this verification and the independent check: ≈ʷ_{A,U} is conservative over two-tier L (variable rule) in every finite context and dimension. So T₁'s scope covers wide A,U gaps, not only raw-parallel ones.
2. Inner interchange cannot be added to a units-strict surface in any form. U together with any I_j fails at dimension j + 4. So the insertion promise for inner-interchange gaps is limited to `strict-surface-two-tier.md` Corollary 3 (dimension ≤ 3, or ≤ j + 3 by the rank bound, and every dimension at homotopical contexts). Beyond that, an I⁺ gap may have no kernel inhabitant, and insertion must report it.
3. Left open (ledger S65, owned by this thread): (a) the raw-parallel relation ≈ʳ_{A,U,I⁺} over two-tier L, which the response does not address and which the braid does not refute (step 2 needs a wide equation); (b) the no-unit rows under the kernel-typed reading of (ii); (c) the no-A, no-U row for three or more cuts under the all-cuts reading of unequal-height exchange. These go to one follow-up prompt (`outbox/semistrict-surface-gray-kernel-r2.md`).
