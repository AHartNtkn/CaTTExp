# Relative coherence for Gray CaTT when only the strict quotient is Steiner

*A self-contained problem. Everything under "What is known" is proved and is not re-asked. Two earlier reports are cited by permanent link:*
- *[R1]: <https://github.com/AHartNtkn/CaTTExp/blob/3d6f058426f4140e46d572e1dde7d04640f585a9/notes/conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md>*
- *[R2]: <https://github.com/AHartNtkn/CaTTExp/blob/3d6f058426f4140e46d572e1dde7d04640f585a9/notes/conjectures/answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md>*
- *[M5]: <https://github.com/AHartNtkn/CaTTExp/blob/3d6f058426f4140e46d572e1dde7d04640f585a9/notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md> (§3 and its appendices).*

**What we are asking for.** In the Gray variant L of CaTT, relative coherence against the free strict Gray-enriched category is known whenever every Gray hom of the context is strong Steiner. Plain CaTT has relative coherence under a weaker hypothesis: the free strict ω-category of the context is strong Steiner. We ask whether that weaker hypothesis suffices for L too, in every dimension, or for a counterexample.

## 1. Setting

**CaTT** (Finster–Mimram, LICS 2017, arXiv 1706.02866).
- Contexts are finite lists of typed variables; types are ⋆ or t →_A u.
- Terms are variables or coh_{P, B}[σ], with P a pasting context, B an arrow type over P and σ a substitution into P.
- A context Δ is a finite computad, and every term t has a strict image π(t) in the free strict ω-category F(Δ).

**The Gray variant L.** It has the same syntax as CaTT.
- Every pasting context is a wedge of suspensions P = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ.
- Let λ be Steiner's chain-complex functor, ⊗ the tensor of augmented directed complexes and ν Steiner's ω-category functor (Steiner, HHA 6 (2004)).
- 𝔉(P) is the free strict Gray-enriched category on P (enriched in strict ω-categories with the Ara–Maltsiniotis Gray tensor), with homs 𝔉(P)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ).
- coh_{P, t → u} is allowed in two cases:
  - *coherence case:* ⟦t⟧ = ⟦u⟧ in 𝔉(P), and t, u use every variable;
  - *operation case:* ⟦t⟧, ⟦u⟧ are the source and target of the total cell of 𝔉(P).
- On ΣD¹ ∨ ΣD¹, with α : f ⇒ f′ and β : g ⇒ g′ in consecutive homs, the operation case gives the directed interchanger (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β), and not its reverse. On a single hom, L is CaTT.

**Free models.** For a finite context Δ, 𝔉(Δ) is the free strict Gray-enriched category on the computad Δ. Every L-term t over Δ has an image ⟦t⟧ ∈ 𝔉(Δ). The strict quotient of 𝔉(Δ) (Gray tensor replaced by the cartesian one) is F(Δ).

**The properties.**
- **ELid(Δ):** parallel L-terms t, u over Δ with ⟦t⟧ = ⟦u⟧ are joined by an L-term t → u whose image is an identity.
- **FULL(Δ):** every cell c : ⟦t⟧ → ⟦u⟧ of 𝔉(Δ) is ⟦w⟧ for some L-term w : t → u.
- **Strict-quotient strong Steiner:** F(Δ) ≅ ν(K) for a strong Steiner complex K (unital, strongly loop-free basis) whose basis is the set of variables, each variable sent to its atom.
- **Homwise strong Steiner:** every hom 𝔉(Δ)(x, y) is ν(K_{xy}) for a finite strong Steiner complex K_{xy}, and every word generator (below) is sent to an atom.

## 2. What is known

1. **CaTT** (Benjamin–Markakis–Sarti arXiv 2405.00398; Benjamin–Markakis arXiv 2406.12127 and the cited strictification results). Relative coherence against strict images holds in every dimension in every finite context whose free strict ω-category is strong Steiner with the variables as basis (SSC).
2. **Word basis ([R2] Part I).** For every context, each hom 𝔉(Δ)(a, b) is freely polygraphic. Its generators are the composable words (x₁, …, x_r) of positive-dimensional variables from a to b, of degree Σ(dim xᵢ − 1). If F(Δ) is strong Steiner, the endpoint graph (one edge per positive-dimensional variable) is acyclic, so every hom basis is finite.
3. **Characterization ([R2] Parts II–III).** Fix the set O of objects. Let W_O be the maps of L-algebras fixing O whose hom maps are ω-weak equivalences in the sense of Fujii–Hoshino–Maehara (arXiv 2406.13240, 2511.09849). There is a strictification adjunction S ⊣ R between L-algebras and strict Gray-enriched categories with objects O; on the free L-algebra A_Δ its unit is the term interpretation η_Δ : A_Δ → R𝔉(Δ). For every finite Δ:

   ELid(Δ) in every dimension ⟺ FULL(Δ) in every dimension ⟺ η_Δ ∈ W_O.

   Every free Gray hom of a finite context has only identity coinductive equivalences.
4. **Low dimensions ([R2] Part IV).** ELid₀, ELid₁, ELid₂ and FULL₁, FULL₂, FULL₃ hold in every finite context (global dimensions).
5. **An unrestricted obstruction ([R2] Part VI).** In (x, y : ⋆; f : x → y; A : 1_f → 1_f) with dim A = 3, ELid₄ and FULL₅ fail. That context satisfies neither Steiner hypothesis.
6. **Decidability ([R2] Part V).** Homwise strong Steinerness is decidable from Δ: reject endpoint-graph cycles; for every hom, compute the linearization λH of its word basis, test unitality and strong loop-freeness, and compare the complete actual face table of every word generator with its prospective Steiner atom table.
7. **Full unary theory and lifted multitensor ([R2] Parts X, XIII; [M5] §3).**
   - Let Q be the full unary theory of raw L (every raw head acting in a two-vertex crossing hom). Q-algebras carry a left semimodel structure Quillen equivalent to CaTT algebras (given SSC), and Q-SSC holds: a finite Q-computad with a strong Steiner basis and atomic actual boundaries has weak strictification unit.
   - Let E′ be the Batanin–Cisinski–Weber lift to Q-algebras of the multitensor E_r(X₁, …, X_r) = L(ΣX₁ ∨ … ∨ ΣX_r)(0, r). For an acyclic endpoint graph, each raw hom A_Δ(a, b) is a free Q-computad: the declared a → b variables, together with E′ applied to shorter homs along chains of intermediate vertices.
   - E′_r sends cofibrations between cofibrant inputs to cofibrations ([R2] Part XIII). It preserves weak equivalences and homotopy colimits separately in every input, for every r ≥ 1 ([M5] (3.1)). It does not preserve ordinary pushouts ([R2] Part XII).
8. **Homwise strong Steiner suffices** (from items 3 and 7). Induct on the endpoint order. The crossing part of A_Δ(a, b) is a homotopy colimit over chains a < v₁ < … < v_k < b of E′_{k+1} on shorter homs, so (3.1) compares it with the same diagram on the strict homs. On strict strong Steiner homs, E′ computes the strict Gray tensor up to weak equivalence: E′_r(νK₁, …, νK_r) → ν(K₁ ⊗ … ⊗ K_r) is weak for finite strong Steiner K_i. Proof: replace each νK_i by a finite Q-computad C_i on its strong Steiner basis (weak by Q-SSC; (3.1) holds for arbitrary inputs, [M5] App. D6 §0). Reduce to arity 2 by [M5] App. D6 (the iterated binary E′₂ → E′_r is weak on all inputs). For a globe in the second slot this is [M5] App. D4. For a general second slot M, induct on its cells: adding x : ∂Dᵐ → M′ gives a homotopy pushout on the E′ side by (3.1), and on the strict side ν(L ⊗ M′) ⊔ ν(L ⊗ Dᵐ) over ν(L ⊗ ∂Dᵐ) is a homotopy pushout of Q-algebras, because it is the strict image, by objectwise weak equivalences, of a pushout of Q-SSC basis computads along a cofibration (as in [M5] App. D3 §2); the cube lemma closes the induction. The declared generators are then attached along their actual raw terms by cofibrant gluing ([R2] Part XV). Q-SSC applies to the result exactly when each declared generator's complete actual face table equals its Steiner atom table, which is item 6's test. So η_Δ ∈ W_O for every finite homwise strong Steiner Δ.
9. **Cones and cocones.** For Γ a pasting context, the lax cocone context (apex X, legs q_v : v → X, cells q_h : q_s ⇒ h ; q_t) and its relative Gray cylinders are homwise strong Steiner ([R1] Parts III, V, VI), so they have ELid and FULL. For every strong Steiner computad Γ, these cocone cylinders have strong Steiner strict quotients (the quotient (Γ ⋆ D⁰) ⊗ Dⁿ → K sends atoms to atoms), but they are not known to be homwise strong Steiner. Their odd duals, the cone cylinders Dⁿ ⊗ (c ⋆ Γ) relative to {c} ⊔ Γ, are in the same position.
10. **The separating example ([R1] Part II).** Objects x, y, z; 1-cells f, g : x → z, u, u′ : x → y, v, v′ : y → z; 2-cells ξ : f ⇒ uv, α : u ⇒ u′, β : v ⇒ v′, ζ : u′v′ ⇒ g, δ : f ⇒ g. Put S₀ = ξ ; ((u ◁ β) ; (α ▷ v′)) ; ζ and S₁ = ξ ; ((α ▷ v) ; (u′ ◁ β)) ; ζ, and let J : S₀ ⇛ S₁ be the whiskered directed interchanger. Add 3-cells a, b : S₁ ⇛ δ and a 4-cell c : J ; a ⇛ J ; b. Then F(Δ) is strong Steiner with the variables as basis, but the Gray hom 𝔉(Δ)(x, z) is not Steiner: c keeps its common-whisker boundary J, which the Steiner atom of c omits. Nevertheless ELid and FULL hold for this context in every dimension, by item 11.

11. **Source–sink attachment.** Let Δ = Δ⁻ + c, where c's 0-source a has no incoming and its 0-target b no outgoing positive-dimensional variable.
    - By the word-basis parse of raw homs, A_Δ(a, b) is A_{Δ⁻}(a, b) with c attached as one cell along its actual raw terms. Every subterm's endpoints lie inside its term's interval, so no new crossing root appears. Every other hom is unchanged, and the same holds strictly.
    - So if η_{Δ⁻} ∈ W_O, then η_Δ ∈ W_O if and only if the strict hom pushout 𝔉(Δ⁻)(a, b) ⊔ c is a homotopy pushout of Q-algebras. Via the unary Quillen equivalence, this asks whether a single plain CaTT context is homotopical.
    - The same lemma holds in plain CaTT, using the analogous Quillen equivalence for CaTT's full unary theory W(ΣX)(−, +). The proof is the same, with CaTT's SSC on ΣΓ in place of L's one-cut theorem.
    - Applied three times, it settles item 10:
      1. first at (x, z), using item 8 for Δ − {c};
      2. then at (f, g) inside the hom, using SSC;
      3. then at (S₀, Δ) inside the graph S₀ →J S₁ ⇉(a, b) Δ, where c attaches as an arrow J ; a → J ; b.
    - Any counterexample to Q1 must therefore resist this peeling.

## 3. Questions

**Q1 (main).** Let Δ be any finite L-context whose strict quotient F(Δ) is strong Steiner with the variables as basis. Is the strictification unit η_Δ in W_O; equivalently, do ELid(Δ) and FULL(Δ) hold in every dimension? Prove it, or give a context and the least dimension where it fails. Item 10 is not a counterexample (item 11). A natural general route: every finite CaTT polygraph whose linearization is strong Steiner, with the generators as basis, is homotopical, together with the matching crossing-part comparison.

**Q2 (main, if Q1 fails).** Give a hypothesis that a type checker can decide, implied by homwise strong Steinerness, under which η_Δ ∈ W_O, and that covers the cocone cylinders and the cone cylinders of item 9 for **every** strong Steiner computad Γ and every n. A candidate: every hom's word complex λH is strong Steiner, and the failure of atomic face tables is confined to whiskers by cells of the same hom (the form seen in item 10). Alternatively, an exact decidable criterion for η_Δ ∈ W_O among strict-quotient strong Steiner contexts.

**Q3 (fallback, only if Q1 and Q2 resist).** Are the cocone cylinders of item 9 homwise strong Steiner for every strong Steiner computad Γ (not only for pasting Γ) and every n? If not, do they still have ELid and FULL in every dimension?

## 4. What counts as a solution

A proof or disproof of Q1 in every dimension. For Q2, a decidable hypothesis with a proof. For Q3, a proof for the whole family. Constructive connecting terms are welcome but not required.

## 5. Literature (searched 2026-12-22)

- Finster–Mimram, arXiv 1706.02866; Benjamin–Markakis–Sarti, arXiv 2405.00398; Benjamin–Markakis, arXiv 2406.12127.
- Steiner, HHA 6 (2004); Ara–Maltsiniotis, arXiv 1607.00668.
- Fujii–Hoshino–Maehara, arXiv 2406.13240, 2511.09849; Batanin–Cisinski–Weber, arXiv 1106.1979.
- [R1], [R2], [M5] above.

No published result was found on relative coherence for a Gray (lax-interchange) CaTT beyond pasting, globular, one-cut and homwise strong Steiner contexts.

# Researcher Response 1

## A directed interchanger as the middle wire

Round 3 (the problem above) has a **negative answer**. There is a 25-variable context $\Gamma$ of height 5 with the following properties.

* $F(\Gamma)$ is strong Steiner on the variables. Even the word linearizations of **all** Gray homs are strong Steiner.
* The first failures on $\Gamma$ are **$\mathrm{ELid}_6$ and $\mathrm{FULL}_7$**, in global dimensions. The two 6-terms have no connecting 7-term at all.
* **No hypothesis as in Q2 can cover all the specified cylinders**, even without the decidability requirement. For each $n\ge 0$ the cocone cylinder on this same $\Gamma$ contains the failing hom unchanged. The odd dual gives cone examples. This also answers both universal questions in Q3 negatively.

The two uses of the interchanger are essential. Put it at the **right** of one pair of faces and the **left** of the next. In the strict quotient it becomes a unit in both positions. In the second iterated Gray hom it is precisely the common edge of the [middle-wire counterexample, Response 3](../answered/relative-coherence-all-dimensions-r6-2026-11-20.md#researcher-response-3). The key step is to transfer that example with its *first* obstruction degree intact.

## 1. Declarations

Write $*_i$ in execution order, including whiskering. Use binary disk pastes with their usual recursive faces. Take
\[
\begin{array}{c|l}
0 & x,y,z\\
1 & f,g:x\to z,\quad u,u':x\to y,\quad v,v':y\to z\\
2 & \xi:f\to uv,\quad \zeta:u'v'\to g,\quad d,e:f\to g,\quad
    \alpha:u\to u',\quad\beta:v\to v'.
\end{array}
\]
Juxtaposition here is $*_0$. In the Gray square put
\[
 B_0=u\triangleleft\beta,\quad A_1=\alpha\triangleright v',\quad
 A_0=\alpha\triangleright v,\quad B_1=u'\triangleleft\beta .
\]
Use the operation head of the question
\[
 I:(B_0 *_1 A_1)\longrightarrow (A_0 *_1 B_1).
\]
Write $J=(\xi *_1 I)*_1\zeta:S_0\to S_1$, taking $S_i$ to be its literal faces. None of $I,J,S_i$ is a declaration. Complete the context by
\[
\begin{array}{c|ll}
3 & p_0,p_1:d\to S_0 & r_0,r_1:S_1\to e\\
4 & a_0,a_1:p_0\to p_1 & b_0,b_1:r_0\to r_1\\
5 & A:(a_0 *_2 J)\to(a_1 *_2 J) &
    B:(J *_2 b_0)\to(J *_2 b_1).
\end{array}                                                     \tag{1}
\]
In particular the cut in the last line is **2**. The left pair has 3-faces $p_i *_2 J$, the right pair $J *_2 r_i$. The binary heads at positive cuts are literal suspensions of ordinary CaTT heads. The binary heads at cut zero here have at most one higher input, apart from the separately specified directed $I$. These choices fix a well-typed raw L-context.

## 2. Two different tables

### Strict quotient

Here $S_0=S_1=S$ by strict interchange and $J=1_S$. For the basis complex use target minus source, writing $s=\xi+\alpha+\beta+\zeta$. Above the evident graph differential it is
\[
\begin{aligned}
\partial\xi&=u+v-f,&\partial\zeta&=g-u'-v',&
\partial d=\partial e&=g-f,\\
\partial\alpha&=u'-u,&\partial\beta&=v'-v,\\
\partial p_i&=s-d,&\partial r_i&=e-s,\\
\partial a_i&=p_1-p_0,&\partial b_i&=r_1-r_0,\\
\partial A&=a_1-a_0,&\partial B&=b_1-b_0 .
\end{aligned}
\]
A strong incidence order is
\[
\begin{gathered}
 x<f<d<p_0<a_0<A<a_1<p_1<\xi<u<\alpha<u'<y\\
 {}<v<\beta<v'<\zeta<r_0<b_0<B<b_1<r_1<e<g<z .
\end{gathered}
\]
Indeed $\partial s=g-f$ and the two degree-2 rows for the $p$ and $r$ families are $(d,s)$ and $(s,e)$ respectively. The lower rows in either family are $(f,g)$ and $(x,z)$. Above these rows one just takes the displayed pairs of parallel variables. For $\xi,\zeta$ the paths $uv,u'v'$ have endpoints $x,z$. This verifies $\partial^2=0$, unitality and the full atom tables, including the top declarations because the strict unit laws give their faces literally $a_i,b_i$. Inducting over the degrees now identifies the free strict presentation with $\nu K$ by [Steiner's basis theorems, §§5–6](https://arxiv.org/pdf/math/0403237). The table check at each degree takes place in the already identified lower skeleton.

### Gray hom

Let $H=\mathfrak F(\Gamma)(x,z)$. By the word basis its objects are $f,g$ and the four corners $uv,uv',u'v,u'v'$. Its arrows are generated by $\xi,\zeta,d,e,B_0,A_1,A_0,B_1$. Its 2-generators are $I,p_i,r_i$, then its 3- and 4-generators are $a_i,b_i$ and $A,B$. The two short homs are intervals, so $I$ is the only mixed word of degree at least two. All declarations in (1) go from a source to a sink.

In $\lambda H$, write $s_0=\xi+B_0+A_1+\zeta$ and $s_1=\xi+A_0+B_1+\zeta$. We have
\[
 \partial I=s_1-s_0,\qquad
 \partial p_i=s_0-d,\qquad \partial r_i=e-s_1.
\]
Above these the signed differences are the same as in the quotient. For a strong order use the list in §2 from $f$ to $g$, replacing the whole block from $\xi$ through $\zeta$ by
\[
 \xi<uv<B_0<uv'<A_1<I<A_0<u'v<B_1<u'v'<\zeta.
\]
Both $s_i$ have differential $g-f$. The two paths of the square have the same endpoints $uv,u'v'$. Thus the basis is unital, and through degree 3 every face table is atomic. The other homs have the interval, point or empty basis.

For $A$ the actual rows in degrees 2 and 1 are
\[
 (p_0+I,p_1+I),\qquad (d,s_1)
\]
while the atom has $(p_0,p_1),(d,s_0)$. For $B$ they are
\[
 (I+r_0,I+r_1),\qquad (s_0,e)
\]
while the atom has $(r_0,r_1),(s_1,e)$. Each discrepancy comes entirely from whiskering both faces by the same cell $J$ inside $H$. Hence this example also refutes the proposed word-complex plus common-whisker condition. The full-table criterion of round 3, item 6, excludes homwise strong Steinerness.

## 3. Keeping the dimension during source–sink attachment

Here is the finite-degree form of items 7 and 11 of the question. This step matters because an all-dimensional equivalence of criteria alone would not locate a failure.

For a comparison to a rigid strict target, write $L_k$ for prescribed-boundary lifting in **all** ranks 0 through $k$, with rank zero meaning surjectivity on objects. For a strict map of weak categories to such a target this is exactly essential $k$-surjectivity. If
\[
 X\xrightarrow{w}Y\xrightarrow{h}T
\]
are strict maps of weak categories and $w$ is a weak equivalence, then
\[
 L_k(hw)\ \Longleftrightarrow\ L_k(h).                         \tag{2}
\]
Use [Fujii–Hoshino–Maehara, Definition 3.1.2 and Lemmas 3.1.5 and 3.3.2](https://arxiv.org/pdf/2406.13240). The last lemma cancels the first map at the **same** finite rank. The targets below are free finite-dimensional polygraphs, hence rigid by [R2, Part I §7](../answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md#7-rigidity-of-these-finite-dimensional-homs).

Use $W$ for ordinary CaTT and $Q$ for the full unary theory of the ambient calculus, first L, then plain CaTT. Write $\iota:W\to Q$ for suspension. Use [R2, Parts X, XIII and XV](../answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md) and the plain version stipulated in item 11 ([Proposition X_C and its check](../../unified-engine.md), §5.3). Suppose the old raw hom $U$ is cofibrant and weak over the old strict hom $T_0$. Let $C_0$ be an ordinary finite computad presenting $T_0$ on an atomic strong Steiner basis. Suppose its variables have been assigned actual terms of $U$ over their basis cells with their literal suspended types. This gives a map
\[
 \iota_! W(C_0)\longrightarrow U
\]
over $T_0$, weak by unary SSC and two-out-of-three. Now adjoin ordinary declarations giving $C$, and on the ambient side attach the same variables at the source–sink pair, with precisely the assigned suspended boundaries. The new raw hom $U^+$ is the pushout
\[
 U\amalg_{\iota_!W(C_0)}\iota_!W(C).
\]
Indeed the new variables introduce no new crossing roots, and the unary free extensions impose exactly these attaching terms. The map from $\iota_!W(C)$ into the pushout is weak by gluing along a cofibration between cofibrant objects. Restriction and the suspension Quillen equivalence give a weak composite
\[
 W(C)\longrightarrow\iota^*\iota_!W(C)\longrightarrow\iota^*U^+ .
                                                               \tag{3}
\]
The first arrow is the unit on a cofibrant algebra, with all objects fibrant. This comparison lies over the new strict hom $T$ by its assignments on the generators. No atomicity of the **new** attachments has been assumed. Formula (2) therefore transfers every $L_k$ between the two comparisons to $T$.

## 4. Two applications of (3)

**First, $(x,z)$.** Take the old global context through dimension 2. It is homwise strong Steiner by the calculation of §2 restricted to the square, the two connectors and $d,e$. Thus its unit is weak by item 8. Take for $C_0$ the ordinary presentation of that word hom, including the 2-generator $I$ with its two binary path faces. Assign the four corner objects their binary paths, the square edges their displayed whiskerings, and $I$ the directed interchanger. The remaining assignments are variables. The faces match by the choice of the head of $I$. Extend to $C$ by (1) with all dimensions and cuts decreased by one, using the variable $I$ in the definition of $J$. Its strict category is $H$. The two bracketings for the connectors agree under suspension by construction. Formula (3) compares $W(C)$ to the actual raw $(x,z)$-hom over $H$. Every other hom is unchanged.

**Second, $(f,g)$ inside $C$.** Take this hom in the ordinary $W(C)$ of (3), so the applicable unary theory is the plain one. Now $C_0$ is itself the old ambient context. Its unit is weak by plain SSC. The object $f$ is initial in the incidence order and $g$ final, with no incoming and no outgoing generators respectively. The only paths from $f$ to $g$ are $d,S_0,S_1,e$. The only nonidentity step between them is $J:S_0\to S_1$, since the only placement of $I$ uses $\xi$ and $\zeta$. The old strict hom is therefore the free category on these four objects and one edge, an atomic strong Steiner presentation $M_0$. Assign these five variables the four actual terms and the whiskered term $J$ in $W(C_0)$.

The new ordinary presentation $M$ is
\[
 \begin{array}{c}
 d\ \overset{p_0,p_1}{\rightrightarrows}\ S_0
     \xrightarrow{J} S_1
     \overset{r_0,r_1}{\rightrightarrows}\ e,\\[2pt]
 a_0,a_1:p_0\to p_1,\qquad b_0,b_1:r_0\to r_1,\\[2pt]
 A:a_0 *_0 J\to a_1 *_0 J,\qquad
 B:J *_0 b_0\to J *_0 b_1 .
 \end{array}                                                  \tag{4}
\]
These are the ordinary binary whiskerings. Their literal suspensions under the assignment are exactly the declarations of $C$. Only this hom changes. Formula (3) now compares $W(M)$ with the raw $(f,g)$-hom over $H(f,g)=F(M)$. The two remaining intervals supporting $A$ and $B$ overlap. Neither is an isolated source–sink attachment in (4).

## 5. The first failure

Presentation (4) is the [ordinary middle-wire example](../answered/relative-coherence-all-dimensions-r6-2026-11-20.md#researcher-response-3) under the renaming
\[
 (f_i,g,h_i,\alpha_i,\beta_i)_{\rm there}
       \longmapsto (p_i,J,r_i,a_i,b_i)_{\rm here}.
\]
That result gives ordinary identity-image comparisons through degree 3 and a pair of parallel 4-terms over the same identity with no 5-term between them. Here are details of the obstruction and the degree count.

The 2-skeleton is globular. In the free weak realization the three consecutive homs are $Q',1,Q'$, with $Q'$ the walking parallel pair. Attaching $A$ and $B$ extends each of the two length-two homs to the walking 2-cell $D$. The whole interval hom is
\[
 (D\times Q')\amalg^h_{Q'\times Q'}(Q'\times D).
\]
The two possible length-two intervals cannot be used as disjoint factors. The composition data agree on the triple product, giving precisely this pushout. Inside it, between the opposite paths $p_0Jr_0,p_1Jr_1$, the diagonal hom is two squares glued on their perimeter. Indeed the old diagonal homs contribute the four perimeter edges, and each of the two paths through an intermediate corner supplies one product of two intervals as a compositor. Strictly the two squares give the same commutation by interchange.

For the mapping space between opposite corners of this double square, [Dugger–Spivak, §§4–5](https://arxiv.org/pdf/0910.0814) give four necklace vertices, the two perimeter routes and the two diagonals. Each triangle joins a route to its own diagonal. There is room for at most one interior vertex in a necklace, hence no higher nondegenerate flags. This is a circle over a single strict 3-cell. All other such mapping spaces over existing labels are points up to equivalence. The shorter intervals, side homs and lower cell fibres are contractible over each label. Equivalently, the [first-failing-degree theorem, Response 1](../answered/relative-coherence-all-dimensions-r9-2026-11-20.md#researcher-response-1) gives $3+1=4$ here. Its fixed-boundary clause is important. Concretely the two exchanges through the two diagonals, with corner and edge comparisons as in the middle-wire proof, differ by winding number one.

Thus $W(M)\to F(M)$ has $L_4$ and fails $L_5$. For the positive statement, strict expressions through degree 3 lift by ordinary generation with boundary corrections through degree 2, and in degree 4 all strict labels are identities, covered by degree-3 comparison. The failure in degree 5 is over an identity. Translating twice gives

| comparison | lifts through | fails in |
|---|---:|---:|
| $W(M)\to F(M)$ and the $(f,g)$-hom comparison | 4 | 5 |
| $W(C)\to H$ and the $(x,z)$-hom comparison | 5 | 6 |
| $\eta_\Gamma$ | 6 | 7 |

Each increase by one is the passage from a hom to its ambient category. The object map at each passage is bijective and all other hom maps lift in every degree. The rank-7 failure must be over an identity since the largest nonidentity global dimension is 5. This proves the stated least degrees for this context. In particular $\eta_\Gamma\notin W_O$. This is also a counterexample to the suggested ordinary linearization theorem, already in (4), where $\partial A=a_1-a_0$ and $\partial B=b_1-b_0$. The middle edge is idle. The linearization is unital with strong order $d<p_0<a_0<A<a_1<p_1<S_0<J<S_1<r_0<b_0<B<b_1<r_1<e$.

## 6. Cylinders and the quantifier in Q2

Let $X$ be a fresh sink. In a relative cocone cylinder every new positive-dimensional declaration ends at $X$, including each parameter copy of a leg. No old endpoint pair acquires a new raw term. Indeed the zero-labels in each head follow a nondecreasing path, so a subterm touching $X$ forces the final endpoint to be $X$. Induct on the raw expression, including the point terms. The word description gives exactly the same restriction strictly. In particular the entire comparison at $(x,z)$ is unchanged, for **every** choice of actual admissible cylinder boundaries. The same argument at a fresh source works for cones.

It is important that the offending base admits actual L-cylinders. The [construction below](#7-realizing-the-cylinders) gives them for every $n$, including $n=0$. Thus even the family with just this base violates both conclusions of Q3 for every $n$. For the cone family one may take the global odd dual base. The odd dual acts by reversing the order of the factors and taking the even dual on homs, preserving total tensor atoms and both L side conditions, as checked in [the odd-dual argument, parts A–C](../../unified-engine.md). For this base the dual strict order is obtained by taking
\[
 z<f<e<r_0<b_1<B<b_0<r_1<\xi<v<\beta<v'<y
 <u<\alpha<u'<\zeta<p_0<a_1<A<a_0<p_1<d<g<x
\]
where the 3- and 5-faces reverse and the paths in the 2-faces run in reverse order. Its atom tables are the dual tables. Dualization transfers the failure with the order of a parallel pair interchanged when necessary.

Consequently the coverage and soundness requirements of Q2 contradict each other. This settles the requested covering hypothesis by impossibility. The alternative of deciding membership alone, with no coverage requirement, is a different question. No undecidability conclusion for that restricted decision problem follows from this example.

## 7. Realizing the cylinders

Here is a construction to rule out a vacuous counterexample to the cylinder statements. It uses FULL only over pasting-base cylinders and their indicated disk prefixes. In particular it does not use FULL over $\Gamma$. Write $D=(\lambda D^n)^\circ$ with the total dual in hom dimensions, and $l$ for a basis element of $D$.

### Disk templates

Use the canonical hom models of [R1, Part III §§1–5](../answered/gray-catt-relative-coherence-steiner-2026-12-14.md#part-iii-canonical-cocone-and-cylinder-homs). For a single interval $\Sigma T$ (writing $T$ for the complex of the desuspended arity), the hom from the left vertex to $X$ is modeled on $C(T)\otimes D$. The complex $C(T)$ consists of $T$, a point $q$ and $q_t$ of degree $|t|+1$ for each basis element $t$ of $T$. Write $\epsilon$ for augmentation extended by zero. Then
\[
 \partial q_t=q_{\partial t}+(-1)^{|t|}t-\epsilon(t)q,
\]
with the unaugmented differential on $t$. The copy of $T$ means composition with the leg at the right vertex. The formula is natural for positive augmentation-preserving chain maps, with $q_{(-)}$ extended linearly.

Fix the leg disk at each vertex. For a base variable $v$ of global dimension $m>0$, the type of its cocone declaration at $l$ is to be obtained from the universal $m$-disk. In that disk the desired generator is $q_t\otimes l$ for $t$ the top of $T=\lambda D^{m-1}$. Its global dimension is $m+1+|l|$. For a vertex it is the leg cell of global dimension $1+|l|$.

Choose the types on disks face compatibly, inducting first on $m$, then on the parameter dimension. For the current top pair use just the parameter face globe generated by $l$. All proper base and parameter faces already have types, agreeing on intersections because the same lower disk choices are used. In the disk cylinder prior to the top pair, the canonical hom bases are based subcomplexes of the full ones. The only missing word is the top pair itself, since its endpoints are the first vertex and the sink. Its two faces are in the prefix. The prefix therefore has FULL by item 8, using the atomicity of the earlier choices. Lift the two faces with a common literal boundary by lifting their common lower poles in increasing dimension. Use the resulting pair as the type. At $n=0$ one may use the usual binary staircase disk types, in particular $q_f:q_x\to f q_y$ and $q_\alpha:q_u *_1(\alpha\triangleright q_y)\to q_{u'}$.

This gives the pasting-base cylinders used below by gluing along the vertices and the disk faces. Each generator in a pasting context has a variable globe of faces, so the types are literal instances of the disk types. The hom model is the R1 one by its free presentation. For two consecutive factors $T,U$ the first-to-apex hom has complex
\[
 H\otimes D,\qquad H=C(T)\amalg_T(T\otimes C(U)),
\]
glued at the second leg. In particular these generic cylinders have FULL. These constructions only need one- and two-factor arities.

### Decorating the heads used in §1

To substitute a composite $w$ for the top of a disk, we need terms for its cocone data as well. Over its generic pasting arity there is a strict Gray map out of the disk cylinder. For a positive-dimensional $w$ the disk map on the crossing hom classifies $\llbracket w\rrbracket$. On one interval extend its chain map by $C(-)$ and tensor with $D$. On two intervals the crossing target complex is $T\otimes U$. Follow the same extension by $\Phi\otimes 1_D$, where
\[
\begin{aligned}
 \Phi:C(T\otimes U)&\longrightarrow H,\\
 q&\longmapsto q_{\rm first},\\
 t\otimes u&\longmapsto t\otimes u,\\
 q_{t\otimes u}&\longmapsto t\otimes q_u+\epsilon(u)q_t .
\end{aligned}                                                     \tag{5}
\]
Here $q_u$ belongs to $C(U)$ and $q_t$ to $C(T)$. The map is positive. In its differential the two terms in $(-1)^{|t|}\epsilon(u)t\otimes q_{\rm second}$ cancel by the gluing. The remaining terms are
\[
 \partial t\otimes q_u+(-1)^{|t|}t\otimes q_{\partial u}
 +\epsilon(u)q_{\partial t}
 +(-1)^{|t|+|u|}t\otimes u-\epsilon(t)\epsilon(u)q_{\rm first},
\]
as required since $\epsilon\partial=0$. It preserves the legs and restricts on the crossing copy to composition with the last leg. Thus these maps do define enriched disk-cylinder maps, including the mixed cells at positive parameter dimension. For a generator in just one of the two factors use the corresponding interval inclusion.

Here are the compatibility and typing details for lifting these maps.

1. The one-interval operations act on the cone entries by linear extension on the crossing chains. For any fixed interval of the target arity, including the whole two-factor interval, this commutes with taking another one-interval composite there. Algebraically one precomposes $C(h)$ or $\Phi C(h)$ by $C(k)$ and gets $C(hk)$ or $\Phi C(hk)$. On a split into two factors, (5) is natural separately in the two chain maps because they preserve augmentation. All equations remain true after tensoring by $D$.
2. The only heads needed on two intervals are path composition, the two whiskerings and $I$. The faces of a whiskering are paths. The faces of $I$ are one-hom composites of whiskerings. Thus the preceding identities show that the strict disk map for each head restricts on its faces to the prescribed maps for the actual face expressions. In particular the two path orders in the boundary of $I$ are kept separate. The same check for each one-hom binary head uses just functoriality of $C$. In making this check, a strict map between the Steiner crossing homs is determined by its chain map, so equality gives every row of each face.
3. For each such head $w$ over its generic arity, construct the images of the disk entries successively. The input variables have their generic cylinder entries. Proper faces of $w$ use the constructions for their expressions, and lower parameter faces use earlier choices. Induct on the head dimension for the generic faces, then on $|l|$ for the new entries. Substitute all those terms into the chosen disk type. Its two sides are literally parallel by substitution. By steps 1–2 their Gray images are the faces of the cell specified by the disk map at $q_{\rm top}\otimes l$. FULL on this generic pasting-base cylinder supplies a term of exactly that type over that cell. Work in the parameter face globe of $l$ so the choices restrict on shared faces.
4. Fix each generic choice once. For a head application use the chosen terms with the input data substituted. A variable uses its own entries. This recursion on expressions commutes with substitution of decorated inputs by associativity of raw substitution. In particular a face used in two places receives literally the same expression. This gives all the data for the boundary of a new variable before any of its own cocone entries are required. Adjoin those entries using the disk types, in increasing parameter dimension. The dependence on the base is triangular because each variable's attaching terms use only earlier variables.

For clarity, in the strict quotient the entries just constructed really have the relative join convention of item 9. For a base term $w$ the top chain of its decorated entry at $l$ is obtained by applying $v\mapsto q_v\otimes l$ linearly to its strict top chain. This holds on variables. In one interval it follows from $C(h)$, and in (5) the first summand survives in top degree exactly for $|t|=0$, the second for $|u|=0$. These are precisely the two augmentations giving the cartesian projection on the crossing tensor. In particular the mixed top of $I$ gives zero. Tensoring with $l$ leaves this test unchanged. Under substitution, strict top counts compose linearly, which proves the formula for the expressions in §1. The same calculation on all faces gives the full tables: the disk map into the strict base extends by the join with $X$ and the relative tensor with the parameter, and agrees on these chains and on the fixed base and apex. Equivalently, induct over the declarations in the strong quotient of item 9, where those rows specify the cells uniquely. The use of (5) **before** projection supplies the directed mixed corrections. Hence these are actual relative cocone cylinders of the required kind.

## 8. Reproduction and scope

Run from the repository root

~~~sh
python3 -B notes/conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22-check.py
~~~

The [check](gray-catt-relative-coherence-steiner-r3-2026-12-22-check.py) builds (4), the ordinary word presentation and the L example by the two suspended substitutions. It checks the types, enumerates the two sets of outer paths, computes signed differentials, tests unitality and strong incidence, and compares every actual face row with the atom rows. It also transports the [middle-wire checker's](../../../tools/relative_coherence/relative_coherence_middle_wire.py) two tiles and four corner comparisons through both substitutions and checks the connected necklace graph has first Betti number one. The expected discrepant rows are 0 and 1 on $A,B$ in (4), 1 and 2 in $H$, and none in the strict quotient or its odd dual.

The Python type check uses the common CaTT syntax. The L direction of the single mixed head is specified in §1. The weak-equivalence argument, the obstruction to *all* fillers and the uniform cylinder construction are mathematical proofs.

## Independent check of the round-3 counterexample (2026-12-22)

**Verdict: pass with amendments.** The counterexample is correct at argument level. Γ is a 25-variable L-context. F(Γ) is strong Steiner with the variables as basis, and η_Γ ∉ W_O. The first failures are ELid₆ and FULL₇. Q1 fails, the covering hypothesis asked for in Q2 cannot exist, and both universal statements in Q3 fail. The proof relies on the same in-house inputs as the positive homwise result. Those are listed under "Dependencies" below, and the counterexample stands or falls with them. None of the amendments changes a conclusion. This reviewer did not write the answer.

**What was re-run.** `python3 -B notes/conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22-check.py` exits 0 and prints exactly what §8 says:
- middle wire: 15 generators, rows {13: [0, 1], 14: [0, 1]};
- word hom C: 25 generators, rows {23: [1, 2], 24: [1, 2]};
- strict quotient and its odd dual: 25 generators, no differing rows;
- 2 tiles and 4 corner comparisons typed through both substitutions;
- necklace graph with 4 vertices, 4 edges and first Betti number 1.

What the script does **not** check:
- *The L side conditions.* The script type-checks in common CaTT syntax. I checked the L conditions by hand, below.
- *The Gray hom H.* The script checks the ordinary presentation C, not H itself. This is legitimate, because F(C) = H by the word basis (R2 Part I), but it is a step in the argument, not something the script computes.
- *The cone side.* Only the strict quotient of the odd dual is checked.
- *§7.* Nothing in it is computed.
- *The necklace computation.* It is the r6 computation for M and does not depend on Γ.

**(1) §§1–2: pass.**
- *L-typing.* Every head used is one of the following:
  - a binary composite at a positive global cut, which is a single-hom pasting context ΣΘ, where L is CaTT;
  - a cut-0 path composite or whiskering on ΣD⁰ ∨ ΣD⁰ or ΣD⁰ ∨ ΣD¹, which is the operation case;
  - the interchanger on ΣD¹ ∨ ΣD¹.

  In the script, `interchanger` has source (u ◁ β) ∗₁ (α ▷ v′) and target (α ▷ v) ∗₁ (u′ ◁ β). That is the question's allowed direction. The literal matching of all 25 declared types, including A : a₀ ∗₂ J → a₁ ∗₂ J, is checked by `extend`.
- *Strict quotient.* `top_chain` sends the interchanger, a coherence over a 2-dimensional arity with a 3-dimensional type, to an empty top chain. So J ↦ 1_S, and A, B get the literal faces a_i, b_i. The script finds a strong Steiner linearization with every table atomic. I also checked by hand that the displayed incidence order respects ∂⁻x < x < ∂⁺x for every generator.
- *H.* The word list is right. Its objects are f, g and the four paths. Its 1-generators are ξ, ζ, d, e and the four whiskers. I = (α, β) is the only mixed word of degree ≥ 2. The actual rows of A are (d, s₁) and (p₀+I, p₁+I), against the atom rows (d, s₀) and (p₀, p₁). B is the mirror case. The script reproduces these as rows 1–2 of generators 23 and 24 in C, and as rows 0–1 in M.
- *Not homwise strong Steiner.* This follows from the Part V test. It also follows without that test: by item 8, homwise strong Steiner would give η_Γ ∈ W_O.

**(2) §3: pass, with two amendments.**
- *FHM, checked against arXiv 2406.13240.*
  - Essential n-surjectivity is **Def. 3.1.1**. It is defined recursively: essential 0-surjectivity, and essential (n−1)-surjectivity on every hom. Def. 3.1.2 defines ω-weak equivalence as essential ω-surjectivity.
  - Lemma 3.1.5 says: if f and g are essentially n-surjective and g preserves invertible cells, then gf is essentially n-surjective.
  - Lemma 3.3.2 says: if f and gf are essentially n-surjective and g is a strict ω-functor, then g is essentially n-surjective.
  - Both hold at a **fixed finite rank** n. So (2) holds in both directions: ⇒ by 3.3.2, with f = w, and ⇐ by 3.1.5, since a strict h preserves invertible cells.
  - For L_k to equal essential k-surjectivity, every *iterated hom* of the target must be equivalence-rigid, not only the target itself. That holds for all targets used here, by R2 Part I §7 and Part III Thm 4.3.
  - *Amendment 1:* cite Def. 3.1.1 as well as 3.1.2, and state which lemma gives which direction.
- *The pushout (3).* Each new declaration p_i, r_i, a_i, b_i, A, B has 0-source x and 0-target z. Nothing enters x and nothing leaves z. So Lemma SS 1 (R2 Part XIII monotonicity) applies, one declaration at a time, in dependency order.
  - ι_! commutes with free functors on globular sets. So ι_!W(C₀) → ι_!W(C) attaches exactly the suspended cells, and U⁺ is that pushout.
  - The map from ι_!W(C₀) to U is weak by Q-SSC, by 2-out-of-3 over T₀, and by item 8 for Γ_{≤2}. Gluing along a cofibration between cofibrant objects keeps it weak, since a left semimodel category is left proper on cofibrant objects.
  - W(C) → ι*ι_!W(C) is the derived unit of the Quillen equivalence (R2 Part X Thm and §6; all objects fibrant). ι* preserves weak equivalences.
  - The composite lies over T, because both strict maps W(C) → T agree on generators.
  - No atomicity of the new cells is used, which is what makes the transfer possible.
- *The second passage.* It uses Proposition X_C (α_C : W → Q_C), which has been checked. *Amendment 2:* §4 says "Now C₀ is itself the old ambient context", but (3) uses C₀ for the presentation of the old strict hom. In this passage that presentation is M₀, and the old ambient context is C minus {p, r, a, b, A, B}, which is SSC. Rename one of the two.
- *Rank shift.* The shift is exactly one per passage, by FHM's recursion together with R2 Part III Thm 3.1 ("dimension decreased by one").
  - At each passage the object map is bijective.
  - Every hom other than the one carrying the new cells is unchanged from a context whose unit is weak: Γ_{≤2} by item 8, and C minus the new cells by SSC.
  - *Amendment 3:* η_Γ is not itself an FHM functor. Read the last row of the table homwise: the (x, z)-hom map has L₅ and not L₆. That is exactly FULL₁…FULL₆ and ELid₁…ELid₅, with FULL₇ and ELid₆ failing.

**(3) §§4–5: pass.**
- *M is the middle wire.* `ordinary(m)` builds C as the suspended extension of the r6 context under the renaming f_i ↦ p_i, g ↦ J, h_i ↦ r_i, α_i ↦ a_i, β_i ↦ b_i. The 1-paths f → g are exactly d, e, S₀, S₁ (asserted in the script). The only placement of I is between ξ and ζ.
- *What r6 proved.* r6 Response 3 is **verified** in this repository (r6 Verification 2026-11-20, "Response 3 … correct"; also r9 item 28). It proves:
  - RC through degree 3, with identity images, since there are no endo-cells. Its inputs are r6 items 1 and 4 and the homotopical 2-skeleton.
  - Two parallel 4-terms with the **same identity image 1_c** and **no 5-term at all** (RC(4) fails, not only RC_id(4)).
  - In L_k terms: W(M) → F(M) has L₄, since F(M) has no nonidentity 4-cells, and fails L₅ over an identity.
  - The r9 Response 1 formula, which is also verified, independently gives first failure r + a(E) = 3 + 1 = 4. All other fibres are contractible: A-only and B-only cells are coherent by the r9 attachment discussion.
- *Explicit pair.* A weak equivalence reflects the existence of connecting cells, by essential surjectivity on the hom between the two cells. So the images of the r6 pair in Γ are two 6-terms with no 7-term between them. Every 7-cell of 𝔉(Γ) is an identity. The answer's "no connecting 7-term at all" therefore holds. The pair is explicit only up to the non-constructive RC(3) comparisons k_p of r6.

**(4) §§6–7: pass, with §7 at argument level.**
- *Unchanged hom.* In a relative cocone cylinder the base Γ is a literal subcontext and every new declaration ends at the sink X. The endpoint graph stays acyclic, and X lies outside [x, z]. By Part XIII monotonicity, no subterm of an (x, z)-term touches X. The raw generators of A(x, z) are therefore unchanged: the declared x → z variables and the crossing roots through y. The strict word basis is unchanged too.
  - This holds for **every** choice of cylinder boundary terms.
  - So every such cylinder fails ELid₆/FULL₇ or earlier. Its own first failure may come earlier because of the X-homs. The answer does not claim otherwise.
  - Hence no cylinder on this Γ is homwise strong Steiner, by item 8.
- *Existence (§7).* This is necessary: without it the Q2 coverage requirement would be vacuous at Γ. The strategy is sound:
  - generic disk templates on pasting-base cylinders, which have FULL by item 8 or R1;
  - decorated heads;
  - substitution.

  The substitution step avoids FULL over Γ. Using FULL over Γ would be circular, because the X-homs contain E′ of the bad hom. I recomputed the differential of Φ in (5) by hand. It is a positive, augmentation-preserving chain map. The (−1)^{|t|} ε(u) t ⊗ q_second terms cancel through the gluing, and Φ commutes with q_{∂(t⊗u)}, using ε∂ = 0. The compatibility steps 1–4 use only functoriality of C(−) and the fact that ν is faithful on strong Steiner complexes. The construction is not machine-checked.
- *Cones.* The transfer is the odd dual O with the even dual on homs. This matches the amended odd-dual check in `unified-engine.md` (H^co, not H^O). L is invariant under O by that check's part (B), and 𝔉(Δ^O) ≅ 𝔉(Δ)^O. The script confirms that F(Γ^O) is strong Steiner with atomic tables. So the cone cylinders on Γ^O, the odd duals of the cocone cylinders on Γ, fail in the same degrees.
- *Q2.* It is impossible as asked: soundness and coverage contradict each other at Γ. The answer is right that this says nothing about a decision procedure for η ∈ W_O without the coverage requirement.

**Dependencies.** The negative conclusion uses positive theorems to make its comparisons weak, so it inherits their status:
- item 8, the homwise result, applied to Γ_{≤2}. Its replaced point 2 is argument level and "should be written out once in house";
- R2 Part X and Q-SSC;
- Proposition X_C;
- Lemma SS;
- r6 Response 3.

*Optional strengthening.* Γ_{≤2} is the pasting arity ΣD¹ ∨ ΣD¹ followed by the source–sink attachments f, g, ξ, ζ, d, e at (x, z), each with an atomic strong Steiner result. So its unit is weak by the pasting theorem (r9, directed arities) and Lemma SS alone. With that, the counterexample no longer depends on item 8's E′ tensor comparison. Item 8 is still needed in §7, for the generic cylinders.

**(5) Scope: what remains open about a direct equivalence fixing the base.** The counterexample does not decide this.
- *Both contexts fail on Γ.* coTr_n(Γ; c)[γ] and the transposed cocone context are both sink extensions of this Γ at the apex. By (4), both contain the (x, z)-hom unchanged, so both fail ELid₆ and FULL₇. Conjecture U4.6-L, as formulated in `unified-engine.md` §5.3, needs FULL and EL in each whole context Δ. That route is therefore refuted for this Γ, and so is any route through Q2 or Q3.
- *What an equivalence relative to Γ actually needs.* It needs substitutions σ and τ between the two contexts that are literally the identity on Γ and on the apex, and invertible comparisons κ that are identities there (Fix 2 of the U4.6 check). Then Lemma U4.3 applies. Only the new variables need lifts and comparisons, and all their types live in the homs (v, X).
- *Why the counterexample does not reach those homs.* The failure sits entirely in the shared (x, z)-hom, which σ, τ and κ never have to touch. The homs (v, X) contain E′-crossing parts built on the bad hom. Whether lifting fails there at the ranks the cylinder data need is not determined by anything above.
- *What is still undecided.* For strong Steiner Γ that are not homwise strong Steiner, this Γ included, and for n ≥ 0:
  - whether there are base- and apex-fixing σ, τ and κ between coTr_n(Γ; c)[γ] and the transposed cocone context. This is S37(e′) beyond the pasting and single-suspension bases;
  - equivalently, whether the two relative extensions A_Γ → A_Δ are weakly equivalent under A_Γ. That is a question about the relative X-homs, not about η.
- *A possible route.* §7's method is generic templates over pasting-base cylinders followed by substitution. It might also build σ, τ and κ head by head. Nothing in this example obstructs that route, but it has not been carried out.

**Amendments to make.**
1. Cite FHM Def. 3.1.1, and state which lemma gives which direction of (2).
2. Resolve the C₀/M₀ notation clash in §4.
3. Read the η_Γ row of the table homwise.
4. State the dependency list above, and optionally reduce the Γ_{≤2} step to the pasting theorem plus Lemma SS.
5. Mark §7 as argument level and not computed.
6. In §2, add "F(C) = H by R2 Part I" where the script's C check stands in for H.
