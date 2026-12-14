# Relational parametricity over every finite diagram shape for a Gray-shaped type theory with limits, closed structure and initial models over bases

*A self-contained problem. §1 fixes the type theory and its intended model, §2 the notion of a diagram translation, §3 what is known (including corrections to an earlier formulation), §4 the questions.*

## 1. The theory 𝕋

**Base: the Gray variant L of CaTT.** Contexts, types (`⋆`, `u →_A v`) and terms (variables, `coh_{Δ,B}[σ]` with Δ a globular pasting context) are those of CaTT (Finster–Mimram, LICS 2017, arXiv 1706.02866), with one change: the side condition on `coh` is read in the free strict Gray-enriched category 𝔉(Δ) instead of the free strict ω-category. For Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, 𝔉(Δ) has homs ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ) (Steiner's λ, ν and tensor). `coh_{Δ, t → u}` is allowed if either ⟦t⟧ = ⟦u⟧ in 𝔉(Δ) and t, u use every variable of Δ (coherence case), or ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ for the total cell τ_Δ (operation case). Interchange is therefore a directed cell, and its reverse is not derivable. On a single hom this is CaTT's rule. There are no definitional equalities other than substitution; every equation is witnessed by a cell.

**Intended model.** 𝒦 = Cat_(∞,ω), viewed as an oriented category in the sense of Gepner–Heine (*Oriented category theory*, arXiv 2510.10504): objects, functors, lax transformations and their higher cells, composition through Campion's Gray tensor (arXiv 2311.00205). L is sound there: its operation case gives the lax interchanger in the Gray orientation. Some variables carry **marks** (e.g. `inv`), interpreted as invertibility of the cell.

**Extra formers.** Each is a head with an arity context; universal properties are stated by further heads producing cells (fillers) at every level.
1. **Partially lax limits and colimits** of finite diagrams (a finite context Γ with a set M of marked arrows; cone cells over marked arrows invertible, over unmarked arrows lax in a fixed orientation).
2. **Gray tensor and its two internal homs** `A ⊗ B`, `A \ B`, `B / A`, with evaluations and adjunction fillers.
3. **Inverses** of cells marked invertible, with their witnessing cells.
4. **Initial models (INIT), a binder, including sorts over bases.** A positive context Δ has distinguished object variables X₁, …, X_m, each optionally over a fixed base B_i (a structure map X_i → B_i). Targets of operation variables use X_i only under limit-preserving operations (X_i, the terminal object or B_i, hom objects at earlier points, cotensors and lax cotensors by objects not mentioning the X's, finite limits of these); sources use them under accessible covariant operations (finite limits and colimits, tensor or product with fixed objects, cotensors by fixed objects); cell variables are cells between composites of earlier operations; no contravariant occurrence. Formers: `μΔ`, the generic model, `rec_σ` into every model making a strong model morphism (invertible structure cells), and fillers connecting any two strong model morphisms out of the generic model, at every level. Sound because models form a presentable category, the forgetful functor is accessible and creates limits, and limit-preserving targets give left adjoints.

No universes, no type of objects, no interval type.

## 2. Diagram translations

Let K be a finite 1-category. Fun(K, 𝒦) denotes K-diagrams with **strong** transition maps (functors, with invertible cells for composition). A **K-model** of a context Γ is a model of Γ in Fun(K, 𝒦); syntactically it is an ordinary context Γ^K (copies of the variables at each object of K, transition components for each arrow, invertible cells for the strong structure). Call k **maximal** if no non-identity arrow leaves k; evaluation ev_k preserves pointwise structure and both internal homs.

A **K-translation** of `Γ ⊢ t : A` is a term `Γ^K ⊢ t^K` denoting t in Fun(K, 𝒦), with an invertible comparison at each maximal k between the k-component of t^K and t at the k-copy of Γ, and, when all of Γ's data are constant diagrams, an invertible comparison with the constant diagram on t. It is **admissible** if t^K is built by structural recursion on t, each former's translation being a 𝕋-term built from formers of 𝕋 (INIT over bases included), with no new rule.

The span shape Λ = (e⁻ ← r → e⁺) gives relational parametricity: at the apex the internal hom is Reynolds' arrow, the limit of [A_r, B_r] → [A_r, B⁻ × B⁺] ← [A⁻, B⁻] × [A⁺, B⁺]. For a strong model morphism h, the graph span (X ← X → X′, legs id and h) and the translation of a term `Γ, Δ ⊢ t : W → X` give h ∘ t ≃ t′, naturality along h.

## 3. What is known (proved)

- **Coherence terms.** In every finite strong-Steiner context, parallel L-terms with equal image in the free strict ω-category are connected by an L-term, in every dimension (relative coherence). Hence coherences translate along cylinders whose cells are invertible, which covers the strong transition maps of K-models.
- **The base must be L, not CaTT.** Plain CaTT is unsound in 𝒦 with lax 2-cells: the CaTT coherence (βg)·(pα) ⇒ (qα)·(βf) on D² ∨₀ D² denotes a reverse interchanger, which does not exist in the strict 2-category [1] ⊗ [1].
- **The two internal homs have opposite orientations:** for 1-cells f₀ ⇒ f₁ : 1 → [1], the transformation [1] ⊗ f₀ ⇒ [1] ⊗ f₁ exists only oplax and f₀ ⊗ [1] ⇒ f₁ ⊗ [1] only lax.
- **Parameter variance.** μΔ is not covariant in parameters that occur as cotensor exponents in sources: μ(X, [A, X] → X) is 1 for A = 0 and ∅ for A = 1 (in sets). In a cartesian closed (∞,1)-category with initial object 0, μ(X, X^A → X) ≃ 0^A.
- **Spans.** For a parameter span P with end initial models μ± (evaluation at the ends preserves initial models, via right Kan extension), the initial span-model has apex the initial model, **over the base μ⁻ × μ⁺**, of the signature whose targets are the apex components of Δ's targets (Reynolds' arrow for cotensors by parameters). Proof: pull a span-model's apex back along the end recursors; positive targets preserve pullbacks. So the span translation of μΔ is an instance of INIT over a base.
- **Coherent naturality from initiality.** If W depends only on the parameter context Γ (not on any variable of Δ), and the recursors have graph comparisons α_A : r_A ∘ t[μΔ] ≃ t_A, then (A, σ) ↦ t_A extends to a coherent cone from the constant functor at W to the forgetful functor on strong models, equivalently Map(W, Uμ) ≃ Nat(cW, U). Introduction and factorization alone do not give initiality (a two-element pointed set).
- **A changed theory where the all-K statement holds.** If the outer semantics is the underlying (∞,1)-category, limits are ordinary conical limits, the diagram homs are given by the end H_k = lim_{Tw(k/K)} [A_i, B_j], and an indexed INIT binder for Fun(K, 𝒦) is added, every term has a structural K-translation for every finite K, with endpoint and constant comparisons (target Beck–Chevalley conditions checked for a stated grammar). This adds a rule, so it does not answer the question below.
- **Lax cylinders are not uniform.** Along a lax (non-invertible) model morphism, neither orientation of a recursor comparison exists in general when a source contains a tensor with a fixed object (a six-vertex counterexample); the tensor of two non-invertible comparisons is not lax in a fixed orientation.

## 4. Questions

**Q1 (main).** For **every** finite category K, does every term of 𝕋 have an admissible K-translation (strong transitions), with invertible comparisons at maximal objects and with constant diagrams? The crux is μΔ: show that the initial model of a positive signature in Fun(K, 𝒦), over any parameter K-diagram, is obtained from 𝕋's own INIT over bases, for example by induction from maximal objects, the component at k being an initial model over the base formed from the components already built along arrows leaving k, with targets read through the diagram-hom end formula. If K has non-identity endomorphisms, say what replaces the induction, or show that a new rule is necessary there (a finite K and positive Δ whose diagram initial model is not definable from INIT over bases).

**Q2 (spans and spines, the case the graph lemma needs).** For K = Λ and for K a finite spine of spans (zig-zags e₀ ← r₁ → e₁ ← r₂ → … → e_n), give the admissible translation of every former of 𝕋, including both internal homs (with their opposite orientations), partially lax limits with marked arrows, inverses and INIT over bases, and the comparison between the graph of a composite morphism and the composite of graphs. Conclude that the limit form of INIT (introduction `Γ, Δ ⊢ t : W → X`, W over Γ only, giving `Λ_Δ t : W → μΔ` with witnessing cells) is sound and interderivable with INIT in 𝕋.

**Q3 (lax refinement).** For lax cylinders (K the walking arrow with non-invertible squares), give the most general decidable variance discipline under which every term passing it has a lax naturality cell built admissibly, with countermodels for the excluded cases. In particular state the exact lifting hypothesis under which rec along a lax model morphism has a comparison via a comma model, in which orientation.

Fallback, only if Q1 is out of reach: Q2 alone.

## 5. What counts as a solution

Proofs (or counterexamples with the most general corrected statement) for Q1; otherwise Q2, which by itself settles the limit form of INIT.


# Researcher Response 1

## Diagram parametricity, revision 2: counterexamples and the span INIT compiler

**Source:** `diagram-parametricity-r2.md`.  
**Date:** 14 December 2026.

## Results and their scope

The universal claim in Q1 is false for the finite input context specified in §2 of the source. The fixed counterexample shape is the one-vertex category `BC₂`; the fixed positive signature is

\[
\Delta_A=(X,\ c:A\to X).
\]

Its initial diagram model is `(A,id)`. Two coherent parameter diagrams can give exactly the same assignments to every variable in any proposed finite copy/transition/comparison context, while their required initial diagrams are inequivalent. No term using only that context can compute both. This obstruction is independent of the strength of INIT and remains after correcting the source's coherence assertion.

There is also a separate contradiction in the source: the revised Gray formation rule and the claimed relative-coherence theorem use different equality tests. The latter still uses equality in a free strict ω-category and therefore supplies the reverse interchanger that the former deliberately excludes.

For Q2, the difficult **INIT head** has a finite construction from the revised multisorted INIT over bases. This report gives the bases, the relative positive signatures, the recursors, uniqueness, endpoint and constant comparisons, graph composition, and the full limit-form argument. It also gives the translations of the other extra heads. The resulting **every-term** theorem is conditional on a precise strong-cylinder theorem for the revised base `L`. The false relative-coherence assertion does not prove that theorem. This report does not label that remaining syntactic implication as established.

For Q3, a decidable criterion accepting exactly all valid individual lax comparisons is impossible. The reduction already uses an ordinary marked pullback, and requires compatibility with its cone. An unrestricted greatest decidable sound criterion is therefore also impossible. The report states a sound certificate-based replacement and proves the exact comma-lifting theorem, including the direction of the resulting recursor comparison.

| Question | Established result | Exact limitation |
|---|---|---|
| Q1 with the specified finite diagram context | Negative; `K=BC₂`, `Δ_A=(X,A→X)` | This is not a separation theorem against every different finite encoding of coherent diagrams. |
| INIT for spans and finite spines | A finite relative-INIT construction, including recursors and uniqueness | Based operations must really be typed in slices. |
| Q2 for every term of the revised `L` | The extra-head compiler reduces it to the head-local strong-cylinder lemma stated below | That lemma is not established by the source's inconsistent strict-ω premise. |
| Limit form of INIT | Equivalent to INIT under the graph theorem and the **full** limit universal property | Introduction and factorization alone are insufficient. |
| Q3, complete decidable casewise variance | Impossible, by an explicit halting reduction | A sufficient decidable certificate check is possible. |
| Q3, comma comparison | Lift `(id_B↓h)` with strong projections to obtain `r_B⇒h r_A`; the opposite comma reverses this | Accessibility alone does not lift the comma. |

The negative Q1 theorem addresses the literal finite interface. The unresolved question about a substantially different interface is stated separately; no conclusion about it is inferred from the counterexample.

# Part I. The revised coherence premise is inconsistent

## I.1 The finite witness

Use the globular pasting context

\[
\Delta=(A,B,f:A\to B,g:A\to B,\alpha:f\Rightarrow g,
C,p:B\to C,q:B\to C,\beta:p\Rightarrow q).
\]

It is `D²∨₀D²`. Its directed chain complex has bases

\[
C_0=\mathbb Z\{A,B,C\},\quad
C_1=\mathbb Z\{f,g,p,q\},\quad
C_2=\mathbb Z\{\alpha,\beta\},
\]

with

\[
\begin{aligned}
\partial f=\partial g&=B-A,&
\partial p=\partial q&=C-B,\\
\partial\alpha&=g-f,&
\partial\beta&=q-p.
\end{aligned}
\]

The augmentation of every zero-dimensional generator is 1. Iterating either boundary of a generator reaches one zero-dimensional generator, so the basis is unital. The order

\[
A<f<\alpha<g<B<p<\beta<q<C
\]

places each negative boundary before its generator and each positive boundary after it, so the basis is strongly loop-free. This is an explicit instance of Steiner's definitions [R1]. The supplied verifier checks these finite conditions and `∂²=0`.

The two terms

\[
u=(\beta g)\cdot(p\alpha),\qquad
v=(q\alpha)\cdot(\beta f)
\]

have type `pf⇒qg` and use every variable of the context. Ordinary strict interchange identifies their images in the free strict ω-category. Hence the first purported theorem of source §3 supplies a term `u⇒v`; reversing the ordered pair also supplies `v⇒u`.

In the free Gray-enriched category prescribed by source §1, the corresponding hom is the directed Gray square

\[
\nu(\lambda D^1\otimes\lambda D^1).
\]

It has distinct paths

\[
P=b_1a_0,
\qquad Q=a_1b_0,
\]

and one directed interchange cell, which we write `χ:P⇒Q`. There is no cell `Q⇒P`. Changing the tensor convention exchanges these two directions; it never supplies both.

For an explicit interpretation in the intended setting, let `A=1`, `B=I`, and let `C` be this square. Let `f,g` select the two vertices of `I`, let `α` be its arrow, let `p,q:I→C` be the vertical embeddings, and let `β:p⇒q` have horizontal components and square `χ`. With the convention

\[
G(a)\eta_x\Rightarrow\eta_yF(a)
\]

for a lax transformation, `u` denotes `Q` and `v` denotes `P`. The asserted `u⇒v` requires the missing reverse cell. Campion's Gray tensor agrees with the strict Gray cubes, so this strict finite calculation is a valid test of the intended semantics [R2].

Thus three assertions cannot hold together:

1. The new formation rule uses equality in the free Gray-enriched category.
2. Every pair with equal free-strict-ω images has the stated relative coherence.
3. The interpretation is sound in the directed Gray model.

This is a defect in the revised note, not a reuse of its already acknowledged objection to plain CaTT.

## I.2 What the correction does and does not prove

Replacing the strict-ω equality test in that purported theorem by an orientation-sensitive Gray test removes this particular contradiction. It does not automatically prove a relative-coherence theorem on arbitrary strong-Steiner contexts. The formation rule still admits `coh` only with a globular pasting context as arity.

The precise base result needed for the span compiler is smaller than the false theorem:

> **Strong-cylinder lemma (required).** For every admitted head `coh_{Δ,B}` with globular pasting context `Δ`, the marked strong cylinder on `Δ` admits a finite `L` term comparing the two recursively whiskered endpoint instances of that head, together with an inverse and higher inverse witnesses. The construction must commute with substitution and have the corresponding higher boundary compatibility. Links between zero-dimensional variables are arbitrary 1-cells; the tracks witnessing preservation of positive-dimensional generators are marked invertible.

This lemma must treat both the total-cell case and the equality-in-Gray case of the rule. A semantic cell in a free Gray cylinder is not yet a syntactic derivation: one must give an admitted globular arity and substitution, or a finite composition of such instances. Allowing a cylinder or an arbitrary Gray computad as a new primitive `coh` arity would change the calculus.

Interchangers involving an invertible track can be reversed using its inverse and the composition coherences. That fact addresses the orientation of an already constructed pasting. It does not by itself supply the missing finite `L` derivation of every required pasting.

## I.3 The two closed structures must retain their two enrichments

Let `[A,B]_r` be right adjoint to `(-)⊗A`, and `[A,B]_ℓ` right adjoint to `A⊗(-)`. The two underlying mapping-space adjunctions are available, but their higher adjunctions use different oriented homs [R2, R3]:

\[
\mathcal H_r(X\otimes A,B)
\simeq\mathcal H_r(X,[A,B]_r),
\]

\[
\mathcal H_\ell(A\otimes X,B)
\simeq\mathcal H_\ell(X,[A,B]_\ell).
\]

They cannot both be read as adjunctions on the same outer-lax cell type. In the square above, the vertical embeddings `p,q:I→C` admit a lax transformation `β:p⇒q` with square `P⇒Q`, and admit no oplax transformation in that direction. A uniform outer-lax currying operation into the hom whose arrows are oplax would turn `β` into that absent oplax transformation.

The source explicitly acknowledges opposite orientations. The positive constructions below respect that acknowledgment and use the matching adjunction each time. No contradiction is asserted merely from having both underlying internal homs.

# Part II. Q1: a fixed finite shape defeats the stipulated interface

## II.1. The finite copy-and-transition recipe does not classify coherent cyclic diagrams

This issue remains even after the preceding inconsistency is repaired.

For \(K=BC_2\), a coherent K-diagram with value equivalent to X is a coherent C2-action. Such actions are classified by maps

\[
BC_2\longrightarrow B\operatorname{Aut}(X).
\]

Here Aut means the space of **unpointed** self-equivalences. This classification is simply the identification of the connected component of X in the core of the category of spaces with BAut(X): a functor from a groupoid sends every arrow to an equivalence. If a specified identification of the vertex value with X is required, use based classifying maps. The examples below are based and remain inequivalent even when that identification is forgotten.

Take \(X=K(\mathbb F_2,n)\), \(n\ge1\). The identity component of its self-map space has [R4]

\[
\pi_i\operatorname{Aut}(X)
=H^{n-i}(K(\mathbb F_2,n);\mathbb F_2),\qquad1\le i\le n.
\]

The groups in intermediate positive degrees vanish, \(H^0=\mathbb F_2\), and \(\operatorname{Aut}(\mathbb F_2)=1\). Use an abelian simplicial-group model of X. Translation gives a morphism of infinity-groups \(X\to\operatorname{Aut}(X)\), and evaluation at the zero point shows it induces the displayed equivalence on homotopy groups. Consequently it is an equivalence of infinity-groups, not merely an equivalence of their underlying spaces. Hence

\[
\operatorname{Aut}(X)\simeq K(\mathbb F_2,n),\qquad
B\operatorname{Aut}(X)\simeq K(\mathbb F_2,n+1).
\]

There are two homotopy classes of actions, since

\[
H^{n+1}(BC_2;\mathbb F_2)=\mathbb F_2.
\]

Their restrictions to every d-dimensional skeleton with \(d<n+1\) agree up to coherent equivalence. One can use the simplicial Eilenberg–MacLane model, whose simplices below degree n+1 are degenerate, to arrange identical low-dimensional data.

Here is an exact construction, including the dimension convention. Let d be a bound on the dimensions of the nerve simplices whose data are read by the finite explicit interface, and set \(m=d+2\), \(n=m-1\). This definition of d avoids any convention about shifting globular cell dimensions relative to simplicial mapping spaces. The normalized chain complex of \(N(BC_2)\) has one generator \(s_r=(g,\ldots,g)\) in every degree r, with

\[
\partial s_r=(1+(-1)^r)s_{r-1}.
\]

The two exterior faces give the displayed coefficient; every interior face is degenerate because \(g^2=1\). Hence every differential vanishes after applying \(\operatorname{Hom}(-,\mathbb F_2)\). Let

\[
\phi:N_*(N(BC_2);\mathbb Z)\longrightarrow\mathbb F_2[m]
\]

send \(s_m\) to 1 and all other degrees to 0. This is a chain map. It is not chain-homotopic to zero: the degree-m difference of two chain-homotopic maps would be a coboundary, but every such coboundary is zero.

Kerodon's explicit Eilenberg–MacLane construction [R5] gives corresponding simplicial maps

\[
f_0,f_1:N(BC_2)\longrightarrow K(\mathbb F_2,m),
\]

where \(K(\mathbb F_2,m)_q=\operatorname{Hom}_{\mathrm{Ch}}(N_*(\Delta^q;\mathbb Z),\mathbb F_2[m])\). This set has exactly one element for q<m. Thus f0 and f1 have **identical** restrictions through dimension m−1, not only equivalent restrictions. They are not homotopic: a simplicial homotopy would induce a chain homotopy of their adjoint chain maps. Composing both with the same based simplicial model equivalence

\[
K(\mathbb F_2,m)\longrightarrow B\operatorname{Aut}(X)
\]

preserves that exact restriction equality and distinguishes their homotopy classes. This proves the required pair of coherent actions with identical finite input data. The file `r2_c2_coherence_check.py` gives the finite normalized-bar calculation for any supplied d.

Any context made by the specified recipe—copies of X, transition components, and finitely many ordinary comparison cells—has a maximum listed dimension d. Taking n>d produces two inequivalent full diagrams whose supplied context data cannot distinguish them. Thus that particular finite context cannot classify all coherent BC2-diagrams.

If a former rather than a bare context variable is desired, use the positive signature

\[
\Delta_A=(X,\ c:A\to X).
\]

Its initial model is \((A,\mathrm{id}_A)\), including in the diagram category. Hence translating \(\mu\Delta_A\) must recover the entire coherent parameter diagram A. A term depending only on the finite copy-and-transition data cannot recover both inequivalent actions with the same such data. This refutes an admissible translation under the stipulated finite interface; it does not identify a failure of the relative INIT universal property.

The quantifiers are important: K=BC2 and the signature Δ_A are fixed. For each proposed finite uniform interface, its finite skeleton bound d determines the two counterexample parameter assignments above. There is no assertion here that one fixed closed parameter X defeats every conceivable encoding. Uniformity over all parameter diagrams is already part of Q1.

This is an obstruction to the **specified input interface**. It is not a proof that INIT, cotensors, or a finite fibration presentation could not provide a different indirect encoding of coherent diagrams. In particular, the absence of an explicit indexed mode is not itself an independence theorem.

### The exact finite-nerve shape bound

For a finite ordinary category K the following conditions are equivalent:

- N(K) has finitely many nondegenerate simplices.
- The directed graph of nonidentity arrows has no directed cycle.
- There is a function \(\deg:\operatorname{Ob}K\to\mathbb N\) strictly increasing along every nonidentity arrow.

If there is a cycle, repeating it gives nondegenerate simplices in arbitrarily high dimensions. Conversely, with no cycle a chain of nonidentity arrows visits distinct objects, so its length is at most \(|\operatorname{Ob}K|-1\). There are then only finitely many such chains. A topological ordering of the finite acyclic graph supplies the degree function.

This is the exact maximal class on which the procedure **list every nondegenerate nerve simplex** terminates. For these finite direct categories, each coslice k/K and its twisted-arrow category are also finite direct categories; a degree on the latter is obtained by subtracting the source degree from the target degree. Thus their coherent end shapes also have finite nerves.

This is not a characterization of every category admitting some finite indirect diagram presentation. For example, the walking-isomorphism groupoid has infinite nerve but is equivalent to the terminal category, so its functor category into any infinity-category is equivalent to that infinity-category itself. The BC2 example proves failure of the universal claim for the specified bounded explicit interface, without claiming that all cyclic categories fail.

## II.2. Simultaneous multisorted INIT handles cycles in the ordinary categorical case

Let C be an ordinary complete biclosed category, and consider the corresponding ordinary version of the allowed signature grammar, where model equations are actual equations and strong diagrams are ordinary functors. Assume the stipulated finite multisorted INIT rule is available. Let K be any finite category, including categories with nonidentity endomorphisms.

Construct a simultaneous signature as follows.

1. Introduce one sort X_k for every object k of K.
2. Introduce an operation \(x_a:X_k\to X_l\) for each arrow \(a:k\to l\), with the identity and composition equations.
3. Translate each operation of the original signature into one operation at each k. Pointwise constructors are translated pointwise. A fixed-domain closed hom is translated by the finite end

   \[
   H_k=\int_{i\in k/K}[A_i,X_i],
   \]

   computed as the equalizer of the usual finite products. Both closed homs have the corresponding formula, with their own tensor adjunctions.
4. Add the naturality equations for every translated operation and every arrow of K, together with the translated original equations.

This signature is finite. Its transition targets are projections X_l and preserve limits. The translated fixed-domain hom targets are finite limits of right adjoints, so preserve limits. Its source expressions remain accessible whenever the original source expressions have the stipulated accessibility. Thus the construction is an admitted finite multisorted INIT signature, with bases handled by the corresponding fixed base-change functors between slices.

Its models are exactly the models of the original signature in \(\operatorname{Fun}(K,C)\): the data and equations agree in both directions. The same correspondence identifies strong model morphisms. Consequently its initial model, supplied by one simultaneous INIT application, is the desired diagram initial model.

Cycles do not require a vertex ordering in this argument. They are solved simultaneously. This proof does not extend by replacing the finitely many equations with an unspecified finite list of higher cells: in an unbounded target, that replacement is precisely the coherence gap in Part II.1.

# Part III. Q2: the finite compiler using INIT over bases

## III.1. Exact hypotheses

Let `C` have the declared Gray tensor, both internal homs, finite marked limits and colimits, and the declared all-dimensional universal-property fillers. Let

\[
K=(e_0\leftarrow r_1\to e_1\leftarrow\cdots\leftarrow r_n\to e_n).
\]

The single-span case is `n=1`. Write `E={e_0,…,e_n}` for the maximal vertices and `j:E→K` for their inclusion. There are no composable pairs of nonidentity arrows in `K`.

Two requirements must be stated precisely.

**Strong coherence.** Base `L` terms have an admissible translation along a strong cylinder, compatible with substitution, identities, and higher cells. This is the head-local strong-cylinder assertion isolated in Part I and Appendix A. The proof below uses that assertion. It does not use the broader assertion that equality of images in a free strict ω-category suffices for an `L` coherence: that broader assertion is incompatible with the Gray restriction unless its domain is restricted appropriately. Deriving the scoped assertion from the new `L` syntax is a separate metatheorem, not something proved merely by the INIT construction below.

**Actual slice typing.** A based sort value `X_i→B_i` is a variable in `C/B_i`. Every operation has a prescribed map on bases. For example, an operation from `X_i→B_i` to `X_j→B_j` over `b:B_i→B_j` is a map `Σ_bX_i→X_j` in `C/B_j`. Here `Σ_b` merely postcomposes a structure map with `b`; no new term former is needed. A constant `B_i` is terminal only as `id:B_i→B_i` in this slice.

This requirement is essential. If the syntax instead allows an unrestricted point `x:1→X` together with an unrelated map `p:X→B`, then for `B=2` in sets the models split according to the value of `px`. There is no initial model. A based point must specify a fixed base point `b:1→B` and the invertible compatibility `px≃b`.

A precise positive-signature judgment is therefore as follows. Begin with a product of slice categories. At each field, let `M` be the category of models of earlier fields. The new field is a map

\[
S(M)\longrightarrow T(M)
\quad\text{in a stated slice }C/D,
\]

where `D` is fixed in the parameter context at that stage, `S` is accessible, `T` is an accessible right adjoint, and the source's map to `D` is specified from parameters and earlier fields. The displayed source and target expressions must use the question's finite positive grammar. Hom targets are interpreted in the category with their earlier points specified. Higher fields use the same judgment at their stated globular dimension.

This interpretation makes the claimed limit creation correct. The forgetful functor to the product of slices creates limits; the forgetful functor from a nontrivial slice to `C` does not create arbitrary limits.

Under these two requirements, every former has an admissible span/spine translation, and the compiler below supplies its INIT case.

For the all-dimensional conclusion, the INIT and limit fillers are hypotheses in their declared strong interpretation. Presentability of an underlying `(∞,1)`-category alone does not prove a universal property for arbitrary noninvertible higher morphisms. The construction below transfers the supplied fillers; it does not infer enriched initiality from presentability.

## III.2. The other heads, including both homs

Variables, substitutions, and base coherences use the finite strong diagram context. A field has one copy at each vertex and one invertible comparison at each edge. Since `K` has no nonidentity composable pairs, no independent composition-coherence tower must be added to this context.

Finite marked limits and colimits are translated at each vertex. The comparison along an edge is obtained by applying the same universal property to the strongly commuting diagram at that edge. Its higher comparisons come from that head's fillers. Marked arrows of the original limiting diagram retain their marks. The noninvertible cone cells already prescribed by the chosen marked-limit head retain their given orientation.

Tensor is translated pointwise on objects and functors. The comparisons in the `K` direction are strong, so their inverses and coherence fillers provide the required strong comparison for the tensor. This does not assert a fixed-direction tensor law for two noninvertible cylinder comparisons.

For clarity, write `H_A(B)` for either right adjoint, with its adjunction fixed once and for all:

\[
\operatorname{Map}(A\otimes Z,B)
\simeq\operatorname{Map}(Z,H_A(B))
\]

or

\[
\operatorname{Map}(Z\otimes A,B)
\simeq\operatorname{Map}(Z,H_A(B)).
\]

Use the corresponding evaluation and transposition heads throughout; the two choices have different lax orientations. Their strong span translations have the same formal pullback description. At an apex `r` with endpoints `e,e'`, put

\[
\begin{aligned}
H_r={}&H_{A_r}(B_r)
\times_{H_{A_r}(B_e\times B_{e'})}
\bigl(H_{A_e}(B_e)\times H_{A_{e'}}(B_{e'})\bigr).
\end{aligned}
\tag{1}
\]

The first map is induced by the two legs of `B`; the second is induced by precomposition along the legs of `A`, followed by preservation of products by the appropriate right adjoint. Evaluation and transposition are defined using the corresponding evaluation heads and the pullback universal property. Formula (1) is used separately for both homs; one is not substituted for the other.

At a maximal vertex the formula is simply `H_{A_e}(B_e)`. For constant diagrams its right-hand map to the middle term is an equivalence, giving the constant-diagram comparison. The same argument works at every apex of a spine.

Marked inverse heads translate by taking the inverse at each vertex and transporting the strong edge comparisons through the inverse's unit and counit witnesses. Their higher comparisons are obtained from the inverse and coherence fillers.

## III.3. Endpoint models and the correct apex bases

Fix a parameter `K`-diagram `P` and a positive signature `Δ` with sort values `X_i→B_i`. Compute the endpoint initial models using the original binder:

\[
L_e=\mu\Delta(P_e),\qquad e\in E.
\]

Write `L_{i,e}` for their sort-value terms. At an apex `r` with outgoing endpoints `e,e'`, define

\[
M_rL_i=L_{i,e}\times L_{i,e'},
\qquad M_rB_i=B_{i,e}\times B_{i,e'},
\]

and use the fixed base

\[
R_{i,r}
=B_{i,r}\times_{M_rB_i}M_rL_i.
\tag{2}
\]

An apex sort value over this base gives exactly an apex sort value over `B_{i,r}`, two legs to the endpoint sort values, and invertible compatibility with the prescribed maps of bases. If all sort values are unbased, take `B_i=1`, and (2) is the product of endpoint sort values. If the same nonterminal base is constant, (2) is the fiber product of the endpoint sort values over that base.

The term `R_{i,r}` is constructed before applying apex INIT. It is a fixed parameter of that binder, not another unknown sort value.

## III.4. The positivity check for the relative signature

Fix all endpoint model fields. An apex extension of a partial signature is a model of the earlier apex fields with these prescribed endpoint values. We construct its next source and target by the head translation above, making the field a map in the slice that records its endpoint comparisons and its original base comparison.

### III.4.1 Sources

Every translated apex source is accessible. Pointwise finite limits and colimits, tensors or products with fixed apex parameters, and cotensors by fixed apex parameters remain accessible. A cotensor by a nonconstant parameter diagram adds exactly the finite pullback in (1); its endpoint entries are fixed parameters at this stage. Pullbacks and finite products remain accessible. This proof is by structural induction on the given finite source expression.

The resulting expression still has no contravariant use of an unknown sort value. In particular, precomposition in (1) is along the fixed parameter legs `A_r→A_e`, not along an unknown sort value in an exponent. “Independent of the sort values” must include the dependency closure of a parameter's free variables.

### III.4.2 Cotensor targets: the explicit right-adjoint factorization

Suppose an earlier target expression `V` has apex extension

\[
V_r(X)\longrightarrow R_V
\]

and its fixed endpoint values have product `M_V`. The base `R_V` has a prescribed map to `M_V`. For the target `H_A(V)`, put

\[
M_H=H_{A_e}(V_e)\times H_{A_{e'}}(V_{e'}),
\]

\[
R_H=H_{A_r}(R_V)
\times_{H_{A_r}(M_V)}M_H.
\tag{3}
\]

The actual apex target is

\[
H_r(X)=H_{A_r}(V_r(X))
\times_{H_{A_r}(M_V)}M_H,
\]

with its induced map to `R_H`. Equivalently, its functor is the composite

\[
M\xrightarrow{V_r}C/R_V
\xrightarrow{H_{A_r}/R_V}C/H_{A_r}(R_V)
\xrightarrow{q^*}C/R_H.
\tag{4}
\]

Each functor in (4) is a right adjoint. The middle functor is the functor on slices induced by the stated cotensor right adjoint; the last is pullback along the projection from (3). Thus the target preserves all limits in the appropriate slice. Formula (3) and its target are finite expressions using exactly the allowed cotensor and limit heads.

This argument applies recursively to nested cotensors and applies to each Gray internal hom with its own adjunction.

### III.4.3 The remaining target clauses

An unknown sort value over (2) is the identity target in its slice. The allowed terminal/base target is the terminal object of its stated slice. Finite limits of the target constructions preserve limits: after pulling their target bases back to the base of the limiting target, take their finite limit. All these operations are existing finite-limit terms.

For `Hom_X(x,y)`, work in the category with the earlier points and their base images specified. Its terminal apex extension has the induced points. Hom preserves the relevant pointed limits by the declared target clause; in particular,

\[
\operatorname{Hom}_{L_e\times L_{e'}}
((x_e,x_{e'}),(y_e,y_{e'}))
\simeq
\operatorname{Hom}_{L_e}(x_e,y_e)
\times
\operatorname{Hom}_{L_{e'}}(x_{e'},y_{e'}).
\]

The analogous pullback statement handles nonterminal bases. Thus this target also gives a right adjoint on the category of earlier pointed structures. It remains literally an allowed hom target at earlier points.

For a higher cell field, its prescribed source and target are terms of the earlier structure. Perform the same construction in the category with those boundaries specified. The binder explicitly allows such fields. Its target is the corresponding allowed hom/limit target. No contravariant internal hom with an unknown sort value as exponent needs to be introduced merely to encode a cell between operation terms.

### III.4.4 Why the required terminal extension and comparisons exist

The preceding check can be expressed as a target Beck–Chevalley statement. Right Kan extension along `j` gives the terminal extension of sort values with prescribed endpoint values. With bases, it is

\[
R^B(Y)=B\times_{j_*j^*B}j_*Y.
\tag{5}
\]

For a dependent target, the notation must refer to categories of earlier fields, rather than evaluating an incomplete structure on the tuple of bases. Let `F_M:M_K→M_E` be restriction on the models of the earlier fields, and let `R_M` be its already constructed right adjoint. Let `D` be this field's fixed output-base diagram, let `F_D` be restriction on output diagrams over `D`, and let `R_D` be its based right Kan extension. For an allowed target `T`, its canonical mate is an equivalence

\[
\tau_T:T R_M\simeq R_D T_E.
\tag{6}
\]

Here `D` comes from the target's slice typing; it is not an evaluation `T(B)` unless the tuple `B` has separately been supplied with all the earlier required structure. Identity, terminal/base, finite-limit, and pointed-hom targets satisfy (6) by the corresponding pointed-limit calculation. For a fixed parameter diagram `A`, the cotensor clause follows directly from its tensor adjunction. For the left-tensor convention, for example,

\[
\begin{aligned}
\operatorname{Map}(Z,H_A(j_*Y))
&\simeq\operatorname{Map}(A\otimes Z,j_*Y)\\
&\simeq\operatorname{Map}(A_E\otimes j^*Z,Y)\\
&\simeq\operatorname{Map}(j^*Z,H_{A_E}(Y))\\
&\simeq\operatorname{Map}(Z,j_*H_{A_E}(Y)).
\end{aligned}
\]

The right-tensor convention has the corresponding proof. Preservation of the pullback in (5) gives the based version. At a cotensor constructor the output base is the cotensor of the earlier output-base diagram. Notice that `A` need not be a constant diagram.

Here is the exact lifting calculation, including the source. Restriction commutes with both source and target expressions at the maximal vertices:

\[
F_D S\simeq S_EF_M,\qquad F_D T\simeq T_EF_M.
\]

Adjunction therefore gives a source mate `s:S R_M→R_D S_E`; this mate need not be invertible. Given an endpoint operation `a:S_EY→T_EY`, put the operation on `R_MY` equal to

\[
S R_MY\xrightarrow{s_Y}R_D S_EY
\xrightarrow{R_Da}R_D T_EY
\xrightarrow{\tau_{T,Y}^{-1}}T R_MY.
\tag{6a}
\]

The original adjunction between underlying earlier structures restricts to an adjunction on models of this field: the structure equations correspond under the same mate correspondence. Thus the right adjoint still has the prescribed sort value right Kan extension after adding the field. This is an induction on earlier fields, not an assumption that the right Kan extension of a sort value already knows all its operations. No preservation of limits by `S`, and no invertibility of its mate, was used.

At each field, the already specified endpoint operation consequently induces the source's map to the fixed target base. A map from this source to the apex target in that slice is exactly an apex operation with the required invertible endpoint and base comparisons. Induction on fields gives the full relative signature, including dependent and higher fields.

Consequently the result is a finite positive context `Θ_r` with distinguished sort values over (2). It is a literal input to the existing multisorted based INIT.

## III.5. Invoke INIT and build the full recursor

Apply the existing binder separately at every apex:

\[
I_r=\mu\Theta_r.
\]

Its generic base maps are the two legs of the desired diagram, and its generic operations give their strong comparisons. Together with the endpoint models `L_e`, these terms form a diagram model `I^K`.

Here is the complete recursor construction into an arbitrary diagram model `Y`.

1. At each endpoint use the ordinary recursor `f_e:L_e→Y_e`.
2. At each apex form the sort value pullbacks

   \[
   Z_{i,r}
   =Y_{i,r}\times_{Y_{i,e}\times Y_{i,e'}}
     (L_{i,e}\times L_{i,e'}).
   \tag{7}
   \]

   Their given map to `B_{i,r}` makes them objects over (2).
3. Give (7) its `Θ_r` structure using the operations of `Y`, the strong operation comparisons of `f_e`, and target preservation of the relevant pullbacks. Equation (6) is exactly the comparison needed for a target such as a nonconstant cotensor. Sources need only provide their functorial maps into the pullback diagram; they need not preserve the pullback.
4. Apply the relative recursor `I_r→Z_r` and compose with `Z_r→Y_r`.

Every step is an existing term former. At each fixed dimension it uses a finite context. Higher naturality and uniqueness fillers are obtained by the same construction on the specified boundary, using endpoint INIT, apex INIT, and the finite-limit fillers.

For a categorical proof of uniqueness, restrict a map `I^K→Y` to the endpoints. The space of endpoint maps is contractible. Over a chosen endpoint map, the space of extensions is the product of the mapping spaces from `I_r` to the models (7), each contractible by relative initiality. Therefore the total space is contractible. This also proves that the displayed construction supplies the initial model in the diagram category rather than merely an apex candidate.

The binder's generic model, recursor, and every uniqueness head are thus all translated. Endpoint agreement is immediate from the chosen `L_e=μΔ(P_e)`.

## III.6. Constant-diagram comparison for INIT

When the parameters are constant, constant diagrams preserve every positive expression by the preceding head translations. The constant functor on models has right adjoint given by the finite limit of models in the appropriate product of slices. Targets preserve this limit; sources only need functoriality. Thus this adjunction is constructed from the existing limit and model-structure heads.

In particular the constant diagram on `I=μΔ(P)` is initial among diagram models. The comparison with the compiled `I^K` is also explicit:

* The compiled recursor gives `I^K→cI`.
* Form the finite limit model of `I^K`, use `rec:I→lim_K I^K`, and transpose its cone to obtain `cI→I^K`.
* Their composites are equivalent to the identity by the original INIT uniqueness and the compiled INIT uniqueness, with the limit fillers translating the relevant comparisons.

This proves the constant comparison without claiming covariance of INIT in arbitrary parameters.

## III.7. Graphs, composition, and coherent families

Keep the parameter context constant. Let `h:A→B` be a strong `Δ`-model morphism. For every allowed covariant source or target expression, translation preserves the graph span

\[
G(h)=(A\xleftarrow{1}A\xrightarrow h B).
\]

The pointwise cases are immediate. For a cotensor by a constant parameter, the right-hand map in (1) is an equivalence, so its apex is the cotensor at `A` and its legs are identity and the induced map of cotensors. The pointed-hom clause follows in the category of earlier points. Therefore `G(h)` is a well-typed diagram model of `Δ` even though the corresponding statement is false for arbitrary changing parameter diagrams.

For `t:W→X_i` with `W` depending only on the parameter context, the constant comparison identifies `W^K` with `cW`. Its graph-span translation has endpoint values `t_A,t_B`; the identity graph leg identifies its apex value with `t_A`; the other leg therefore gives

\[
U(h)\,t_A\simeq t_B.
\tag{8}
\]

For composable strong maps `A→^fB→^gC`, the composite of their graphs has apex `A×_B B`. The projection to `A` is an equivalence, with inverse induced by `(1_A,f)`. The other leg is equivalent to `gf`. Hence

\[
G(g)\circ G(f)\simeq G(gf).
\tag{9}
\]

This comparison is a strong model comparison: the forgetful functor creates the indicated model pullback. All associativity and unit comparisons for repeated graph composition are the canonical comparisons between the relevant iterated pullback cones. Their higher coherence follows from the contractible spaces of universal cone maps. A finite spine provides exactly the finite diagram needed for any finite composite.

For the coherent cone of values of `t`, one need not assert that separately chosen cells (8) already satisfy every coherence equation. There is a construction that supplies all the coherences explicitly. Let

\[
I=\mu\Delta,\quad f=t_I:W\to UI,
\quad r_A:I\to A.
\]

Apply (8) to the graph of `r_A`, giving

\[
\alpha_A:Ur_A\,f\simeq t_A.
\]

Initiality supplies a coherent family

\[
\varepsilon_h:h r_A\simeq r_B
\]

for every strong `h:A→B`, together with its higher fillers. Define the naturality cell of the specified values `t_A` by

\[
h t_A
\xRightarrow{h\alpha_A^{-1}}
h r_A f
\xRightarrow{\varepsilon_h f}
r_B f
\xRightarrow{\alpha_B}
t_B.
\tag{10}
\]

Transport the higher INIT fillers by the same invertible `α` cells. This gives the full coherent cone. It uses no assumption that the initially obtained `α` family was already natural, and it does not assume arbitrary relation composition is preserved by an internal-hom translation.

## III.8. The full limit form of INIT

The canonical recursors give a cone `cUI→U`. In this section `Nat` means coherently strong cones: their comparisons in the model-index direction are invertible. Its universal property is

\[
\operatorname{Map}(W,UI)
\simeq\operatorname{Nat}(cW,U).
\tag{11}
\]

The forward map sends `f` to `(Ur_A f)_A`. The inverse evaluates a cone at the initial model. Initiality and the cone's naturality give both inverse comparisons at every level. For a definable family the introduction term is therefore the existing substitution term

\[
\Lambda_\Delta t=t[\mu\Delta,\eta].
\]

Its factorization cells are the graph-recursion cells `α_A`, and (10) supplies their coherent cone structure.

For the converse, assume a limit rule with the full universal property (11), not merely introduction and factorization. The limit sort value acquires its model structure because each target preserves the limit: compose a source at the limit with each cone projection and each model's operation, then use the target-limit comparison. This statement also has a constructor-by-constructor term implementation, so it need not be treated as an appeal to an unavailable general left-adjoint former:

* For the target `X_i`, apply the limit introduction/uniqueness heads directly to the family of maps into `X_i`.
* For a terminal/base target, use its terminal map in the stated slice.
* For a fixed cotensor target, transpose the family through its supplied tensor adjunction, apply introduction with the resulting fixed source, and transpose back. The based version postcomposes the source's base map with the adjunction counit.
* For a finite limit target, construct its maps to the target entries by induction. The full uniqueness heads establish their compatibility, and the existing finite-limit head assembles them.
* For `Hom_X(x,y)`, the earlier fields have already supplied the two points at the limit. Use the corresponding endpoint fiber of the appropriate internal hom by the walking arrow. The walking-arrow object itself is derived as the unmarked lax colimit of `1→^id1`, with the endpoint order chosen according to the stated orientation. Transpose the family to maps from the corresponding tensor with this derived object, apply introduction, and use the full uniqueness heads to identify its two endpoint maps with the earlier points. The finite pullback head then factors the result through `Hom_L(x_L,y_L)`. This uses no primitive interval type. The choice of internal hom is the one with the required directed hom as its endpoint fiber; using the other orientation without its corresponding opposite would be incorrect.

Higher fields use the corresponding higher uniqueness and boundary-filling heads; each field has finite dimension and finite boundary data. These constructions lift the limit to the limit of the identity diagram on the strong model category.

A limit of the identity diagram is initial. If `π_A:L→A` is its cone, naturality along its own projections gives `π_Aπ_L≃π_A`; the limit universal property gives `π_L≃1_L`. Naturality along an arbitrary `g:L→A` then gives `g≃π_A`. The full higher universal property makes the space of these maps contractible.

For based sort values, state limit creation in the product of slices. If one states (11) after forgetting the bases, the same conclusion remains valid for this particular identity diagram: a properly positive model category has a terminal model, so its indexing category is weakly contractible, and forgetting a slice creates limits of weakly contractible diagrams. Equivalently, composing a cone with its base maps gives the fixed base map determined by its component at the terminal model. This explains the base data; it does not justify the incorrect blanket assertion that a slice forgetful functor creates all limits.

The construction applies for every distinguished sort to all distinguished distinguished sorts. A complete multisorted limit rule supplies their joint cone and all its universal-property fillers.

## III.9. What this establishes about finite `K`

For spans and finite spines, this is a finite-term implementation of diagram INIT from the existing relative multisorted binder, with the full recursor and higher uniqueness heads. Its relative-target check includes nested nonconstant cotensors and dependent hom targets.

The same method extends along a finite direct category: replace the endpoint products by finite matching limits over the already constructed outgoing subcategory and process vertices in reverse degree. Its nerve has finitely many nondegenerate simplices, so all the required composition data can be recorded in a finite coherent diagram context, subject to the scoped base-coherence theorem.

Alternatively, whenever an actual finite coherent `K`-diagram context and finite hom-end terms have been supplied, one can apply multisorted INIT once to its flattening: distinguished sorts `X_{i,k}`, transition operations, their coherence fields, and translated model fields. The target clauses above prove positivity on the categories of earlier fields. Thus simultaneous INIT replaces the induction; no new indexed INIT is needed at that point.

For a finite category with cycles, listing a transition map per arrow and an invertible comparison per entry of its composition table does not supply that finite coherent context in an untruncated setting. The compiler theorem does not identify such a list with a homotopy coherent `K`-diagram. That is an input-encoding issue distinct from the relative INIT construction proved here.

# Part IV. Q3: undecidability and comma comparisons

This section concerns the revised problem. The undecidability theorem uses only a finite parameter context, an ordinary marked pullback, and a specified lax cylinder. It respects the pullback's cone, so it is stronger than the assertion that arbitrary maps between its two values have undecidable existence.

## IV.1. What a complete variance decision would have to decide

Call a finite, typed cylinder instance *valid* when there is an admissible comparison term together with the invertible compatibility cells required for the head's structure maps. A decision procedure which accepts exactly all valid instances would, in particular, decide validity for the marked pullback head below. No such decision procedure exists.

This does not prevent a decidable sufficient grammar. It prevents a grammar that is simultaneously sound, complete for individual instances, and accompanied by a countermodel for every rejected instance. Completeness restricted to a previously fixed collection of uniform primitive schemas is a different question.

## IV.2. A fixed finite monoid with an undecidable family of unit tests

Choose a deterministic two-register machine R for which reaching state 0 with both registers zero is undecidable as a function of the initial configuration. Such a machine exists; see Lafont, *The word problem*, Theorem 1 and Proposition 1 [R6].

Use symbols a,b,d,e and c_i for the finitely many machine states. Encode (i,x,y) by

\[
w(i,x,y)=a b^x c_i d^y e.
\]

The following finite string rewriting system simulates the machine. The table gives the complete rule schemes; a concrete machine contributes the rules for its actual instructions.

| Instruction at state i | Rules |
|---|---|
| Increment the first register and go to j | c_i → b c_j |
| Increment the second register and go to j | c_i → c_j d |
| If the first register is zero go to j; otherwise decrement it and go to k | a c_i → a c_j; b c_i → c_k |
| If the second register is zero go to j; otherwise decrement it and go to k | c_i e → c_j e; c_i d → c_k |
| Erase a successfully halted configuration | a c_0 e → ε |

State 0 has no machine transition. The decrement rule for the second register removes one d; it is c_i d → c_k.

The left sides have no nontrivial overlaps. Every left side has exactly one state symbol; two overlapping left sides would therefore have to use the same state symbol. Determinism makes that state either an increment instruction, a first-register test, a second-register test, or the halt state. The two alternatives in either test are disjoint. No other overlap is possible because no rule begins with d or e, and no rule ends with a or b. The string rewriting system is therefore confluent. Termination is not asserted or needed.

Let M_R be the monoid presented by these rules as equations. Since ε is irreducible, confluence gives

\[
w=1\text{ in }M_R
\quad\Longleftrightarrow\quad
w\longrightarrow^*\varepsilon.
\tag{1}
\]

For a configuration word w, one has the stronger equivalence

\[
w\text{ has a right inverse in }M_R
\quad\Longleftrightarrow\quad
w=1\text{ in }M_R.
\tag{2}
\]

Here is the extra argument needed for (2). If wv=1, confluence gives a reduction wv→*ε. Before the distinguished final e of the initial prefix w is erased, no rewrite can cross from that prefix into v: every left side mentioning e ends at e, and no left side starts at e. Rewrites in the prefix preserve its form a b^x c_i d^y e until the rule a c_0 e→ε erases the entire prefix. Consequently the prefix must itself reduce to ε. The converse follows from (1).

In particular, for these words,

\[
w\in M_R^\times
\quad\Longleftrightarrow\quad w=1
\quad\Longleftrightarrow\quad R(i,x,y)\text{ reaches }(0,0,0).
\tag{3}
\]

Thus unit membership is undecidable on this explicit family of words in one fixed finitely presented monoid. This argument does not confuse Lafont's term “unit problem,” which means equality to 1, with membership in the group of units: equation (2) proves the additional implication required here.

## IV.3. Reduction to a cone-compatible comparison

Use the following finite parameter context:

- a category Y and a point p:1→Y;
- an endomorphism α_s:p→p for each generator s of M_R;
- an invertible cell α_u≃α_v for each defining relation u=v of M_R.

These are ordinary cells and marked cells of the allowed parameter context. A word w determines the composite τ_w=α_w:p→p. Hold this entire parameter context constant. The only varying variable is another point q:1→Y.

Consider the ordinary homotopy pullback, equivalently the partially lax pullback with its comparison marked invertible,

\[
P(q)=1\times_Y1,
\qquad(1\xrightarrow{p}Y\xleftarrow{q}1).
\]

Use the cylinder

\[
q^-=p,\qquad q^+=p,\qquad q^-\xRightarrow{\tau_w}q^+.
\tag{4}
\]

The required comparison is not merely a map P(p)→P(p). It must transport the universal cone using (4). If an input cone has equivalence u:p≃p, its image cone must have equivalence τ_w u:p≃p, with the specified invertible compatibility cell.

**If w=1, the comparison is admissible.** A finite derivation of w=1 pastes the marked relation cells into an invertible cell τ_w≃id_p. Therefore τ_w is an equivalence. Postcomposing cone equivalences with τ_w defines the comparison by the existing marked-pullback universal property. Its projection and higher compatibility cells are the existing universal-property fillers. Equivalently, the identity functor of P(p), equipped with the comparison τ_w≃id_p, supplies the same construction.

**If w≠1, a countermodel rules out the comparison.** Interpret Y as the ordinary one-object category BM_R, interpret α_s as the generator s, and interpret all relation cells as identities. Then P(p) is the discrete category whose points are the units of M_R. Its distinguished point is the cone id_p. A cone-compatible comparison would send that point to a cone whose invertible comparison is w. Hence w would be a unit, contrary to (3).

We have proved the exact equivalence

\[
\text{the cylinder instance (4) admits the required comparison}
\quad\Longleftrightarrow\quad w=1\text{ in }M_R.
\tag{5}
\]

The implication from right to left is a syntactic construction using a finite relation proof. The implication from left to right is a soundness obstruction in an ordinary category, a special case of the intended higher semantics. Therefore a decision procedure for all such comparisons would decide the machine's halting problem.

Under inclusion of casewise decidable sound criteria, there is no greatest criterion either. If a criterion were greatest, every valid finite instance would belong to it: otherwise adjoining that one instance and its finite comparison derivation would be a strictly larger decidable sound criterion. Equation (5) rules out this possibility. This argument concerns criteria on typed instances; it does not assert that a greatest element cannot exist in an independently restricted finite lattice of user-chosen variance labels.

## IV.4. A sound replacement: explicit comparison certificates

A checkable discipline can require finite certificates for the following local obligations.

1. Each primitive comparison has its actual lax or oplax type, rather than an unqualified covariance label.
2. Composition and whiskering use cells whose boundaries match.
3. A marked cone comparison is accompanied by an explicit inverse and its witnesses after transport.
4. Tensoring a lax comparison uses a tensor action known to preserve that orientation. With the convention in which lax transformations are maps I⊗A→B, right tensoring is permitted by associativity. Arbitrary left tensoring is not.
5. Currying uses the matching one of the two enriched adjunctions.
6. A recursor comparison carries the lifted-comma data specified below, or a separate explicit derivation.

Given such a finite certificate, checking its boundaries and the stated head arities is a syntactic task; no search for an inverse or a coherence proof is hidden in the check. This is a sufficient discipline, not an assertion that uncertified instances are invalid. Equation (5) proves why that last assertion is unavailable.

The counterexamples to the unrestricted primitive extensions remain concrete: a marked pullback cannot transport an arbitrary noninvertible cone comparison; the directed Gray square forbids the unsupported tensor direction; and the six-vertex algebra example forbids either unconditional recursor direction when arbitrary fixed-factor tensor sources are allowed.

## IV.5. Exact comma-lifting hypothesis and orientation

Let I be the generic initial Δ-model. Let A,B be Δ-models and let h:UA→UB have the declared lax model-structure comparisons. Suppose the oriented comma construction

\[
C=(\operatorname{id}_{UB}\downarrow h)
\]

has been lifted to a Δ-model with **strong** model morphisms

\[
p:C\to B,\qquad q:C\to A
\]

and its universal cell

\[
\lambda:Up\Rightarrow h\,Uq.
\tag{6}
\]

The lift must include every operation, every declared higher cell, and every invertibility mark of Δ, with the required boundary compatibilities. The ordinary existence of the underlying comma category does not imply this lifting hypothesis.

Apply INIT to the lifted model C. Strong uniqueness gives equivalences

\[
p r_C\simeq r_B,\qquad q r_C\simeq r_A.
\]

Whiskering (6) by r_C and conjugating by those equivalences yields

\[
\boxed{r_B\Rightarrow h r_A.}
\tag{7}
\]

This is an admissible construction: C uses the existing partially lax limit head; its model structure is the lift certificate; r_C and the two comparison equivalences use existing INIT heads. The all-level compatibility follows from their universal-property fillers.

For the opposite comma C=(h↓id_UB), the universal cell is h Uq⇒Up, and the result is instead

\[
\boxed{h r_A\Rightarrow r_B.}
\tag{8}
\]

This is the exact hypothesis for the comma proof. It is not claimed necessary for every possible, unrelated construction of a recursor comparison.

### IV.5.1 Arity-level sufficient conditions

For one operation a:S(A)→T(A), b:S(B)→T(B), write the lax preservation cell as

\[
\delta:b\,S(h)\Rightarrow T(h)\,a.
\]

Assume S acts on the chosen lax cells and T preserves the comma universal property in that same enrichment, compatibly with all earlier arity declarations. Then the desired operation on C is the transpose of

\[
bS(p)
\xRightarrow{\,bS(\lambda)\,}
bS(h)S(q)
\xRightarrow{\,\delta S(q)\,}
T(h)aS(q),
\tag{9}
\]

together with the two maps bS(p):S(C)→T(B) and aS(q):S(C)→T(A).

The comma universal property of T(C) supplies S(C)→T(C). Repeating this at each declaration constructs the lifted signature. At a higher-cell declaration, use the corresponding higher-dimensional universal property and the model-morphism compatibility for that declaration; at an invertibility mark, use the equivalence-reflection part of the comma comparison. Thus the condition is on the actual oriented universal property, at every declared level. Mere accessibility of S and ordinary limit preservation by T do not establish it.

### IV.5.2 Strict 2-monads give a direct example

Let T be a strict 2-monad on a 2-category with commas, let a:TA→A and b:TB→B be strict algebras, and suppose

\[
\delta:bT(h)\Rightarrow h a
\]

is a lax algebra-morphism comparison. On C=(id_B↓h), define c:TC→C using the cone

\[
bT(p)\xRightarrow{bT(\lambda)}bT(h)T(q)
\xRightarrow{\delta T(q)}h aT(q).
\]

Its projections satisfy pc=bT(p) and qc=aT(q). The unit and multiplication equations follow by applying the comma universal property to the two projected equations and the algebra-morphism axioms for δ. Thus p,q are strict algebra morphisms, and (7) follows. The dual comparison uses the opposite comma and gives (8). This calculation is the concrete special case of the enhanced-category lifting framework of Lack–Shulman [R7].

# Appendix A. Marked weights and the exact base lemma

## A.1. A fixed-weight formulation of partially marked lax limits

Let V be a presentably monoidal (∞,1)-category with a tensor preserving colimits separately, and fix the conventions

\[
\operatorname{Map}(Z,[A,B]_r)\simeq\operatorname{Map}(Z\otimes A,B),
\qquad
\operatorname{Map}(Z,[A,B]_\ell)\simeq\operatorname{Map}(A\otimes Z,B).
\]

For applications V is the underlying (∞,1)-category of higher categories with its directed Gray tensor. The two enriched hom structures are kept distinct.

Let J be an ordinary category and M a specified set of its arrows. For each j define the covariant slice weight

\[
W_M(j)=(J/j)[M_j^{-1}],
\]

where M_j consists of those arrows in J/j whose underlying arrow in J belongs to M. Postcomposition J/i→J/j takes M_i into M_j and therefore induces W_M(i)→W_M(j). Thus W_M:J→V is a well-defined fixed diagram.

For a diagram F:J→V, define the indicated orientation of a partially lax cone with vertex X by a coherent natural map

\[
W_M\otimes cX\longrightarrow F.
\tag{1.1}
\]

For J=[1], W_empty(0)=1 and W_empty(1)=[1]. The postcomposition map selects the source of this interval. Consequently (1.1) specifies two maps x_0:X→F_0 and x_1:X→F_1 and a lax comparison F(u)x_0⇒x_1. Marking u localizes the interval to the walking equivalence and makes this comparison invertible. For general J, the same slices encode composites and all their coherence; localization requires the comparisons indexed by M to be equivalences. If all arrows are marked, each localized slice is contractible, since J/j has a terminal object, and this is the ordinary coherent conical limit.

The representing partially lax limit is

\[
L_M(F)=\lim_{(i\to j)\in\operatorname{Tw}(J)}[W_M(i),F_j]_\ell.
\tag{1.2}
\]

Indeed, mapping from X turns (1.2) into the end formula for the mapping space in (1.1). This identifies all the coherent data, rather than merely its set of cones.

The opposite tensor order cX⊗W_M uses the right internal hom in (1.2). The names “lax” and “oplax” depend on the stated tensor convention; formulas (1.1)–(1.2) fix the convention without relying on the names.

### Full enriched universal property

The matching enriched hom is H_r(X,Y)=[X,Y]_r. There is a mixed closed identity

\[
[X,[W,F]_\ell]_r\simeq[W,[X,F]_r]_\ell.
\tag{1.3}
\]

To verify (1.3), map an arbitrary Z into each side. Both sides classify maps W⊗Z⊗X→F. In particular, no interchange of W and Z and no symmetric structure is assumed.

Applying (1.3) termwise to the end in (1.2) proves

\[
H_r(X,L_M(F))\simeq
\lim_{(i\to j)\in\operatorname{Tw}(J)}
[W_M(i),H_r(X,F_j)]_\ell.
\tag{1.4}
\]

The right side is the V-valued object of the prescribed partially lax cones. Thus (1.2) has the universal property on every cell dimension in this enrichment. The other orientation follows by reversing tensor order throughout; its matching hom is H_ell and its cotensor is the right internal hom. In a nonsymmetric monoidal category the cotensor uses this opposite closed side.

## A.2. Pointwise construction in strong K-diagrams

Let D=Fun(K,V), with pointwise tensor, and let c_K:V→D be the constant functor. Its external homs are characterized by

\[
\operatorname{Map}_V(Z,H_r^D(A,B))
\simeq\operatorname{Map}_D(c_KZ\otimes A,B),
\]

and the corresponding reversed-order formula for H_ell^D.

Use the same weight at every k: the D-valued weight is c_KW_M. For fixed W, the functor c_KW⊗(-):D→D is pointwise. Its right adjoint is therefore pointwise:

\[
([c_KW,F]_{\ell,D})(k)\simeq[W,F(k)]_\ell.
\tag{2.1}
\]

The end over Tw(J) is also a pointwise limit. Consequently the marked limit in D satisfies

\[
(L_M^D F)(k)\simeq L_M^V(F(k)).
\tag{2.2}
\]

This is compatible with its complete enriched universal property, not just its underlying (∞,1)-categorical value. In fact,

\[
H_r^D(X,[c_KW,F]_{\ell,D})
\simeq[W,H_r^D(X,F)]_\ell.
\tag{2.3}
\]

Testing against Z gives, successively, maps in D out of

\[
c_KZ\otimes X,
\qquad c_KW\otimes c_KZ\otimes X,
\qquad c_K(W\otimes Z)\otimes X,
\]

which proves (2.3) by the two defining adjunctions. Apply it inside the end to obtain the analog of (1.4). This proves (2.2) at every level of the matching enrichment. The opposite orientation has the analogous proof with r and ell exchanged.

The argument applies to every K for which Fun(K,V) exists, including spans and spines. It also applies to any other explicitly supplied fixed oriented weight, including a weight for a finite higher diagram, since only the weight's constancy in K, the closed adjunction, and the end are used. The slice formula J/j above is asserted only for an ordinary category J; it is not a construction of a weight for an unspecified higher context.

There is no assumption that localization preserves pullbacks. The localization is performed on the fixed weight W_M before the weighted limit is formed. This is different from localizing an unmarked limit value. All pullbacks and ends in (1.2) and (2.2) use the already specified weight. Equivalences are detected pointwise, so the marked cone comparisons remain equivalences after passing to the strong diagram category.

The corresponding weighted colimit statement is obtained from its defining coend: fixed tensor actions and coends are pointwise in Fun(K,V). In the opposite enrichment the tensor factors are reversed. Again, the marked weight is fixed first; no left-exactness of localization is asserted.

### What this supplies syntactically for an existing marked-limit head

The syntax need not define W_M as a new object. If the original marked-limit head and its higher fillers have the universal property above, its span translation uses that same head at each vertex. For each edge a:k→l, postcompose the universal cone at k with the strong diagram map F(a). The invertible structure comparisons of F(a) paste to a cone on F(l) with vertex L_M(F(k)); marked comparisons stay invertible under this pasting. The original mediating-map head gives L_M(F(a)). Its higher uniqueness fillers give the comparison with identity edges, composites, and all already supplied strong coherence data. Apply the same construction to projection/filler heads using the enriched universal property. This is a finite construction for a finite span or spine and adds no weight object or new limit former.

This clause presupposes the base language can form the finite pastes and their strong comparisons. Appendix A.3 identifies the precise base statement needed; the weighted-limit argument does not prove that base statement by itself.

## A.3. The exact remaining head-local lemma for L

Let Δ be a globular pasting context and c=coh_{Δ,B} any head admitted by the R2 rule. There are two cases: c is the operation associated to the directed total cell, or its boundary has equal image in the specified free strict Gray-enriched category.

Form the generic strong-morphism context C_str(Δ). It has two substitutions Δ^- and Δ^+, a 1-cell h_x:x^-→x^+ for each 0-variable x, and an invertible track for each positive-dimensional variable, with the usual globular-cylinder boundary. In low dimensions these boundaries are explicit:

\[
\widehat f:h_y f^-\Rightarrow f^+h_x
\quad(f:x\to y),
\tag{3.1}
\]

and

\[
\widehat\alpha:
\widehat g\cdot(h_y\alpha^-)
\Rightarrow
(\alpha^+h_x)\cdot\widehat f
\quad(\alpha:f\Rightarrow g).
\tag{3.2}
\]

Fix one bracketing convention. In higher dimensions the boundary is defined recursively by pasting the tracks on the globular source and target, exactly as in (3.2). Only the tracks (3.1), (3.2), and their higher analogs are marked invertible. The h_x themselves are arbitrary 1-cells.

**Head-local marked-cylinder reification lemma.** For every such c, after the tracks of its proper boundary subterms have been constructed, the corresponding track type for the endpoint terms c[Δ^-] and c[Δ^+] is inhabited by a finite L term in C_str(Δ). The inhabitant has an inverse and the higher inverse witnesses as L terms. These choices commute with substitution; for composable strong cylinders, the direct and pasted choices have L coherence terms, and these coherences extend through finite strings in every dimension.

This lemma only concerns the generating heads and their generic strong cylinders. It does not assert that arbitrary terms equal in a strict quotient have a comparison. For a span or spine there are no nonidentity composable arrows in the indexing category, so the first part is the exact base clause needed for translation. The composable-cylinder part is needed when comparing graphs of composite model maps and asking for coherent naturality.

**Necessity.** Apply the requested L translation to the judgment Δ⊢c:B and then restrict a span to one of its edges. This gives the claimed track and its inverse witnesses. Requested compatibility of graphs supplies its composable-cylinder coherences.

**Sufficiency for the L fragment.** Induct on the term derivation. Variables use the generic tracks. For c[σ], translate every entry of σ by the induction hypothesis and substitute the resulting strong-cylinder map into the chosen head-local witness for c. The resulting term has the required track type by the substitution laws. Inverses and coherences are substituted in the same way. Types and substitutions are treated simultaneously. Thus this head-local lemma is exactly the additional proof obligation for the base fragment; a full relative-coherence theorem on all strong-Steiner contexts is stronger than necessary.

### What the Gray-tensor argument does and does not prove

At the strict Gray level, tensoring the globe chains constructs the relevant cylinder pastes. Interchangers involving an invertible track have inverses. The latter assertion has a local constructive proof: for a lax transformation η and an invertible arrow f with inverse g, its naturality cell η_f has inverse obtained by whiskering η_g by G(f) on the left and F(f) on the right and inserting the unit/counit comparisons. In the strict notation

\[
\eta_f:G(f)\eta_x\Rightarrow\eta_yF(f),
\]

\[
\eta_f^{-1}=
G(f)\eta_gF(f):
\eta_yF(f)\Rightarrow G(f)\eta_x,
\]

where G(f)G(g)=1 and F(g)F(f)=1 are used in the second display. In the weak notation these equalities are replaced by the specified invertible unit/counit cells. The composition and unit coherence for η show both inverse identities. The same argument applies to a Gray interchanger by the closed adjunction. Its local composition/identity witnesses have globular pasting arities and so can be expressed by the appropriate L operations and equal-image coherences.

This proves reversibility of the relevant local interchangers. It does not, on its own, prove the head-local lemma: a cell in a free strict Gray cylinder must still be reified as an L term with exactly the weak boundary terms c[Δ^-] and c[Δ^+]. The cylinder is generally a nonglobular computad. The stated L rule admits a coherence only when its arity is a globular pasting context. Calling the whole cylinder a coherence arity would add an unstated rule. A proof must instead give a finite decomposition into permitted globular heads and boundary adjustments, for both total-cell heads and equal-image coherence heads, and prove the resulting choices compatible with substitution and cylinder composition.

I have not established that reification lemma from R2's rules. The false relative-coherence assertion in R2 §3 does not establish it. Nor does its failure prove the corrected lemma impossible. The weighted-limit theorem and the strict Gray construction are complete semantic results; they must not be advertised as a completed admissible L compiler.

# Appendix B. What changing the cyclic-diagram interface would require

The `BC₂` argument rules out the exact input recipe in source §2. It does not show that a finite context can never specify a coherent action indirectly. An input category equipped with a fibration over the indexing category can retain coherence which a finite list of individual comparison cells forgets.

There is a precise semantic basis for this alternative. Gepner–Heine's *Fibrations in Oriented Category Theory*, Corollaries 3.1.7 and 3.2.11, characterize a 1-cocartesian fibration by a fully faithful left adjoint to

\[
q:\operatorname{Fun}(I,E)
\longrightarrow E\times_K\operatorname{Fun}(I,K).
\]

Here `Fun(I,-)` is the cartesian functor category, rather than either Gray internal hom. Their *Colimits in Oriented Category Theory*, Theorem 4.3.2, proves the Grothendieck equivalence; Theorem 4.4.2 and Corollary 4.4.3 give the oriented refinement [R8, R9]. These results justify the semantic alternative. They do not assert the syntactic theorem asked for in the attachment.

The candidate relative signature would use a distinguished category `E→K`, a lift operation

\[
L:E\times_K\operatorname{Fun}(I,K)\to\operatorname{Fun}(I,E),
\]

a unit, a counit, and the appropriate adjunction data. A strong counit can be specified through a functor

\[
\operatorname{Fun}(I,E)\times I\to\operatorname{Fun}(I,E)
\]

with its endpoint conditions. A bare outer-lax cell is not an equivalent specification. The displayed source and target expressions are positive if the required cartesian fixed cotensor is available, but a finite correct presentation of the complete adjunction must still be justified.

A full translation through this different interface would also need terms for the indexing category, an exact identification of strong diagram morphisms, and finite definitions of the relative Gray tensor and its two internal homs. Straightening supplies these structures semantically; it does not make them finite expressions in the note's existing heads. None of those requirements is dismissed as impossible here.

Consequently, adding indexed INIT is not shown necessary by the negative theorem. Merely adding such a binder while retaining the information-losing input context would not repair the counterexample either. The input first has to determine the coherent parameter diagram.

# Appendix C. Verification and remaining scope

## C.1 Executable evidence

The accompanying archive includes the source note, this report, and four complete Python verifiers, with one runner and its JSON output.

| Verifier | What it checks | What it does not claim |
|---|---|---|
| `r2_relative_coherence_conflict.py` | The directed chain basis of `D²∨₀D²`, its unitality and strong loop-freeness, and the missing reverse cell in the Gray square | A general type checker for `L` |
| `r2_c2_coherence_check.py` | Normalized `BC₂` boundaries, vanishing mod-2 coboundaries, and the nonzero higher class beyond a supplied finite bound | A machine formalization of classifying spaces or Dold–Kan |
| `r2_q3_cone_check.py` | The cone obstruction in three exact finite monoids, and the rewrite-scheme delimiter and overlap invariants | A decision procedure for the undecidable unit tests |
| `q3_countermodel_check.py` | The finite directed square and the six-vertex obstructions to the two unconditional lax recursor directions | A derivation of the general comma-lifting hypothesis |

Run the archive's `verify_followup.py` with Python 3.10 or later. It runs each check, fails if any subprocess fails, and writes `verification.json`. The universal mathematical arguments, including the quantified `BC₂` separation and the halting reduction, are proved in the report; finite executions are evidence for their finite calculations.

## C.2 Exact boundary of the conclusions

The following are proved here: the contradiction in the retained coherence premise; the fixed-`K`, fixed-signature obstruction to Q1's specified interface; the relative INIT compiler for spans and spines; the marked-weight pointwise theorem; the complete-casewise-decidability obstruction for Q3; and the comma construction with its stated lifting hypotheses.

Two stronger claims are **not** established:

1. The head-local strong-cylinder lemma follows from the revised globular `L` rules. Appendix A states the exact lemma and proves that it is necessary and sufficient for the missing base clause. The construction of a strict Gray cylinder cell is insufficient without a derivation using the permitted globular arities.
2. Every different finite encoding of cyclic diagrams fails, or conversely that the fibration interface in Appendix B gives a finite translation of every existing head. The finite-interface counterexample settles neither statement.

Thus this report refutes the main universal claim under the input convention actually written in the source and resolves the revised INIT construction for the graph shapes. It does **not** assert an unconditional all-term theorem for a repaired base calculus, or claim that every associated question about alternative encodings has been closed.

# Appendix D. Finite countermodels for unrestricted lax rules

## D.1 neither recursor orientation is uniform for the declared sources

This separate counterexample remains meaningful when the required lax comparisons are considered individually in an oriented setting.

Fix the square \(S=I\otimes I\) and the lax convention G(a)η_x⇒η_yF(a). Let \(L_0,L_1:I\to S\) be the two horizontal embeddings. A lax transformation \(L_0\Rightarrow L_1\) would require \(Q\Rightarrow P\); hence none exists.

Consider the permitted positive signature

\[
\Delta(I)=(X,\ p:1\to X,\ m:I\otimes X\to X).
\]

Put \(C=I\amalg S\). Define \(m:I\otimes C\to C\) to be the inclusion of \(S\) on the \(I\otimes I\) summand and constant at \(s_{11}\) on the \(I\otimes S\) summand. Let \(p_0,p_1\) choose 0 and 1 in the \(I\) summand, and set

\[
A=(C,p_1,m),\qquad B=(C,p_0,m).
\]

The identity functor \(h:C\to C\) has generator-wise lax model data \(p_B\Rightarrow hp_A\), given by \(0\to1\), and the identity operation comparison. There are no equations on this signature.

For any generic model with the source's strong recursor preservation laws, put

\[
j=m_\mu(1_I\otimes p_\mu):I\to\mu.
\]

The preservation laws give

\[
r_Aj\simeq L_1,\quad r_Bj\simeq L_0,\qquad
r_Ap_\mu\simeq p_1,\quad r_Bp_\mu\simeq p_0.
\]

Thus \(r_B\Rightarrow hr_A\) would restrict along \(j\) to the nonexistent \(L_0\Rightarrow L_1\). The reverse \(hr_A\Rightarrow r_B\) would restrict along \(p_\mu\) to the nonexistent arrow \(1\to0\). The target has no nonidentity equivalences that could change either conclusion.

For the opposite convention on lax squares, take \(m:X\otimes I\to X\), set \(A=(C,p_0,m)\), \(B=(C,p_1,m)\), and define \(m\) by the same inclusion and constant maps on the corresponding right-tensor summands. The comparison \(hp_A\Rightarrow p_B\) is \(0\to1\). Restriction along \(m_\mu(p_\mu\otimes1_I)\) gives the vertical embeddings, whose comparison in that convention again requires \(Q\Rightarrow P\); the reverse comparison fails at the selected point.

This is a concrete reason the suggested comma argument needs a further hypothesis. If the correctly oriented comma construction actually lifts to the algebra category with strong projections, initiality supplies the comparison. For a strict 2-monad and lax comparison \(bT(h)\Rightarrow ha\), the comma \((\operatorname{id}_B\downarrow h)\) supplies \(r_B\Rightarrow hr_A\). A colax comparison uses \((h\downarrow\operatorname{id}_B)\) and supplies \(hr_A\Rightarrow r_B\). The algebra operation is obtained by pasting the universal comma cell with the specified algebra comparison; the algebra and morphism axioms give its unit and multiplication axioms. Accessibility of the underlying source functor does not supply this lifting. See Lack–Shulman [R7] for the relevant enhanced-category lifting conditions.

## D.2 the tensor question has different answers at different dimensions

For functors \(u:A_0\to A_1\), \(v:B_0\to B_1\), the underlying tensor bifunctor supplies \(u\otimes v\); neither functor must be invertible.

The same assertion for two arbitrary noninvertible higher comparisons is false. Take

\[
f_\epsilon:I\to I\times I,\quad f_\epsilon(i)=(i,\epsilon),
\qquad
g_\epsilon:1\to I,\quad g_\epsilon(*)=\epsilon.
\]

Both \(f_0\Rightarrow f_1\) and \(g_0\Rightarrow g_1\) are noninvertible natural transformations. A lax comparison

\[
f_0\otimes g_0\Rightarrow f_1\otimes g_1
\]

would, after postcomposition with \(\pi_1\otimes1_I\), give the impossible \(L_0\Rightarrow L_1\).

For the convention identifying lax transformations with maps \(I\otimes A\to B\), right tensoring is supported by associativity. Left tensoring requires passing the interval past the left tensor factor, which is exactly where the wrong-way interchange can be missing. Opposite conventions exchange these roles.

# References

The results specific to the revised problem are proved above. These are the primary mathematical inputs used in those proofs.

**[R1]** Richard Steiner, *Omega-categories and chain complexes*, Homology, Homotopy and Applications 6 (2004), 175–200. Unital and strongly loop-free augmented directed complexes, the tensor differential, and the strict tensor construction. <https://arxiv.org/pdf/math/0403237>

**[R2]** Timothy Campion, *The Gray tensor product of (∞,n)-categories*, Theorem A and §3. Biclosed Gray tensor and agreement on strict cubes. <https://arxiv.org/pdf/2311.00205>

**[R3]** David Gepner and Hadrian Heine, *Oriented Category Theory*, §§1.4–1.5 and 3.2. Oriented, antioriented, and bioriented enrichment. <https://arxiv.org/pdf/2510.10504v2>

**[R4]** Cristina Costoya and Antonio Viruel, *A primer on the group of self-homotopy equivalences: a rational homotopy theory approach*, Graduate Journal of Mathematics 5 (2020), 76–87, Theorem 2.4. Homotopy groups of the classifying space of unpointed self-equivalences of an Eilenberg–MacLane space. <https://gradmath.org/wp-content/uploads/2020/10/GJM2020_Costoya-Viruel.pdf>

**[R5]** Jacob Lurie, *Kerodon*, §2.5.6, especially Constructions 2.5.6.3 and 2.5.6.9 and Corollary 2.5.6.13. Explicit Eilenberg–MacLane construction and the normalized-chain adjunction. <https://kerodon.net/tag/00QQ>

**[R6]** Yves Lafont, *The word problem* (2007), Theorem 1 and Proposition 1. A fixed two-register machine with undecidable special halting and its finite monoid encoding. Part IV proves the additional unit-membership and cone-comparison reductions required here. <https://www.i2m.univ-amu.fr/perso/yves.lafont/pub/word.pdf>

**[R7]** Stephen Lack and Michael Shulman, *Enhanced 2-categories and limits for lax morphisms*, Advances in Mathematics 229 (2012), 294–356. Enhanced-category lifting framework. The specific comma formula used here is proved in Part IV. <https://arxiv.org/pdf/1104.2111>

**[R8]** David Gepner and Hadrian Heine, *Fibrations in Oriented Category Theory*, Corollaries 3.1.7 and 3.2.11. <https://arxiv.org/html/2607.18418v1>

**[R9]** David Gepner and Hadrian Heine, *Colimits in Oriented Category Theory*, Theorems 4.3.2 and 4.4.2 and Corollary 4.4.3. <https://arxiv.org/html/2608.02592v1>

**[R10]** Eric Finster and Samuel Mimram, *A Type-Theoretical Definition of Weak ω-Categories*, LICS 2017. This concerns ordinary CaTT; it is not a proof of the changed Gray rule's strong-cylinder lemma. <https://arxiv.org/abs/1706.02866>

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified (Part I, Part II, Part IV checked in detail; Part III read at construction level).** Evidence `tools/researcher-checks/diagram-parametricity-r2-evidence.zip`; all five programs re-run here, exit 0.

1. **Part I: our prompt contained a false claim.** §3 of the prompt stated relative coherence for L against images in the free *strict ω*-category on strong-Steiner contexts. That is false in L: on D² ∨₀ D², (βg)·(pα) and (qα)·(βf) have equal strict images but only one direction exists in 𝔉 (the directed Gray square). Checked. The prompt writer's error (it confused L with L⁺, where mixed cells are inverted; cf. `gray-catt-invertible-mixed-cells-*`). What the translation actually needs is the smaller **head-local marked-cylinder reification lemma** (Appendix A.3): for every admitted head c over a pasting context Δ, the track type between c[Δ⁻] and c[Δ⁺] in the generic strong-cylinder context C_str(Δ) (arbitrary 1-cells h_x, invertible tracks on positive-dimensional variables) is inhabited by an L term with inverse witnesses, compatibly with substitution and cylinder composition. Necessity and sufficiency (by induction on derivations) are correct. Not proved in the response; local reversibility of interchangers with an invertible track is proved, but the reification of a free Gray cylinder cell as a finite composite of admitted globular heads is not.
2. **Part II: Q1 is false for the literal finite interface, at K = BC₂.** Two coherent C₂-actions on K(𝔽₂, n) with identical data through any fixed finite dimension and inequivalent classifying maps (H^{n+1}(BC₂; 𝔽₂) = 𝔽₂); since μ(X, c : A → X) = (A, id), a translation reading only finite copy/transition data cannot recover both. Checked (the normalized-chain argument and the Kerodon Eilenberg–MacLane model). The exact class where "list every nondegenerate simplex" terminates is the finite **direct** categories (no directed cycles), which include spans, spines and the walking arrow, the shapes the project uses. In the 1-categorical case simultaneous multisorted INIT handles cycles.
3. **Part III: Q2 for spans and finite spines (and finite direct K) is proved conditionally on the reification lemma.** The INIT case is compiled from multisorted INIT over bases; graph spans, composition of graphs (9), the coherent cone (10) and the full limit form (11) are constructed, the limit form being equivalent to INIT only under the full universal property (introduction and factorization alone do not suffice). Read; correct. It requires **slice typing** of based operations (a based point specifies its base point; an unrestricted point plus an unrelated map to B has no initial model); spec §9.3's "operations into X_i taken over B_i" already says this.
4. **Part IV: a complete decidable variance criterion is impossible.** Reduction from a two-register machine through a marked pullback over BM_R: the comparison exists iff w = 1 in a fixed finitely presented monoid. Checked; no greatest decidable sound criterion either. Replacement: explicit comparison certificates (§IV.4). **Comma lemma, exact form:** if (id_B ↓ h) lifts to a Δ-model with strong projections, INIT gives r_B ⇒ h r_A; the opposite comma gives h r_A ⇒ r_B. Sufficient arity-level condition (§IV.5.1); strict 2-monads as an instance. Correct.

**Consequences.** S46: (a) narrowed to finite direct shapes (enough for spans, spines and the graph lemma); the every-term R-translation and the limit form of INIT are reduced to the head-local reification lemma, which goes out as the single remaining question in `outbox/diagram-parametricity-r3.md`; (c) the comma lemma is settled in its exact lifting form; Form D's variance check must be certificate-based, not a decision procedure.
