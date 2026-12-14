# Parametricity over diagram shapes for a dependent type theory of weak ω-categories with limits, colimits, closed structure and initial models

*A self-contained problem. §1 fixes the type theory and its intended model, §2 the notion of a diagram interpretation, §3 what is known, and §4 the questions. The main question is Q1. Q2 and Q3 are consequences or refinements, and §5 lists fallbacks.*

## 1. The theory 𝕋

**Base.** CaTT (Finster–Mimram, LICS 2017). Types are `⋆` and `u →_A v`. Terms are variables or `coh_{Γ,A}[γ]`, where Γ is a globular pasting context and A a type that is *full* in Γ (it uses every variable, or it is a composition type whose source and target use exactly the source and target boundaries). Substitutions are as usual. There are no definitional equalities other than those of substitution. Every equation one wants is witnessed by a higher cell.

**Intended model.** 𝒦 = Cat_ω, the (∞,1)-category of (∞,∞)-categories (or any presentable model of it), viewed as an ω-category in which ⋆ ranges over objects, `x →_⋆ y` over functors, and higher types over (lax) natural transformations and their higher cells. A context Γ is interpreted as a Γ-shaped diagram in 𝒦, i.e. a model of Γ.

**Extra term formers.** 𝕋 extends CaTT by the following formers. Each is a *head* h with an arity context Γ_h and a type A_h over Γ_h, used as h[σ] for σ : Δ → Γ_h. INIT is a *binder*. All universal properties are stated by further heads producing cells (fillers), at every level, never by definitional equations.

1. **Limits and colimits of finite diagrams, possibly partially lax.** For a finite context Γ (a diagram shape) with a set M of *marked* arrows: `lim_{Γ,M} : ⋆`, its cone components, and fillers for every horn of the cone context, at every dimension. A marked arrow's cone cell is invertible. Unmarked arrows get lax cells in a fixed orientation. M = all arrows is the ordinary (strict, homotopy) limit. Dually for colimits.
2. **Gray tensor and its two internal homs.** `A ⊗ B`, `A \ B`, `B / A`, with the evaluation (counit) heads and the fillers witnessing the two adjunctions, at every level.
3. **Inverses.** For a cell t marked invertible, heads for its left and right inverses and for the cells witnessing invertibility.
4. **Initial models of positive contexts (INIT, a binder).** A *positive context* is a finite context Δ with a distinguished object variable X such that:
   - in the target of every operation variable, X occurs only under limit-preserving operations: X itself, ⊤, hom objects `Hom_X(x, y)` at points x, y given by earlier variables, cotensors `[A, X]` and lax cotensors by objects A not mentioning X, and finite limits of these;
   - in the source of every operation variable, X occurs under accessible covariant operations: finite limits, colimits, ⊗ or × with fixed objects, and cotensors by fixed objects;
   - cell variables are cells (of any dimension) between composites of earlier operations, with targets obeying the target condition;
   - X never occurs contravariantly.

   More generally, the distinguished variable may lie **over a fixed base** B (a structure map X → B, with operations into X taken over B and B playing the role of ⊤ in the target condition); models then live in 𝒦/B. The formers are `μΔ : ⋆` with a generic model η : Δ[μΔ/X], for every model (A, σ) of Δ a map `rec_σ : μΔ → A` with invertible cells making it a *strong* model morphism (the structure cells are invertible), and fillers making any two strong model morphisms out of η invertibly connected, at every level. A model morphism is itself a finite context (two copies of Δ, a map of carriers, an invertible cell per variable of Δ). This is sound in 𝒦: the forgetful functor from models to 𝒦 is accessible and creates limits, and the target condition is exactly what gives a left adjoint to every target.

There are no universes, no type of objects, and no interval type.

## 2. Diagram interpretations

Let K be a finite 1-category. Fun(K, 𝒦) is again an ω-category of the same kind, and it has all the structure 1–4 (pointwise where possible: limits, colimits and ⊗ pointwise; internal homs by the usual end formula; initial models because Fun(K, 𝒦) is presentable). For an object k of K write ev_k : Fun(K, 𝒦) → 𝒦, and c : 𝒦 → Fun(K, 𝒦) for the constant-diagram functor.

Call k **maximal** if no non-identity arrow of K leaves k. Then ev_k preserves the internal homs, because the exponential at k is computed from the representable K(k, –) = {k}. If K has an initial object, c preserves internal homs.

A **K-interpretation** of a context Γ is a model of Γ in Fun(K, 𝒦), i.e. a K-indexed diagram of models of Γ with strong transition maps. Syntactically it is a context Γ^K: copies of the variables at each object of K, and for each arrow of K and each variable a transition component, with invertible cells for the strong structure. This is ordinary CaTT context syntax.

A **K-translation** of a term `Γ ⊢ t : A` is a term `Γ^K ⊢ t^K` denoting t in Fun(K, 𝒦), together with, at each maximal k, an invertible cell between the k-component of t^K and t at the k-copy of Γ. It is **admissible** if t^K is a 𝕋-term built by structural recursion on t, each former's translation being a 𝕋-term built from the universal property of that same former (and of limits, for the internal homs), with no new rule.

**The two cases that motivate this.**
- **K = Λ = (e⁻ ← r → e⁺)**, spans. A Λ-interpretation is a relation (a span of models with strong legs). At the apex r, the internal hom is *Reynolds' arrow*: the limit of `[A_r, B_r] → [A_r, B⁻ × B⁺] ← [A⁻, B⁻] × [A⁺, B⁺]`. Λ has an initial object, so constant spans are preserved ("identity extension").
- **The walking arrow [1] with lax squares** (Gray-lax functors [1] → 𝒦). A lax interpretation is a lax transformation between two models, i.e. a *cylinder*: for each variable x a cell x↑ : a_x → b_x. A translation then gives *lax naturality* t↑ : a_t → b_t. For plain CaTT (coherences only) this is known at every depth (see §3).

## 3. What is known

- **Coherences.** For plain CaTT, every term t over any context Γ and every up-closed set Y of variables has a naturality term t↑ over the cylinder context Γ↑Y (two copies of Γ joined by lax cells on Y), built from coherences by structural recursion. Up to depth 1 this is Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types* (arXiv:2501.11620). At every depth it follows from "relative coherence": in every finite strong-Steiner computad, parallel terms with equal strict image are connected by a coherence term, in every dimension.
- **Lax naturality of the other formers fails without side conditions.** Three counterexamples in 𝒦 restricted to sets and posets:
  - (a) *Strict pullback.* Shape A → C ← B. Minus diagram constant at ⊤, so the limit is ⊤. Plus diagram A⁺ = B⁺ = ⊤, C⁺ = [1], legs 0 and 1, so the limit is ∅. The lax transformation with identity components on A, B and the constant 0 on C (cells 0 = 0 and 0 ≤ 1) would need a map ⊤ → ∅. The mirror choice refutes the opposite orientation.
  - (b) *Internal hom, contravariant argument.* With A⁻ = ∅ → A⁺ = ⊤ and B = ∅, there is no map [A⁻, B] → [A⁺, B].
  - (c) *Inverses.* The cylinder cell of t⁻¹ points opposite to the one obtained from t↑ by whiskering with inverses, so it exists only if t↑ is invertible.
- **Limits for lax morphisms.** Lack–Shulman, *Enhanced 2-categories and limits for lax morphisms* (Adv. Math. 229, 2012): for a 2-monad T, the limits that lift to T-algebras with lax morphisms are the *rigged* ones (projections tight, i.e. strict, and jointly detecting tightness). Examples are oplax limits of lax morphisms and comma objects g/f with g strict. Lax limits lift for colax morphisms. Ko, *Limits of (∞,1)-categories with structure and their lax morphisms* (arXiv:2505.15598), is an (∞,1) analogue.
- **Relational parametricity.** For System F, Reynolds' relational interpretation and the graph lemma give naturality along h for every term whose type is positive in X, even when the term uses X with mixed variance internally (Wadler, *Theorems for free!*; Hermida–Reddy–Robinson, *Logical relations and parametricity*, ENTCS 303, 2014). In directed type theories, a polarity discipline is needed for directed naturality (Laretto–Loregian–Veltri, *Di- is for Directed*, POPL 2026; arXiv:2409.10237).
- **Easy cases of the span translation.** Limits, colimits, ⊗ and inverses translate pointwise. The internal homs translate to Reynolds' arrow. For μΔ, ev_{e±} : Mod_Δ(Fun(Λ, 𝒦)) → Mod_Δ(𝒦) has a right adjoint given by right Kan extension (M at r and e±, ⊤ at the other end). This is a model because positive targets preserve ⊤ and limits, so ev_{e±} preserves initial models. When the parameter span of Δ is constant, or has one invertible leg, the apex can be taken to be μΔ at one end, with legs given by the identity and by rec. That rec exists because μΔ is functorial in its parameters along *arbitrary* maps: positivity makes sources covariant and targets contravariant in the parameters.

## 4. Questions

**Q1 (main).** Prove that for **every** finite category K, every term of 𝕋 has an **admissible** K-translation, with invertible comparison cells at every maximal object of K and compatibility with the constant-diagram functor whenever K has an initial object. Equivalently, the syntactic interpretation of 𝕋 in 𝒦 lifts along ev_k for all maximal k, uniformly in K, and is definable inside 𝕋. **Or**: identify a former of 𝕋 for which no admissible K-translation exists for some K, and give the most general corrected statement (for instance, a strengthening of positivity, or one extra rule per former) under which it holds for all K.

For INIT over a parameter K-diagram, the following is known for K = Λ (sketch). The initial span-model has ends μ± and apex the initial model, over the base μ⁻ × μ⁺, of the context whose targets are the apex components of Δ's targets (with Reynolds' arrow for cotensors by parameters). This is shown by pulling a span-model's apex back along the end recursors, and it uses that positive targets preserve pullbacks. Q1 asks for the analogue for every K, where the base is the limit of the components over the arrows leaving each object.

**Q2 (consequence: naturality of definable families, coherently).** Let Δ be positive in X and let `Γ, Δ ⊢ t : W → X` be a term of 𝕋 with X not free in W or Γ. Show that the assignment (A, σ) ↦ t[A, σ] extends to a natural transformation, coherent at all levels, from the constant functor at W to the forgetful functor U : Mod_Δ^{strong} → 𝒦, i.e. a cone over U. Use Q1 for K = Λ at graph spans (X⁻ ← X⁻ → X⁺ given by a strong morphism h) and for K = spines of spans (composable chains of graphs). Conclude that the limit (end) presentation of initial models, with introduction rule `Γ, Δ ⊢ t : W → X ⟹ Γ ⊢ Λ_Δ t : W → μΔ` and witnessing cells, is sound and interderivable with INIT. If Q2 fails at some level, give the obstruction.

**Q3 (directed refinement).** For Gray-lax interpretations of the walking arrow (cylinders with non-invertible cells), give a decidable variance discipline: each former declares each argument covariant, contravariant or tight (its cylinder cells must be invertible), with a fixed orientation. Show that every term passing the discipline has a lax naturality term t↑, built admissibly. Show the discipline is complete in the sense that each excluded case has a countermodel in 𝒦, as (a)–(c) of §3 do. In particular decide: (i) rec_σ along a *lax* model morphism, via initiality into a comma model, in which orientation(s); (ii) the Gray tensor applied to two arguments whose cylinder cells are both non-invertible.

## 5. Fallbacks (only if Q1 is out of reach in full)

- Q1 for K = Λ and finite spines of spans only, which is all Q2 needs.
- Q1 and Q2 with 𝒦 replaced by its (2,1)- or 2-categorical truncation (categories, functors, natural transformations).
- Q1 for the fragment without the internal homs, and separately for the fragment without INIT.


# Researcher Response 1

## Diagram parametricity: a counterexample to the stated model and a corrected formulation

**Source:** diagram-parametricity.md. **Revision:** 2, 14 December 2026.

## Outcome

The interpretation specified in §1 of the source cannot exist. Plain CaTT already derives a coherence whose proposed denotation would be a nonexistent modification between lax transformations. The counterexample uses a finite strict 2-category with four vertices, ten 1-arrows including identities, and one nonidentity 2-arrow.

This is a negative answer to Q1's **combined syntax-and-denotation requirement**, already for the terminal indexing category \(K=1\). It does not assert that CaTT is inconsistent, or that its formal identity translation is unavailable. It identifies a well-typed term that the stated semantic interpretation cannot interpret.

The distinction changes the conclusion of the previous analysis. An unproved compilation of relative INIT is not the remaining obstacle to proving the original theorem: even a successful compilation would leave this earlier counterexample untouched.

The report also gives:

- a proof that, under the usual composition and modification operations, every admitted lax transformation into a strict 2-category would have to be pseudonatural;
- a separate obstruction to treating both directed Gray adjunctions as adjunctions at every level of one outer transformation structure;
- a precise positive replacement using the actual underlying \((\infty,1)\)-category, coherent diagram judgments, and an explicit indexed INIT rule;
- the consequences for Q2, Q3, the arbitrary-span question, and the proposed fallbacks.

The replacement theorem changes the theory explicitly. No claim is made that the original absolute INIT derives the replacement indexed rule.

## Reading the counterexample

In the next sections, juxtaposition \(ba\) means first \(a\), then \(b\). A lax transformation \(\lambda:F\Rightarrow G\) has comparison

\[
G(a)\lambda_x\Rightarrow\lambda_yF(a).
\]

Reversing this convention gives the same obstruction with the directions exchanged. The strict 2-category \(S\) is specified directly; the first counterexample does not require any tensor head.

The CaTT typing rule used below is the full-support coherence rule of Benjamin–Finster–Mimram, §§4.1–4.2 [1]. The finite verifier checks the displayed pasting-context derivation, boundaries and supports, and all finite categorical calculations. It is not a general CaTT kernel.



## The finite obstruction and its sharp boundary

### Statement

There is no interpretation of plain CaTT whose objects include all finite strict 2-categories, whose 1-cells are their usual functors, whose 2-cells are arbitrary lax natural transformations, whose 3-cells are modifications, and whose composition and whiskering terms denote the usual operations. A CaTT coherence already asks for a modification that does not exist.

Consequently the intended model in §1 of `diagram-parametricity.md`, when “(lax) natural transformations” means arbitrary lax transformations, fails before any added former or INIT binder is used. Under that meaning, the semantic requirement in Q1 fails for the one-object category K = 1, at the base coherence former. This does **not** refute the syntactic identity translation after the intended semantics is removed.

### Exact CaTT term

Use the pasting context

\[
\Gamma=(A:\star,\ B:\star,\ f:A\to B,\ g:A\to B,
\ \alpha:f\to g,\ C:\star,\ p:B\to C,\ q:B\to C,
\ \beta:p\to q).
\]

All arrow types have the uniquely determined displayed globular base type. This is the globular sum \(D_2\amalg_{D_0}D_2\). Its pasting-context derivation has dangling variables

\[
A,\ f,\ \alpha,\ g,\ B,\ p,\ \beta,\ q,\ C.
\]

The transitions are, respectively: start; extend by \((B,f)\); extend by \((g,\alpha)\); descend; descend; extend by \((C,p)\); extend by \((q,\beta)\); descend; descend; finish. These are exactly the ps-context rules of Benjamin–Finster–Mimram §4.1.

The notation \(ba\) denotes the chosen binary CaTT 1-composition term. It is introduced on the pasting context

\[
(x:\star,y:\star,a:x\to y,z:\star,b:y\to z)
\]

with result type \(x\to z\). Let

\[
p\alpha:pf\Rightarrow pg,
\quad \beta g:pg\Rightarrow qg,
\quad \beta f:pf\Rightarrow qf,
\quad q\alpha:qf\Rightarrow qg
\]

be the whiskering terms. For instance, \(p\alpha\) is introduced on

\[
(A:\star,B:\star,f:A\to B,g:A\to B,\alpha:f\to g,
C:\star,p:B\to C)
\]

with type \(pf\Rightarrow pg\). The analogous right-whiskering term \(\beta f\) is introduced on

\[
(A:\star,B:\star,f:A\to B,C:\star,p:B\to C,q:B\to C,
\beta:p\to q)
\]

with type \(pf\Rightarrow qf\). All four are obtained from these terms by substitution.

Let \(\tau\cdot\rho\) denote the binary vertical 2-composition term, introduced on

\[
(x:\star,y:\star,r:x\to y,s:x\to y,\rho:r\to s,
t:x\to y,\tau:s\to t)
\]

with type \(r\Rightarrow t\). Define

\[
u=(\beta g)\cdot(p\alpha),
\qquad
v=(q\alpha)\cdot(\beta f).
\]

Both terms have the **same syntactic type**

\[
D=(pf\to_{A\to C}qg).
\]

Their support is full:

\[
\operatorname{Var}(u:D)=\operatorname{Var}(v:D)
=\{A,B,C,f,g,p,q,\alpha,\beta\}.
\]

For example, \(p\alpha\) uses \(A,B,C,f,g,\alpha,p\), while \(\beta g\) uses \(A,B,C,g,p,q,\beta\); vertical composition uses their union. Therefore the full-support CaTT coherence rule gives

\[
\Gamma\vdash
\theta=\operatorname{coh}_{\Gamma,u\to_D v}[\operatorname{id}_\Gamma]
:u\Rightarrow v.
\]

The same rule also gives a reverse coherence. No theorem about invertibility of coherences is needed below: the displayed forward cell alone is impossible in the proposed interpretation.

### Finite semantic substitution

Fix the convention that a lax transformation \(\lambda:F\Rightarrow G\) has naturality cell

\[
G(a)\lambda_x\Rightarrow\lambda_yF(a)
\]

for every \(a:x\to y\). Reversing this convention reverses the counterexample's square; it does not remove the obstruction.

Let \(I=[1]\). Let \(S\) be the finite strict 2-category with four objects \(s_{00},s_{10},s_{01},s_{11}\), four generating 1-arrows

\[
a_0:s_{00}\to s_{10},\quad a_1:s_{01}\to s_{11},\quad
b_0:s_{00}\to s_{01},\quad b_1:s_{10}\to s_{11},
\]

and one nonidentity 2-arrow

\[
\chi:P=b_1a_0\Rightarrow Q=a_1b_0.
\]

There are no other nonidentity 2-arrows. Thus \(S(s_{00},s_{11})\) is the category with two distinct objects \(P,Q\) and precisely one nonidentity arrow \(P\to Q\). All other hom categories are empty or terminal. This is a complete specification: identities and path concatenation determine composition. In particular no nonidentity whiskering of \(\chi\) is possible because no nonidentity arrow enters \(s_{00}\) or leaves \(s_{11}\).

Instantiate \(\Gamma\) as follows.

| Variable | Value |
|---|---|
| \(A\) | Terminal strict 2-category \(1\) |
| \(B\) | \(I\) |
| \(C\) | \(S\) |
| \(f,g:1\to I\) | Select 0 and 1, respectively |
| \(\alpha:f\Rightarrow g\) | The arrow \(0\to1\) |
| \(p:I\to S\) | Left vertical edge \(b_0\) |
| \(q:I\to S\) | Right vertical edge \(b_1\) |
| \(\beta:p\Rightarrow q\) | Components \(\beta_0=a_0\), \(\beta_1=a_1\); naturality cell \(\chi\) |

The only nontrivial naturality condition for \(\beta\) asks for

\[
q(0\to1)\beta_0=b_1a_0=P
\Rightarrow
\beta_1p(0\to1)=a_1b_0=Q,
\]

and \(\chi\) supplies it. Thus every variable of \(\Gamma\) has a valid assigned cell.

Under the ordinary composition and whiskering operations,

\[
p\alpha=b_0,\quad\beta g=a_1,\quad
\beta f=a_0,\quad q\alpha=b_1,
\]

so

\[
\llbracket u\rrbracket=Q,
\qquad \llbracket v\rrbracket=P.
\]

A modification between transformations with domain the terminal 2-category is precisely a 2-arrow between their sole components. Therefore \(\llbracket\theta\rrbracket\) would be a 2-arrow \(Q\Rightarrow P\) in \(S\). No such arrow exists. This proves the statement.

### Sharp necessity in the strict 2-category setting

The preceding pointwise argument proves that the two paths must be isomorphic. On its own, it does not show that the **designated** naturality 2-arrow of an arbitrary lax transformation is invertible: there could be an unrelated isomorphism between the same paths. The following strengthened argument removes that gap.

**Theorem.** Suppose an interpretation of CaTT has the following properties at dimensions 0 through 4:

- its objects include the strict 2-categories under consideration and the walking arrow \(I\);
- its 1-cells include all strict 2-functors between them;
- its selected 2-cells are normal lax transformations, closed under ordinary precomposition, postcomposition, and vertical composition;
- those 2-cells include the strict natural transformation \(\lambda:c_0\Rightarrow\operatorname{id}_I\), where \(c_0\) is constant at 0;
- its 3-cells are ordinary modifications, its 4-cells between modifications for strict 2-category targets are identities, and its composition/whiskering operations are the ordinary ones.

Then every selected lax transformation between strict 2-functors is pseudonatural: every designated naturality 2-arrow is invertible.

**Proof.** Let \(\beta:F\Rightarrow G\), with \(F,G:B\to C\), be selected, and let \(a:x\to y\) be any 1-arrow of \(B\). Regard \(a\) as a strict functor \(a:I\to B\). Precompose \(\beta\) with \(a\), obtaining a selected lax transformation

\[
\bar\beta:p=Fa\Rightarrow q=Ga.
\]

Instantiate the same CaTT context \(\Gamma\) with

\[
A=B=I,\quad f=c_0,\quad g=\operatorname{id}_I,
\quad\alpha=\lambda,\quad p=Fa,\quad q=Ga,
\quad\beta=\bar\beta.
\]

Here \(\lambda_0=\operatorname{id}_0\), \(\lambda_1=(0\to1)\), and its naturality square is an identity. The terms \(u,v\) denote the following lax transformations \(U,V:p c_0\Rightarrow q\):

| Datum | \(U=(\bar\beta g)\cdot(p\lambda)\) | \(V=(q\lambda)\cdot(\bar\beta c_0)\) |
|---|---|---|
| Component at 0 | \(\beta_x\) | \(\beta_x\) |
| Component at 1 | \(\beta_yF(a)\) | \(G(a)\beta_x\) |
| Naturality at \(0\to1\) | \(\beta_a:G(a)\beta_x\Rightarrow\beta_yF(a)\) | Identity of \(G(a)\beta_x\) |

The CaTT coherence \(\theta:u\Rightarrow v\) is invertible in this interpretation. Explicitly, form the reverse full-support coherence \(\bar\theta:v\Rightarrow u\). The terms \(\bar\theta\cdot\theta\) and \(\operatorname{id}_u\) have the same type and full support in \(\Gamma\), so the full-support rule gives a 4-cell between them. It similarly gives a 4-cell between \(\theta\cdot\bar\theta\) and \(\operatorname{id}_v\). Since those 4-cells interpret as identities, the modifications denoted by \(\theta\) and \(\bar\theta\) are two-sided inverses.

Let \(\tau:U\Rightarrow V\) be the invertible modification denoted by \(\theta\). Its components \(\tau_0,\tau_1\) are invertible 2-arrows in \(C\). Its modification equation for the interval arrow is

\[
\tau_1\cdot\beta_a=G(a)\,\tau_0.
\]

The right side is the whiskering of an invertible 2-arrow. Hence

\[
\beta_a=\tau_1^{-1}\cdot\bigl(G(a)\,\tau_0\bigr)
\]

is invertible. Since \(a\) was arbitrary, \(\beta\) is pseudonatural. \(\square\)

This necessity proof does not identify a chosen CaTT coherence with the canonical lax interchanger. It uses only the modification equation and the inverse supplied by higher CaTT coherences.

### Strong transformations do not repair both enriched Gray adjunctions

Restricting the outer 2-cells to pseudonatural transformations removes the base obstruction in the previous sections. At the level of strict 2-categories, strict 2-functors, pseudonatural transformations, and modifications, the usual interchange 3-cell is invertible. This observation is not a proof of all higher CaTT semantics or of the additional heads in the note.

In particular, the **directed** Gray tensor with \(I\otimes I=S\) still cannot be a functor on all such outer strong transformations. Let \(f_0,f_1:1\to I\) select 0 and 1, and let \(\alpha:f_0\Rightarrow f_1\) be the interval arrow. This transformation is pseudonatural, since its domain has no nonidentity arrows.

Tensoring its functors on the right by \(I\) gives the vertical embeddings

\[
f_0\otimes I=V_0=p,\qquad f_1\otimes I=V_1=q.
\]

The only possible components of a transformation \(V_0\Rightarrow V_1\) are \(a_0,a_1\). Its only possible naturality 2-arrow is \(\chi:P\Rightarrow Q\), which is not invertible. Thus there is a lax transformation and no pseudonatural one.

Tensoring on the left instead gives the horizontal embeddings

\[
I\otimes f_0=L_0,\qquad I\otimes f_1=L_1.
\]

Their possible components are forced to be \(b_0,b_1\). A lax transformation \(L_0\Rightarrow L_1\), in the convention fixed above, would require \(Q\Rightarrow P\), which is absent. An oplax transformation exists, but it is not strong.

Consequently:

- With all outer lax transformations admitted, one tensor variable has the lax direction and the other has the oplax direction. The two Gray adjunctions cannot both be enriched using the same outer lax orientation.
- With outer pseudonatural transformations admitted, neither fixed-variable directed Gray tensor in this example maps every strong transformation to a strong transformation.
- Both Gray adjunctions remain valid as adjunctions of underlying \((\infty,1)\)-categories. This assertion supplies no action on arbitrary noninvertible outer higher transformations.

To retain CaTT for Q1/Q2, a corrected theory must specify a sound ordinary higher-category model and separately verify every extra head at the claimed enrichment level. Choosing ordinary strong higher transformations addresses the base interchange issue; it does not verify the directed Gray heads. To retain arbitrary lax transformations for Q3, an oriented or Gray-enriched ambient theory must retain the distinction between its lax and oplax directions. These are distinct corrections. The finite obstruction alone does not prove an all-K admissibility theorem; the explicit indexed replacement below supplies a separate positive theorem under its stated changes.



## Consequences for the original questions

### Q1: an explicit former fails, and additive repairs cannot fix it

The failing former is the base coherence

\[
\operatorname{coh}_{\Gamma,u\Rightarrow v}[\operatorname{id}_\Gamma].
\]

For \(K=1\), the requested denotation in \(\operatorname{Fun}(1,\mathcal K)\) is the impossible denotation in \(\mathcal K\). The unique vertex is maximal and initial, so endpoint comparison and identity extension do not avoid the counterexample.

There is also a general obstruction to the suggested additive repairs. Let \(\mathbb T'\) extend CaTT and retain its existing judgments and their proposed denotations. The context \(\Gamma\), the term \(\theta\), and the displayed substitution remain valid. An interpretation of \(\mathbb T'\) would restrict to an interpretation of those CaTT judgments, giving the same missing \(Q\Rightarrow P\). Therefore:

\[
\boxed{\text{No extension retaining CaTT and this lax interpretation repairs Q1.}}
\]

This includes adding relative INIT, adding indexed initial models, strengthening positivity, or changing only the extra formers' variance rules. It also includes deleting INIT or the internal homs while retaining the stated base interpretation.

The obstruction persists for spans and finite spines: take the constant diagram of the displayed assignments and identity transition data. At a maximal vertex the required term would again denote the impossible coherence. The fallback to ordinary categories and natural transformations is different: \(S\) has a nonidentity 2-arrow, so that fallback removes this particular example. A theorem about that changed semantics needs its own stated rules.

### The general foundational correction

The two coherent choices are:

1. Keep ordinary higher-category coherence and restrict the higher transformations appropriately. For the strict 2-category test above, the necessity theorem forces pseudonaturality under its explicit closure assumptions. The directed Gray heads must still be checked separately.
2. Keep arbitrary lax transformations and use an oriented or Gray-enriched foundation with directed interchange. One must then replace the CaTT rule that generates the prohibited reverse interchange.

There is an exact general criterion for the second choice to reduce to the first. Gepner–Heine, Theorem 4.2.7 [2], characterize the ordinary higher categories among oriented categories by coherent factorization of the composition maps

\[
D^n\boxtimes D^m\longrightarrow
\operatorname{Mor}(Y,Z)\boxtimes\operatorname{Mor}(X,Y)
\longrightarrow\operatorname{Mor}(X,Z)
\]

through \(D^n\times D^m\), for all globes and all composable triples. Their term “strict interchange” refers to this factorization; it does not mean adding definitional equality to CaTT.

This is a criterion for the foundation. It does not, by itself, prove syntactic definability of limits, closed structure, or INIT.

### Q2: the conditional naturality argument and its exact scope

The original semantic package cannot support the requested theorem, for the reason already proved. There is nevertheless a complete naturality argument after a sound diagram interpretation has been supplied, including in the explicitly revised theory below.

Require that \(W\) be defined in the parameter context \(\Gamma\), so that it is constant as the entire model varies. Merely excluding the distinguished name \(X\) is insufficient if \(W\) depends on some other varying declaration of \(\Delta\).

Let \(I=(\mu\Delta,\eta)\) be initial among strong models and put

\[
f=t[I]:W\to UI.
\]

For each model \(A\), graph parametricity for its recursor gives an invertible comparison

\[
\alpha_A:r_Af\simeq t_A.
\]

For a strong model morphism \(h:A\to B\), initiality gives the coherent comparison

\[
\varepsilon_h:hr_A\simeq r_B.
\]

Define the naturality cell as the composite

\[
ht_A
\xRightarrow{\,h\alpha_A^{-1}\,}
hr_Af
\xRightarrow{\,\varepsilon_h f\,}
r_Bf
\xRightarrow{\,\alpha_B\,}
t_B.
\tag{N}
\]

The initial-model mapping spaces are contractible. They therefore supply a coherent choice of the recursors and all their comparisons; whiskering this coherent family with \(f\) gives a cone. Transporting it through the \(\alpha_A\) gives (N) and its higher coherences. This is an existence proof of a coherent extension; it does not identify arbitrary, independently chosen spine witnesses with one another.

In the revised \((\infty,1)\)-categorical setting, this is equivalently the natural equivalence

\[
\operatorname{Map}(W,UI)
\simeq
\operatorname{Nat}(cW,U).
\tag{E}
\]

Indeed, restriction of a cone to the initial vertex \(I\) is one direction, while composition with the contractibly chosen maps \(I\to A\) gives its inverse. These constructions respect all simplices of the mapping spaces.

The introduction rule is the term

\[
\Lambda_\Delta t=t[\mu\Delta,\eta].
\]

Its comparison with \(t_A\) is \(\alpha_A\), and its comparison at the generic model uses \(r_I\simeq\operatorname{id}_I\). Conversely, a coherent universal cone with the full universal property (E), and whose induced structure is created by the forgetful functor, yields an initial model. Introduction and factorization alone do not suffice: a two-element pointed set admits a constant pointed map to every pointed set but has two pointed endomorphisms and is not initial.

The “end over all models” is an external, possibly large universal property. It is not an application of the source's finite-limit head. No universe of models has been constructed.

### Q3(i): neither recursor orientation is uniform for the declared sources

This separate counterexample remains meaningful when the required lax comparisons are considered individually in an oriented setting.

Fix the square \(S=I\boxtimes I\) and the lax convention above. Let \(L_0,L_1:I\to S\) be the two horizontal embeddings. A lax transformation \(L_0\Rightarrow L_1\) would require \(Q\Rightarrow P\); hence none exists.

Consider the permitted positive signature

\[
\Delta(I)=(X,\ p:1\to X,\ m:I\boxtimes X\to X).
\]

Put \(C=I\amalg S\). Define \(m:I\boxtimes C\to C\) to be the inclusion of \(S\) on the \(I\boxtimes I\) summand and constant at \(s_{11}\) on the \(I\boxtimes S\) summand. Let \(p_0,p_1\) choose 0 and 1 in the \(I\) summand, and set

\[
A=(C,p_1,m),\qquad B=(C,p_0,m).
\]

The identity functor \(h:C\to C\) has generator-wise lax model data \(p_B\Rightarrow hp_A\), given by \(0\to1\), and the identity operation comparison. There are no equations on this signature.

For any generic model with the source's strong recursor preservation laws, put

\[
j=m_\mu(1_I\boxtimes p_\mu):I\to\mu.
\]

The preservation laws give

\[
r_Aj\simeq L_1,\quad r_Bj\simeq L_0,\qquad
r_Ap_\mu\simeq p_1,\quad r_Bp_\mu\simeq p_0.
\]

Thus \(r_B\Rightarrow hr_A\) would restrict along \(j\) to the nonexistent \(L_0\Rightarrow L_1\). The reverse \(hr_A\Rightarrow r_B\) would restrict along \(p_\mu\) to the nonexistent arrow \(1\to0\). The target has no nonidentity equivalences that could change either conclusion.

For the opposite convention on lax squares, take \(m:X\boxtimes I\to X\), set \(A=(C,p_0,m)\), \(B=(C,p_1,m)\), and define \(m\) by the same inclusion and constant maps on the corresponding right-tensor summands. The comparison \(hp_A\Rightarrow p_B\) is \(0\to1\). Restriction along \(m_\mu(p_\mu\boxtimes1_I)\) gives the vertical embeddings, whose comparison in that convention again requires \(Q\Rightarrow P\); the reverse comparison fails at the selected point.

This is a concrete reason the suggested comma argument needs a further hypothesis. If the correctly oriented comma construction actually lifts to the algebra category with strong projections, initiality supplies the comparison. For a strict 2-monad and lax comparison \(bT(h)\Rightarrow ha\), the comma \((\operatorname{id}_B\downarrow h)\) supplies \(r_B\Rightarrow hr_A\). A colax comparison uses \((h\downarrow\operatorname{id}_B)\) and supplies \(hr_A\Rightarrow r_B\). The algebra operation is obtained by pasting the universal comma cell with the specified algebra comparison; the algebra and morphism axioms give its unit and multiplication axioms. Accessibility of the underlying source functor does not supply this lifting. See Lack–Shulman [4] for the relevant enhanced-category lifting conditions.

### Q3(ii): the tensor question has different answers at different dimensions

For functors \(u:A_0\to A_1\), \(v:B_0\to B_1\), the underlying tensor bifunctor supplies \(u\boxtimes v\); neither functor must be invertible.

The same assertion for two arbitrary noninvertible higher comparisons is false. Take

\[
f_\epsilon:I\to I\times I,\quad f_\epsilon(i)=(i,\epsilon),
\qquad
g_\epsilon:1\to I,\quad g_\epsilon(*)=\epsilon.
\]

Both \(f_0\Rightarrow f_1\) and \(g_0\Rightarrow g_1\) are noninvertible natural transformations. A lax comparison

\[
f_0\boxtimes g_0\Rightarrow f_1\boxtimes g_1
\]

would, after postcomposition with \(\pi_1\boxtimes1_I\), give the impossible \(L_0\Rightarrow L_1\).

For the convention identifying lax transformations with maps \(I\boxtimes A\to B\), right tensoring is supported by associativity. Left tensoring requires passing the interval past the left tensor factor, which is exactly where the wrong-way interchange can be missing. Opposite conventions exchange these roles.

### Two readings of the requested three-label completeness

Variance labels can express sufficient uniform rules. They cannot establish the requested combination of unrestricted CaTT semantics and all-dimensional Gray behavior, which has already been refuted.

There is also a distinction between completeness for a primitive schema and completeness for each individual term. A contravariant argument to a general internal hom has counterexamples: \([0,0]=1\) and \([1,0]=0\). But \([A,1]\) is terminal for every \(A\), so its value always admits the forward comparison. A syntax-only rejection based solely on that slot's contravariant label cannot provide a countermodel for this specialized term. Thus the stronger reading that every excluded term has a countermodel is false. On the schema-level reading, this specialization is not a counterexample to completeness: the general slot still has its countermodel. Neither reading repairs the earlier failure of the proposed ambient interpretation.

## The arbitrary-span INIT question

Three claims must be separated: membership in the written INIT grammar, semantic existence, and definability by a different term.

For the signature \(\Delta_A=(X,s:[A,X]\to X)\), fix endpoint algebras \((L_-,\alpha_-)\), \((L_+,\alpha_+)\). Write

\[
B=L_-\times L_+,\quad
E=[A_-,L_-]\times[A_+,L_+],\quad D=[A_r,B].
\]

The parameter legs induce \(d:E\to D\); the endpoint operations induce \(\alpha:E\to B\). For \(p:X\to B\), the required apex operation is an algebra for

\[
H(X,p)=
\left(
[A_r,X]\times_D E
\longrightarrow E\xrightarrow{\alpha}B
\right)
\quad\text{on }\mathcal C/B.
\tag{R}
\]

The pullback is formed using \([A_r,p]\) and \(d\). Its algebra map is a map over \(B\), so its two projection equations are precisely the required compatibility with the endpoint operations.

In a presentable underlying category, H is accessible: it is the composite of the fixed-domain closed-hom functor between the relevant slices, pullback along d, and postcomposition with \(\alpha\). Its algebra category is therefore accessible and has limits created by its forgetful functor, so it has an initial algebra by the same model-existence proof used below.

If the endpoint algebras are initial, the initial H-algebra gives the initial full span algebra. To see this, for any target span Y let \(e_\pm:L_\pm\to Y_\pm\) be its endpoint recursors and form

\[
Z=Y_r\times_{Y_-\times Y_+}B.
\]

The target span operation and the strong preservation equations for \(e_\pm\) induce an H-algebra on Z: its two maps to \(Y_r\) and B agree after mapping to \(Y_-\times Y_+\). An initial H-algebra has a contractible space of algebra maps to Z. Projection to \(Y_r\) gives precisely the compatible apex map. The endpoint-recursion spaces are contractible too, so the full span-algebra mapping space is contractible. This proves semantic initiality without claiming an absolute syntactic compiler.

As a direct application of the source's grammar, (R) is **not** an instance of the listed absolute INIT: it introduces the declaration \(p:X\to B\) with a fixed, generally nonterminal target \(B\). A constant functor at such a \(B\) does not preserve the terminal limit. The source's target condition therefore does not license that declaration.

That syntactic observation does **not** prove that no different absolute term could denote the same initial algebra. The next section gives an explicit example where a different term does so.

The original parameter-covariance assertion is independently false in sets. For \(A=0\), \([A,X]=1\), so the initial algebra is a singleton. For \(A=1\), \([A,X]=X\), so the initial algebra is empty. The parameter map \(0\to1\) cannot induce a map from the former initial algebra to the latter.

For the span \(A=(0\leftarrow0\to1)\), the initial algebra diagram is

\[
1\longleftarrow0\longrightarrow0.
\]

The apex cannot be the initial algebra of its isolated apex parameter, which would be \(1\). This refutes the one-invertible-leg shortcut and the assertion that a diagram model with a nonpointwise internal hom is simply a diagram of the corresponding local algebras.



## A complete absolute INIT construction in the cartesian case

The following result completely solves the fixed-arity cartesian case. It also explains why the parameter-span counterexample cannot prove that relative INIT is necessary. The cartesian hypothesis is explicit throughout.

### 1. The test signature has an explicit absolute solution

Let `C` be a cartesian closed category with an initial object `0`. Finite limits beyond the cartesian structure are not needed for the following theorem. Write `X^A` for the cartesian exponential.

**Theorem.** For every `A`, the initial algebra for `F_A(X)=X^A` is

\[
N_A=0^A.
\]

Its algebra map is

\[
\delta_A:(0^A)^A\cong0^{A\times A}
   \xrightarrow{\Delta_A^*}0^A,
\]

where `Δ_A:A→A×A` is the cartesian diagonal.

#### Proof that the initial object is strict

For each `Z`, the functor `Z×(-)` is left adjoint to `(-)^Z`, so `Z×0` is initial. Given `f:Z→0`, the maps

\[
Z\xrightarrow{(1_Z,f)}Z\times0\xrightarrow{\pi_Z}Z
\]

have composite `1_Z`. Thus `Z` is a retract of an initial object and is initial. In particular, there is at most one map from any object to `0`.

#### Proof of the algebra theorem

1. `N_A` is subterminal: maps `Z→N_A` correspond to maps `Z×A→0`, of which there is at most one.
2. Evaluation gives `A×N_A→0`, so strictness makes `A×N_A` initial.
3. The map `δ_A` has a map in the other direction, obtained by precomposition with either projection `A×A→A`. Both its source and target are subterminal, so these maps are inverse. Hence `δ_A` is an isomorphism and `A×N_A^A` is initial.
4. Let `s:X^A→X` be any algebra. Let

   \[
   j_X:N_A\longrightarrow X^A
   \]

   be the transpose of the unique map `A×N_A→X`. Set

   \[
   h_X=s\,j_X:N_A\longrightarrow X.
   \]

   There is exactly one map `N_A^A→X^A`, since such maps correspond to maps `A×N_A^A→X` and the latter domain is initial. Therefore `j_Xδ_A=h_X^A`, and

   \[
   h_X\delta_A=sj_X\delta_A=sh_X^A.
   \]

   Thus `h_X` is an algebra morphism.
5. If `k:N_A→X` is any algebra morphism, its equation is `kδ_A=sk^A`. The same uniqueness gives `k^A=j_Xδ_A`, so `kδ_A=h_Xδ_A`. Since `δ_A` is invertible, `k=h_X`.

This proves initiality and gives its recursor explicitly. Every construction uses only the initial-object, cartesian-product, and cartesian-exponential universal properties. In particular, this is a finite term construction and does not assume relative INIT.

#### The cartesian `(∞,1)` version

The same argument works in a cartesian closed `(∞,1)`-category with an initial object. Replace “at most one” by “empty or contractible,” “isomorphism” by “equivalence,” and “unique” by “contractible space of choices.” The graph-retraction argument still proves strictness of `0`.

For completeness, the algebra mapping-space argument has no missing coherence step. The mapping space from `(N_A,δ_A)` to `(X,s)` is the homotopy equalizer of

\[
\operatorname{Map}(N_A,X)
\rightrightarrows
\operatorname{Map}(N_A^A,X).
\]

The first map is precomposition with the equivalence `δ_A`. The second factors through the contractible space

\[
\operatorname{Map}(N_A^A,X^A)
\simeq\operatorname{Map}(A\times N_A^A,X)
\simeq\operatorname{Map}(0,X).
\]

Consequently the homotopy equalizer is contractible. This proves initiality with all mapping-space coherences for this one-operation signature.

This statement concerns cartesian enrichment or the underlying `(∞,1)`-category. It does not identify such initiality with initiality for arbitrary noninvertible lax higher transformations.

### 2. Consequences for diagram translations of this signature

Assume additionally that `C` has finite coproducts. Let `K` be finite and let `A:K→C` be a parameter diagram. Whenever `C^K` has the cartesian closed structure in question, the preceding theorem applies in `C^K` itself:

\[
\mu\bigl(X,[A,X]\to X\bigr)
\simeq[A,0]_{C^K}.
\]

Here `0` is the constant initial diagram. Therefore this INIT can be eliminated before doing the ordinary internal-hom translation. Its generic algebra and recursor are exactly the finite terms of Section 1, interpreted in the diagram category.

There is an especially direct formula. Put

\[
\operatorname{Reach}(k)=\{j\mid K(k,j)\ne\varnothing\}.
\]

Then

\[
[A,0]_{C^K}(k)
\simeq\prod_{j\in\operatorname{Reach}(k)}0^{A_j}.
\tag{1}
\]

The transition for `k→l` is the projection induced by `Reach(l)⊆Reach(k)`.

To prove (1), a map `Z→[A,0](k)` is a natural transformation from `K(k,-)·Z×A` to `0`. Such a transformation exists precisely when a map `Z×A_j→0` exists for every `j` reachable from `k`. Every such map, every naturality constraint, and every higher coherence has a contractible space of choices, because `0` is subterminal. The same condition is represented by the finite product in (1). This argument also applies to homotopy coherent parameter diagrams: it does not require replacing their higher coherence data by a finite list of arbitrary equations.

At a maximal vertex, `Reach(k)={k}`, so evaluation gives `0^{A_k}`, exactly the ordinary initial algebra. For a constant parameter diagram, the finite product consists of a nonempty number of copies of the same subterminal object, because `k` is reachable from itself. The diagonal from that subterminal object is an equivalence. Thus this particular INIT has identity extension for every finite `K`, without an initial-object hypothesis on `K`.

#### Spans

For `K=(e^-←r→e^+)`, put

\[
L_-=0^{A_-},\qquad L_+=0^{A_+}.
\]

The initial span is

\[
L_-\longleftarrow L_-\times L_+\longrightarrow L_+.
\tag{2}
\]

Formula (1) initially gives `0^{A_r}×L_-×L_+` at the apex. Precomposition with either parameter leg gives `L_-→0^{A_r}` or `L_+→0^{A_r}`, so the extra subterminal factor is redundant. Alternatively, the Reynolds-arrow formula at target `0` reduces directly to `L_-×L_+`.

For the parameter span `∅←∅→1` in sets, (2) is `1←∅→∅`. This still disproves the earlier parameter-covariance and graph-apex claims. It is not an example requiring a relative INIT compiler: in the cartesian fragment, its entire initial model and recursor are explicitly definable without INIT.

#### Scope restriction

The proof uses the cartesian diagonal `A→A×A`. A Gray tensor does not provide a diagonal `A→A⊗A` from the listed biclosed universal properties. Therefore the theorem is not a proof for an arbitrary directed Gray internal hom. It also does not cover arbitrary positive contexts with additional constructors, equations, dependent targets, or noncartesian source operations.

### 3. The fixed-arity relative functor also has an absolute solution

Assume additionally that `C` has pullbacks. The same calculation eliminates a larger relative example. Let `A,B,E` be arbitrary, with maps `d:E→B^A` and `α:E→B`. Define

\[
H(X\xrightarrow p B)
=\left(E\times_{B^A}X^A\xrightarrow{\alpha\pi_E}B\right).
\]

**Theorem.** Its initial algebra in `C/B` has carrier

\[
Q=E\times N_A=E\times0^A,
\qquad p_Q=\alpha\pi_E.
\tag{3}
\]

This has a complete finite-term proof. For every `Z→B`, there is a canonical map `j_Z:Q→H(Z)` over `B`: its `E` coordinate is the projection, and its `A`-tuple is the transpose of the unique map `A×Q→Z`. The pullback compatibility follows because `A×Q` is initial, so its two maps to `B` agree. This definition is natural in maps over `B`.

The map `j_Q:Q→H(Q)` is invertible. Define its inverse using the projection `H(Q)→E` and the composite

\[
H(Q)\longrightarrow Q^A\longrightarrow N_A^A
\xrightarrow{\delta_A}N_A.
\]

The composite `Q→H(Q)→Q` is the identity: its `E` coordinate is the identity, and its `N_A` coordinate is unique. The other composite is the identity as well. Its `E` coordinate is the identity, and its tuple coordinate is unique because `H(Q)` maps to `N_A`, making `A×H(Q)` initial.

Use `j_Q^{-1}` as the algebra structure. For a target algebra `z:H(Z)→Z`, set `rec_z=zj_Z`. Naturality of `j` proves the algebra equation. If `g:Q→Z` is any algebra morphism, its equation and the invertibility of `j_Q` give

\[
g=z\,H(g)\,j_Q=zj_Z=\operatorname{rec}_z.
\]

The proof also gives contractible mapping spaces in the cartesian `(∞,1)` setting. Thus neither this relative fixed-arity functor nor the one-operation span example is a necessity witness for a relative INIT rule in the cartesian fragment.



## A complete indexed correction of the all-K theorem

This is an explicit stronger, restricted theory. It is not a proof that the original unindexed INIT binder eliminates diagram initial models, and it is not claimed to be a weakest correction.

### 1. Ambient category and added syntax

Let \(\mathcal C\) be a presentable **(∞,1)-category** with a monoidal product \(\otimes\) preserving small colimits in each variable. Write

\[
\operatorname{Map}(Z\otimes A,B)\simeq
\operatorname{Map}(Z,[A,B]_r),
\qquad
\operatorname{Map}(A\otimes Z,B)\simeq
\operatorname{Map}(Z,[A,B]_\ell)
\]

for its two closed adjunctions. Every mapping object in these displayed adjunctions is a mapping **space** of the ambient (∞,1)-category. Noninvertible transformations may still be arrows internal to an object such as \([A,B]_r\); they are not arbitrary outer 2-cells of \(\mathcal C\).

The underlying presentable (∞,1)-category of higher categories with its directed Gray tensor is an intended example. Gepner–Heine, §3.1, states presentable monoidality and the two underlying closed adjunctions. No claim of enrichment in arbitrary outer lax transformations is made here.

For every finite ordinary category \(K\), introduce a coherent diagram judgment mode, interpreted in

\[
\mathcal C_K=\operatorname{Fun}(N(K),\mathcal C).
\]

Here a diagram includes the entire homotopy-coherent functor on the nerve. Its presentation is a new judgment mode; it is not asserted to be a finite globular context formed from one copy per object and one square per arrow.

The corrected language has the following specified operations in each mode.

1. The base composition and coherence syntax, interpreted in the (∞,1)-category \(\mathcal C_K\).
2. Ordinary homotopy limits and colimits indexed by every finite ordinary category, with their mapping-space universal properties. A finite indexing category may have an infinite nerve. These are category-indexed coherent limit heads, not just finite globular arities.
3. Pointwise tensor and the two closed homs constructed in §2 below, together with their mapping-space units, counits, and universal-property fillers.
4. Inverses and their witnesses for equivalences.
5. An **indexed INIT** binder \(\operatorname{INIT}_{K,\Sigma}\) for the admitted signatures of §3. It gives an initial \(\Sigma\)-model in \(\mathcal C_K\), its generic structure, recursion to every \(\Sigma\)-model, and the contractibility witnesses for the space of such maps.

The limit clause is restricted to ordinary conical homotopy limits. It does not preserve the original interpretation of an unmarked cone edge as an arbitrary noninvertible outer 2-cell. Genuine internal lax weighted limits would require a separately specified additional rule and soundness proof.

The indexed INIT binder is the explicit new rule that replaces the unproved elimination of relative or diagram initiality. Its soundness is proved below rather than assumed as a property of an unspecified model category.

### 2. Closed structure in a diagram mode

Limits, colimits, and tensor in \(\mathcal C_K\) are pointwise. For \(A,B\in\mathcal C_K\), define

\[
H_k=\lim_{(\alpha:k\to i)\to(\beta:k\to j)\;\in\;\operatorname{Tw}(k/K)}
[A_i,B_j]_r.
\tag{2.1}
\]

An object of the indexing category is an arrow of the coslice \(k/K\): it consists of \(\alpha:k\to i\), \(\beta:k\to j\), and \(u:i\to j\) with \(u\alpha=\beta\). The twisted-arrow variance uses the source contravariantly and the target covariantly. The diagram in (2.1) applies these variances to the first and second arguments of the closed hom.

For \(k\to k'\), precomposition gives \(k'/K\to k/K\); restriction of the limit gives \(H_k\to H_{k'}\). This makes \(H\) a coherent K-diagram.

**Proof of the adjunction.** The category \(\mathcal C_K\) is presentable and \((- )\otimes A\) preserves small colimits, so it has a right adjoint \(\mathcal H_A\). The left adjoint to evaluation at \(k\) sends \(Z\in\mathcal C\) to

\[
(L_k Z)_j=\coprod_{\alpha:k\to j} Z.
\]

The two adjunctions give

\[
\operatorname{Map}_{\mathcal C}(Z,(\mathcal H_A B)_k)
\simeq
\operatorname{Map}_{\mathcal C_K}((L_kZ)\otimes A,B).
\]

Since tensor preserves coproducts, maps of diagrams \((L_kZ)\otimes A\to B\) identify with natural transformations on \(k/K\) from \(cZ\otimes A|_{k/K}\) to \(B|_{k/K}\). Their mapping space is the end

\[
\lim_{\operatorname{Tw}(k/K)}
\operatorname{Map}_{\mathcal C}(Z\otimes A_i,B_j)
\simeq
\operatorname{Map}_{\mathcal C}(Z,H_k).
\]

Yoneda identifies \((\mathcal H_A B)_k\) with \(H_k\), naturally in k and B. Thus (2.1), with its restriction maps, computes the already existing right adjoint. Replacing \([A_i,B_j]_r\) by \([A_i,B_j]_\ell\) gives the right adjoint of \(A\otimes(-)\). Because K is finite, each \(\operatorname{Tw}(k/K)\) is a finite ordinary category, so (2.1) uses one of the declared coherent limit heads.

If \(k\) is maximal in the strict sense that no nonidentity arrow leaves it, then \(k/K=1\). Therefore evaluation preserves both homs at \(k\).

The constant functor \(c:\mathcal C\to\mathcal C_K\) preserves both homs for **every** K. For example,

\[
\begin{aligned}
\operatorname{Map}_{\mathcal C_K}(Z,c[A,B]_r)
&\simeq\operatorname{Map}_{\mathcal C}(\operatorname{colim}_K Z,[A,B]_r)\\
&\simeq\operatorname{Map}_{\mathcal C}((\operatorname{colim}_K Z)\otimes A,B)\\
&\simeq\operatorname{Map}_{\mathcal C}(\operatorname{colim}_K(Z\otimes cA),B)\\
&\simeq\operatorname{Map}_{\mathcal C_K}(Z\otimes cA,cB).
\end{aligned}
\]

The other hom is identical with the tensor factors exchanged. No initial object of K is needed.

### 3. A concrete class of admissible signatures

Fix all external parameters before applying this definition. In a mode K they are fixed objects or diagrams of \(\mathcal C_K\). They need not be constant and their transition maps need not be invertible.

A finite recursive cell signature is specified by the following construction. Put \(\mathcal M_0=\mathcal C_K\), with distinguished underlying sort X. At each stage, \(\mathcal M_j\) is the category of structures declared so far. Choose accessible functors

\[
S_j,T_j:\mathcal M_j\to\mathcal C_K,
\]

with \(T_j\) preserving **all small limits**. There are two allowed kinds of extension.

#### 3.1 An operation extension

Adjoin a chosen arrow

\[
\sigma_j:S_j(M)\longrightarrow T_j(M).
\]

The new category of models is the pullback

\[
\mathcal M_{j+1}
=\mathcal M_j\times_{\mathcal C_K\times\mathcal C_K}
\operatorname{Fun}([1],\mathcal C_K),
\tag{3.1}
\]

where the first functor is \((S_j,T_j)\) and the second evaluates endpoints. Its arrows are underlying model morphisms with the coherent commuting square for the new operation. The square is an equivalence between maps in an ambient mapping space; this is the strong model-morphism convention.

#### 3.2 A chosen finite cell with a declared boundary

Fix an inclusion \(L\hookrightarrow D\) of finite simplicial sets. Write \(X\odot L\) for the tensor of \(X\) with the space represented by L. This notation is used in the semantic proof; it does not add an interval object to the original syntax.

For accessible S and limit-preserving accessible T, let \(\mathcal A(S\odot L,T)\) be the operation category (3.1) over \(\mathcal M_j\). A functorial boundary is an accessible section

\[
b:\mathcal M_j\longrightarrow\mathcal A(S\odot L,T)
\]

of its forgetful projection. Equivalently, it assigns naturally a boundary map

\[
L\longrightarrow\operatorname{Map}_{\mathcal C_K}(S(M),T(M)).
\]

Adjoin a chosen extension across D by the pullback

\[
\mathcal M_{j+1}
=\mathcal M_j\times_{\mathcal A(S\odot L,T)}
\mathcal A(S\odot D,T).
\tag{3.2}
\]

The second map restricts along \(L\hookrightarrow D\). In particular, \(L=\partial\Delta^n\), \(D=\Delta^n\) gives a chosen higher cell with prescribed boundary. This permits finitely many higher axioms; it does not impose existence of arbitrary unsupported horn fillers.

The signature is admitted only when these functors and boundary sections are actually specified and accessible, and the target functors actually preserve small limits. The grammatical use of the word “positive” is not a substitute for these hypotheses.

### 4. Soundness of indexed INIT

**Lemma 4.1.** Every category \(\mathcal M_j\) in §3 is presentable. Each forgetful projection \(\mathcal M_{j+1}\to\mathcal M_j\) creates small limits.

**Proof for an operation stage.** The pullback (3.1) is accessible: accessible ∞-categories and accessible functors are closed under small limits, and functor categories with small indexing shape are accessible.

Consider a diagram \((M_a,\sigma_a)\) in \(\mathcal M_{j+1}\), and put \(M=\lim_a M_a\) in \(\mathcal M_j\). Its structure arrow is

\[
S(M)\longrightarrow\lim_a S(M_a)
\xrightarrow{\lim_a\sigma_a}\lim_a T(M_a)
\xrightarrow{\simeq}T(M).
\tag{4.1}
\]

The first arrow is induced by the projections; no preservation of limits by S is assumed. The last arrow uses preservation by T. The mapping-space criterion for a limit proves creation: for a candidate model \((N,\tau)\), a cone of model maps into the diagram consists of a cone of underlying maps plus compatible commuting-square paths in

\[
\operatorname{Map}(S(N),T(M_a)).
\]

Since \(T(M)\simeq\lim_a T(M_a)\), these paths are exactly a commuting-square path for the map to (4.1). This identification is an equivalence of mapping spaces, including all their higher simplices. Thus the constructed cone is limiting. The model category is accessible and complete, hence presentable by Kerodon Theorem 9.5.1.1.

**Proof for a cell stage.** Both operation categories in (3.2) are presentable by the preceding argument, and their projections create limits. Restriction along \(L\hookrightarrow D\) preserves limits because it sends the structure arrow (4.1) to the corresponding restricted structure arrow.

The boundary section b also preserves limits. Indeed, applying b to a limiting cone in \(\mathcal M_j\) gives a cone of boundary operations with that same underlying limiting cone. Since the operation projection creates limits, that cone is limiting. This argument uses b as an actual functor, not as an arbitrary assignment on objects.

Therefore (3.2) is an accessible pullback of complete categories and limit-preserving functors. Its limits are computed by the pullback, and its projection creates them. It is again accessible and complete, hence presentable. Induction proves the lemma. \(\square\)

Every finite signature \(\Sigma\) therefore has an initial model in \(\mathcal M_\Sigma\). By the definition of initiality, its mapping space to every model is contractible. This supplies precisely the generic model, recursion, and coherent uniqueness asserted by indexed INIT.

For a signature consisting only of operations \(S_iX\to T_iX\), there is also an elementary algebra description: each accessible limit-preserving \(T_i\) is a right adjoint, say \(L_i\dashv T_i\); the operations transpose to \(L_iS_iX\to X\). Thus these are algebras for the accessible endofunctor \(\coprod_i L_iS_i\). The staged proof above additionally handles dependent declarations and chosen higher axioms.

### 5. Exact base-change condition and the lifted adjunction

This section is the hypothesis needed for endpoint preservation. Presentability alone does not imply it.

Suppose \(E_0:\mathcal D\rightleftarrows\mathcal C:R_0\) is an adjunction between the underlying mode categories. Suppose that at stage j an adjunction

\[
E_j:\mathcal M_j^{\mathcal D}\rightleftarrows\mathcal M_j^{\mathcal C}:R_j
\]

has already been constructed, with underlying functors \(E_0,R_0\). Let S,T denote the next arities in \(\mathcal C\), and \(\widetilde S,\widetilde T\) those in \(\mathcal D\). Require specified coherent natural equivalences

\[
E_0\widetilde S\simeq S E_j,
\qquad E_0\widetilde T\simeq T E_j.
\tag{5.1}
\]

Let \(\epsilon:E_jR_j\to\mathrm{id}\) be the counit. The right mate of the second equivalence is

\[
\vartheta:\widetilde T R_j\longrightarrow R_0T,
\tag{5.2}
\]

adjoint to

\[
E_0\widetilde T R_j\simeq T E_jR_j
\xrightarrow{T\epsilon}T.
\]

Require \(\vartheta\) to be an equivalence. This is the target Beck–Chevalley condition. For genuinely dependent arities it must be checked against **the already lifted** \(R_j\), not merely against the right adjoint on bare underlying objects.

**Lemma 5.1.** Under (5.1)–(5.2), the adjunction lifts to the next operation stage. It also lifts to a cell stage when the boundary section is compatible with (5.1) and \(E_0\) preserves the fixed space-tensors used in its boundary shape.

**Construction.** For a \(\mathcal C\)-model \((M,\sigma:SM\to TM)\), put its right-adjoint image over \(R_jM\). Its operation is

\[
\widetilde S R_jM
\xrightarrow{\rho_S}R_0SM
\xrightarrow{R_0\sigma}R_0TM
\xrightarrow{\vartheta_M^{-1}}\widetilde T R_jM,
\tag{5.3}
\]

where \(\rho_S\) is adjoint to

\[
E_0\widetilde S R_jM\simeq S E_jR_jM
\xrightarrow{S\epsilon}SM.
\]

No source mate is required to be invertible.

**Proof of the adjunction.** A map from \(E_{j+1}(N,\tau)\) to \((M,\sigma)\) is a map \(E_jN\to M\) plus a path expressing compatibility with the operation. Under \(E_j\dashv R_j\), its underlying map corresponds to \(N\to R_jM\). The compatibility path is transported by

\[
\begin{aligned}
\operatorname{Map}_{\mathcal D}(\widetilde S N,\widetilde T R_jM)
&\simeq\operatorname{Map}_{\mathcal D}(\widetilde S N,R_0TM)\\
&\simeq\operatorname{Map}_{\mathcal C}(E_0\widetilde S N,TM)\\
&\simeq\operatorname{Map}_{\mathcal C}(S E_jN,TM).
\end{aligned}
\tag{5.4}
\]

Its endpoints agree by the definition (5.3) and the unit-counit identities. Thus (5.4) induces an equivalence of the full model mapping spaces, naturally in both models, which proves the lifted adjunction.

For a cell stage, the same mapping-space equivalence transports the chosen extension across D and its boundary on L. Compatibility of b with E and naturality of b along the counit identify the transported boundary with the boundary prescribed at \(R_jM\). Equivalences of mapping spaces preserve the homotopy pullbacks defining these extension spaces. Thus the same proof lifts the adjunction through (3.2). \(\square\)

It follows inductively that E preserves initial models whenever these conditions hold at every stage.

### 6. A grammar for which endpoint conditions can be checked directly

The hypotheses above are not merely a blanket assumption that each binder already lifts. They have a direct sufficient grammar.

In the nondependent one-sort case, allow source functors constructed from X and fixed parameters by composition of the following listed constructors only: identity, fixed constants, ordinary finite-category limits and colimits, tensor with fixed parameters, and either closed hom with a fixed first argument. Admit a concrete source only when its construction is a functor and is accessible. An additional accessible constructor is permitted only if its coherent evaluation comparisons and pointwise constant-parameter interpretation are also supplied; accessibility alone does not imply these properties.

For targets use

\[
T(X)::=X\mid\top\mid\lim_{a\in J}T_a(X)
\mid[A,T(X)]_r\mid[A,T(X)]_\ell,
\tag{6.1}
\]

where J is finite and each fixed parameter A is independent of X. At an operation stage, X can be replaced by the underlying-sort functor \(U_j:\mathcal M_j\to\mathcal C_K\), which creates limits by Lemma 4.1.

For this concrete sufficient class, every arity diagram and cell boundary is supplied once as a finite expression using earlier declared fields, identities, composition, the displayed constructors, and their stated natural universal-property maps. The same expression is interpreted in every mode. This requirement ensures compatibility with evaluation and constant diagrams by induction on the expression and signature stage. Being a functor separately in each mode would not suffice. If an arbitrary semantic natural transformation is supplied instead of such an expression, its compatibility with (5.1) and with the boundary section must be included and checked explicitly.

All targets in (6.1) are accessible and preserve small limits. For maximal k, \(E_0=\mathrm{ev}_k\) commutes with both source and target expressions, by pointwise construction and §2. Its right adjoint is right Kan extension:

\[
(R_kY)_j=\prod_{\alpha:j\to k}Y.
\]

The target mate for X is the identity; for \(\top\) and limits it is invertible because \(R_k\) preserves limits. For either fixed-parameter hom it follows from the explicit natural calculation

\[
\begin{aligned}
\operatorname{Map}_{\mathcal C_K}(Z,[A,R_kY]_r)
&\simeq\operatorname{Map}_{\mathcal C_K}(Z\otimes A,R_kY)\\
&\simeq\operatorname{Map}_{\mathcal C}(Z_k\otimes A_k,Y)\\
&\simeq\operatorname{Map}_{\mathcal C}(Z_k,[A_k,Y]_r)\\
&\simeq\operatorname{Map}_{\mathcal C_K}(Z,R_k[A_k,Y]_r).
\end{aligned}
\tag{6.2}
\]

The left hom uses \(A\otimes Z\) instead. This equivalence is the mate (5.2), since it is induced by the same counit and evaluation maps. Consequently the target condition holds inductively for (6.1), even when parameter diagrams have arbitrary noninvertible transition maps.

One may admit further dependent targets, including pointed hom constructions, but only after verifying (5.1)–(5.2) for the lifted prior-stage adjunction. The theorem does not assert that every phrase in the original informal positivity grammar satisfies this requirement.

### 7. Constant-diagram preservation

For signatures built from the grammar just described, when all external parameters are constant, the signature interpretation is pointwise. The only potentially nonpointwise clause is a closed hom with fixed constant first argument; it is pointwise because the right adjoint to the pointwise functor \((- )\otimes cA\) is the pointwise right adjoint \([A,-]_r\). The other hom is the same.

Induction through (3.1) and (3.2) therefore gives

\[
\mathcal M_\Sigma(\mathcal C_K;cP)
\simeq\operatorname{Fun}(K,\mathcal M_\Sigma(\mathcal C;P)).
\tag{7.1}
\]

Indeed, functor categories preserve pullbacks, and every arity and boundary in these fixed-parameter stages is interpreted pointwise. The constant diagram on an initial model is initial in the right side of (7.1). This proves constant-diagram preservation of indexed INIT for every K.

For a more general admitted dependent signature, the alternative sufficient test is Lemma 5.1 applied to \(c\dashv\lim_K\), including its actual dependent target mate. Constant compatibility is not asserted when neither this test nor the pointwise argument applies.

The pointwise equivalence (7.1) also supplies the exact graph construction needed in the corrected Q2. A strong model morphism \(h:M\to N\) over fixed external parameters defines the diagram of local models \(M\xleftarrow{\mathrm{id}}M\xrightarrow{h}N\); (7.1) identifies it with a model of the signature in the coherent span mode. The same applies to composable graph diagrams. Endpoint target-mate conditions alone do not establish (7.1) for an arbitrary recursively supplied semantic signature. Such a signature needs a separate pointwise interpretation condition before this graph argument is used. In particular, the theorem does not identify a model over an arbitrary nonconstant parameter diagram with a diagram of local models.

### 8. Corrected all-K theorem and compiler

**Theorem.** Use the indexed language of §1 and signatures of §3. Require the endpoint comparisons, target mates, and boundary-section compatibility of §5 for each maximal evaluation; require either the pointwise constant-parameter condition of §7 or the corresponding comparisons, target mate, and boundary compatibility for \(c\dashv\lim_K\). The grammar of §6, with its single mode-independent presentation of arity diagrams and cell boundaries, is a concrete sufficient class satisfying these requirements.

Then, for every finite ordinary category K, every term of the scalar mode \(1\) in the corrected language has a structural translation into coherent mode K, with equivalence comparisons at every maximal object and with coherent constant-diagram comparison wherever the stated constant condition holds. For the concrete grammar of §6, with the mode-independent boundary presentations specified there, the constant comparison holds for every K and constant external parameters. If one starts in a pre-existing mode L instead, the corresponding target is the product mode \(K\times L\), using \(\operatorname{Fun}(K,\operatorname{Fun}(L,\mathcal C))\simeq\operatorname{Fun}(K\times L,\mathcal C)\).

The translation is defined by the following exhaustive clauses.

| Former | Translation into mode K |
|---|---|
| Variable and substitution | Corresponding coherent-mode variable and translated substitution |
| Base composition/coherence | The same base rule in \(\mathcal C_K\), applied to translated inputs |
| Ordinary limit/colimit and its universal-property cells | Pointwise coherent limit/colimit in mode K; translate the input diagram and its cone/cocone |
| Tensor | Pointwise tensor of the translated arguments |
| Either closed hom | Formula (2.1), with the corresponding hom; units/counits obtained by the proved adjunction |
| Inverse of an equivalence and inverse witnesses | Inverse and witnesses in mode K |
| Initial model, generic structure, recursion, and uniqueness fillers | \(\operatorname{INIT}_{K,\Sigma^K}\), its generic model, its recursor for the translated model, and its contractibility fillers |

The last clause uses an explicitly added indexed binder. There is no appeal to an unproved encoding of an initial model over a fixed base by the original absolute binder.

**Proof.** Each clause has the required type by its stated universal property, the closed calculation of §2, or the sound indexed initiality of §4. Consequently structural induction on the term and simultaneous induction on its input substitutions construct the translation.

Evaluation at a maximal object preserves pointwise operations and both homs. Lemma 5.1 proves that it preserves the initial model and the recursor's strong model structure. Thus the endpoint equivalence for each former follows from the corresponding universal property; recursion on terms gives the requested endpoint comparisons. For constant diagrams, §2 handles homs, pointwise construction handles limits, colimits, and tensor, and §7 handles INIT.

The comparisons are coherent, rather than merely objectwise choices: they are natural equivalences of the displayed universal-property mapping spaces. Limits, adjoints, and initial models with their universal structures have contractible spaces of choices. Transport through these equivalences therefore supplies the comparison cells and all their higher compatibility witnesses. \(\square\)

This theorem is a complete positive correction. Its price is explicit: coherent diagram modes, genuinely category-indexed coherent limit heads, and indexed INIT. It also changes the outer semantics to the underlying (∞,1)-category and restricts its cone formers to ordinary limits. The original assertion that these additions are admissible within the unmodified finite-context syntax is not used.



## Generality and exact limits of the correction

For any fixed sound foundation and coherent context interpretation, there is an exact syntactic criterion: a substitution-compatible structural translation exists if and only if every primitive head and binder schema, including its universal-property fillers, has such a translation at its generic arity. Necessity is obtained by applying the translation to the generic head. Sufficiency is simultaneous induction on terms and substitutions. This criterion does not assume that semantic existence implies syntactic definability.

The indexed theorem above supplies those generic translations in an explicitly revised language. Its model-existence theorem allows accessible sources and arbitrary accessible limit-preserving targets in the staged signature. Its preservation theorem uses the actual target mates for the already structured model categories. These conditions permit more signatures than the displayed sufficient grammar; they do not assert that every dependent expression admitted informally in the source satisfies them.

The conclusions have the following exact scope.

| Question | Result |
|---|---|
| Original all-\(K\) syntax-and-denotation theorem | False: the base coherence has no proposed denotation, already for \(K=1\). |
| Repair by changing only positivity or adding relative INIT | Impossible while retaining the same CaTT interpretation. The finite counterexample is unchanged. |
| All-\(K\) theorem in the stated indexed replacement | Proved for the specified staged signatures and base-change conditions, with a concrete sufficient grammar. |
| Is the displayed apex slice declaration an instance of the original absolute INIT grammar? | No: its map to a fixed nonterminal base is not licensed by that target grammar. |
| Does this establish independence of relative INIT from absolute INIT? | No. The cartesian fixed-arity case has the explicit absolute construction proved above. The replacement theorem deliberately adds indexed INIT. |
| Coherent naturality and the \(\Lambda\) interface | Proved after the sound graph interpretation and a genuinely parameter-only \(W\) are supplied; they are not theorems of the impossible proposed model. |
| Uniform lax recursor direction for all the source's positive contexts | Neither direction exists in general; the finite six-vertex example separates both. The appropriate lifted comma hypothesis gives the stated positive direction. |
| Tensor of two noninvertible higher comparisons | Not uniformly lax in the one fixed orientation. Underlying functors still tensor. |
| Removing INIT or closed structure, or restricting \(K\) to spans | Does not remove the base obstruction. |

In particular, the positive replacement is not claimed to be a conservative extension of the source, nor a minimal extension. A proof that the original absolute syntax derives every indexed binder in some separately repaired foundation would be a different theorem. Nothing in this report labels the failure of a proposed compiler as an impossibility proof.

## Verification and evidence

The accompanying evidence archive includes the source note, this report, and three complete Python programs using only the standard library:

- lax_catt_interchange_check.py checks the exact pasting-context derivation, common boundary and full supports; exhaustively checks the finite strict 2-category; verifies the lax transformation and the missing modification; and checks the strong-transformation and tensor obstructions.
- q3_countermodel_check.py checks the six-vertex recursor example and both lax naming conventions.
- verify_diagram_parametricity.py checks 43 finite span diagrams and 86 algebras for the parameter counterexample, with a unique initial map in every case; it also checks the pointed-set failure of introduction without uniqueness and the elementary variance examples.

The archive includes the actual JSON outputs, a runner, and SHA-256 hashes. The categorical proofs establish the unbounded statements. The programs certify the finite examples; they do not purport to verify an entire higher-categorical metatheory.

## References

[1] Thibaut Benjamin, Eric Finster, and Samuel Mimram, *Globular weak \(\omega\)-categories as models of a type theory*, arXiv:2106.04475v2, §§4.1–4.3. Exact pasting-context, operation and full-support coherence rules.

https://arxiv.org/pdf/2106.04475

[2] David Gepner and Hadrian Heine, *Oriented Category Theory*, arXiv:2510.10504v2, 16 June 2026. §3.1: underlying Gray monoidal structure. Remark 3.2.3: directed interchange. Theorem 4.2.7: criterion for an oriented category to come from an ordinary higher category.

https://arxiv.org/pdf/2510.10504v2

[3] Fernando Abellán, Andrea Gagna, and Rune Haugseng, *Straightening for lax transformations and adjunctions of \((\infty,2)\)-categories*, Selecta Mathematica 31, article 85 (2025). Warning 2.2.5 and Definitions 2.2.6, 2.2.8–2.2.9: the difference between the underlying Gray adjunctions and higher transformation functoriality.

https://link.springer.com/article/10.1007/s00029-025-01084-z

[4] Stephen Lack and Michael Shulman, *Enhanced 2-categories and limits for lax morphisms*, Advances in Mathematics 229 (2012), 294–356. Enhanced-category lifting conditions, including the oriented comma cases.

https://arxiv.org/html/1104.2111v2

[5] Jacob Lurie, *Kerodon*. Corollary 9.4.9.15: closure of accessible \(\infty\)-categories under limits. Theorem 9.5.1.1: accessibility and completeness imply presentability. Proposition 9.5.4.3: presentability of diagram categories. Corollary 9.5.4.6: presentable pullbacks along accessible continuous functors.

https://kerodon.net/tag/06LQ

https://kerodon.net/tag/06NE

https://kerodon.net/tag/06P5

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified.** Evidence archive `tools/researcher-checks/diagram-parametricity-evidence-r2.zip` (run with `verify_all.py`: all three programs pass).

1. **Q1 as written is false, from a defect in the prompt.** §1 of the prompt took plain CaTT as the base and read its 2-cells as arbitrary lax transformations. That model is unsound: the CaTT coherence θ : (βg)·(pα) ⇒ (qα)·(βf) on D² ∨₀ D² (the reverse interchanger) has no denotation in the strict 2-category S = I ⊗ I, where the only 2-cell runs P ⇒ Q. Checked by hand: under the substitution, ⟦u⟧ = Q, ⟦v⟧ = P, and a modification between transformations out of 1 is a 2-cell Q ⇒ P, which does not exist. The project knows this, and it is the reason the kernel's base is the Gray variant L (directed interchange, only ∂⁻τ → ∂⁺τ), not CaTT. So the counterexample says nothing against the kernel; it says the prompt misstated the base. The sharpened form (any interpretation closed under the usual operations makes every lax transformation pseudonatural) is also correct.
2. **Both Gray adjunctions cannot be enriched in one outer lax orientation** (I ⊗ f₀ ⇒ I ⊗ f₁ exists only oplax, f₀ ⊗ I ⇒ f₁ ⊗ I only lax). Checked on S. This is the expected asymmetry (Fun^lax vs Fun^oplax), but it means the internal-hom rows of any lax (cylinder) translation must treat the two homs with opposite orientations.
3. **Q2 (proved conditionally, correct):** given graph parametricity of the recursors (comparisons α_A : r_A f ≃ t_A) and W **depending only on Γ** (not merely X-free), the naturality cell (N) h t_A ⇒ h r_A f ⇒ r_B f ⇒ t_B with its higher coherences comes from contractibility of initial-model mapping spaces, equivalently Map(W, Uμ) ≃ Nat(cW, U). The pointed-set example (introduction plus factorization without uniqueness is not initiality) is correct.
4. **Q3(i):** for Δ = (X, p : 1 → X, m : I ⊠ X → X) the six-vertex model C = I ⊔ S refutes a uniform lax recursor comparison in both orientations. Checked: restriction along j = m(1 ⊠ p) or along p gives the missing L₀ ⇒ L₁ or 1 → 0. So the comma lemma of `../../parametricity.md` §5.4 needs a lifting hypothesis (the comma must lift to models with strong projections); it is false for sources containing a tensor with a fixed object. **Q3(ii):** f₀ ⊠ g₀ ⇒ f₁ ⊠ g₁ fails for two non-invertible comparisons (checked by postcomposing with π₁ ⊠ 1).
5. **Parameter covariance is false.** μ(X, [A, X] → X) is 1 for A = 0 and ∅ for A = 1 (in sets), so μΔ is not functorial in its parameters along arbitrary maps when a parameter is a cotensor exponent in a source. This refutes `../../parametricity.md` §5.3 as stated ([proved here] there) and the graph-shaped (one invertible leg) shortcut of §6.2 (span 0 ← 0 → 1 has initial span-algebra 1 ← 0 → 0). The general apex construction (§6.4, INIT over the base μ⁻ × μ⁺) is confirmed semantically by the response's (R) argument, and the graph lemma only uses constant parameters, so it is unaffected.
6. **Cartesian INIT:** μ(X^A → X) = 0^A in any cartesian closed (∞,1)-category with initial object (strict initial object; checked in sets for A = 0, 1, 2). Correct, and it shows the span example needs no relative INIT in the cartesian fragment.
7. **Indexed correction (§§1–8 of the second half):** a sound all-K theorem in an explicitly changed theory (outer semantics the underlying (∞,1)-category, ordinary conical limits only, an added indexed INIT binder). Proofs read: the end formula (2.1) for the diagram homs, presentability of staged model categories (Lemma 4.1), the Beck–Chevalley lifting (Lemma 5.1), constant-diagram preservation (7.1). Correct as stated. It changes the theory, so it is not adopted; its general criterion (a structural translation exists iff every generic head has one) is the reduction `../../parametricity.md` §4 already uses.

**Consequences.** S46: the R-translation stays the route; fix §5.3 (parameter variance must be tracked: cotensor exponents in sources are contravariant) and drop the graph-shaped shortcut in favour of §6.4; the comma lemma (§5.4, shared with S44(c)) needs the lifting hypothesis; Form D's ⊗ row ("one argument tight") is confirmed. Follow-up, re-posed with the correct base and the corrections above: `outbox/diagram-parametricity-r2.md`.
