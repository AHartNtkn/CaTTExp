# Initial models for lax transformations between projections

## Setting and definitions

Work in the (∞,2)-category Cat_(∞,2) of (∞,2)-categories. Lax transformations are defined with the lax Gray tensor ⊗ (Gagna–Harpaz–Lanari, *Gray tensor products and lax functors of (∞,2)-categories*, Adv. Math. 391 (2021); Campion–Kapulkin–Maehara, *A cubical model for (∞,n)-categories*, for the strict comparison). For functors F, G : A → B, a **lax transformation** α : F ⇒ G is a functor [1] ⊗ A → B restricting to F and G on the two ends. Concretely, it has components α_a : F a → G a and, for each 1-cell u : a → a′, a non-invertible 2-cell α_u : G u ∘ α_a ⇒ α_{a′} ∘ F u. These are coherent with composition and identities and natural in 2-cells. (The opposite orientation gives oplax transformations. Answers for either orientation are welcome; say which one you use.)

**Projection signatures.** A *projection signature* Σ consists of:
- a finite number m ≥ 0 of point symbols g_1, …, g_m;
- a finite list of transformation symbols α_1, …, α_r, where α_j has an arity k_j ≥ 1 and a pair of indices (s_j, t_j) ∈ {1, …, k_j}².

A **Σ-model** is an (∞,2)-category B together with objects g_1, …, g_m of B and, for each j, a lax transformation α_j : π_{s_j} ⇒ π_{t_j} between the projections B^{k_j} → B. A **strong morphism** of Σ-models (B, g, α) → (B′, g′, α′) is a functor h : B → B′ with equivalences h(g_i) ≃ g′_i and invertible modifications h ∘ α_j ≅ α′_j ∘ h^{k_j}, where h^{k_j} is the product functor and the whiskerings are the evident ones. Σ-models and strong morphisms form an (∞,1)-category Mod(Σ). (If a different but equivalent packaging of strong morphisms is more convenient, use it and state it.)

Mod(Σ) is presentable and the forgetful functor to Cat_(∞,2) is accessible and preserves limits, so Mod(Σ) has an initial object μΣ. The questions ask what μΣ is.

**The pseudo reading, for comparison.** If every α_j is required to be a pseudo-natural transformation (all α_u invertible), consider the one-point signature with one symbol α : π₁ ⇒ π₂ of arity 2. Its initial model is the walking idempotent Idem: the 1-category with one object ∗ and End(∗) = {1, e}, e∘e = e, with g = ∗ and α_{∗,∗} = e. The proof goes in four steps.
1. Reduce to (∞,1)-categories.
2. Reduce to one object, B = BE for an E₁-monoid E in spaces.
3. Identify a model structure with a coherent two-sided zero of E. The space of these is a homotopy-fixed-point space (Map_{LMod_E}(∗, E))^{hE}, and it is empty or contractible.
4. Compute the mapping space out of Idem by splitting idempotents (Lurie, *Higher Topos Theory*, §4.4.5).

So in the pseudo reading μΣ is a 1-category.

**The lax reading differs.** For the same signature with α lax, Idem is not initial. Let B be the one-object bicategory whose hom is the monoidal category (Set_∗, ∨) of pointed sets under wedge. Put g = ∗ and α_{∗,∗} = s := S⁰. For 1-cells (f, u) of B × B, let α_{(f,u)} : u ∨ s → s ∨ f collapse u to the base point and include s. This is a lax transformation π₁ ⇒ π₂. A strong morphism Idem → B would need F(e) ≅ s and F(e) ∨ F(e) ≅ F(e), but S⁰ ∨ S⁰ has three points and S⁰ has two. The obstruction is that the lax cell α_{(1,s)} : s ∨ s → s is not invertible.

## Questions

**Question 1 (main).** For an arbitrary projection signature Σ, describe the initial model μΣ in Cat_(∞,2) explicitly. The intended form is a presentation of μΣ: its objects, and its hom (∞,1)-categories as free (or freely generated up to stated relations) monoidal or multi-object structures, with the lax cells α_u as generators subject to the naturality and composition laws. In particular:
(a) decide, as a function of the combinatorics of Σ (the arities k_j and the index pairs (s_j, t_j), including s_j = t_j), when μΣ is an (∞,1)-category, when it is a 1-category, and when its homs are posets or sets;
(b) give the truncation level of each hom of μΣ, or show that it can be unbounded;
(c) state whether μΣ is obtained from the pseudo-reading initial model by a universal construction (for instance as a lax version of a localisation, or by freely adjoining non-invertible 2-cells), and if so, prove it.

**Question 2 (fallback).** If Question 1 resists, settle the case m = 1, r = 1, k = 2, (s, t) = (1, 2): one point g and one lax transformation α : π₁ ⇒ π₂ : B × B → B. A natural guess is the following. μΣ has the single object g, and End(g) is the free monoidal (∞,1)-category on an object s = α_{g,g} with morphisms λ_{f,u} : u ⊗ s → s ⊗ f, natural in f and u, subject to the lax-transformation laws (λ_{1,1} = id, λ_{f′f, u′u} the pasting of λ_{f′,u′} and λ_{f,u}). Prove or refute this guess, and give the truncation level of End(g). In particular, is End(g) a 1-category? Note that by the composition law every λ_{f,u} is a pasting of the two cells λ_{s,1} : s → s ⊗ s and λ_{1,s} : s ⊗ s → s, and naturality in 2-cells imposes relations among them.

## What is known to me

- In the pseudo reading, the answer for the signature of Question 2 is Idem (above), a 1-category.
- In the lax reading Idem is not initial (above). The pointed-set model shows that the cells λ_{1,s} and λ_{s,1} of the initial model cannot be invertible, since they map to non-invertible cells.
- Lax transformations between functors out of products are lax in each variable separately, plus an interchange condition. For lax transformations of (∞,2)-categories the Gray-tensor formalism of Gagna–Harpaz–Lanari makes this precise. I know of no computation of free (∞,2)-categories carrying lax transformations between projections. Lax-idempotent 2-monads (Kock–Zöberlein) concern a different structure: an adjunction between unit and multiplication, not a lax transformation between projections.

## What would count as a solution

A presentation of μΣ for every projection signature Σ, with a proof of initiality and the truncation levels of its homs. Alternatively, a proof that no uniform description exists, together with a decision procedure in the combinatorics of Σ for when μΣ is an (∞,1)-category. Failing that, the complete answer to Question 2.

## Literature search (2026-12-14)

Searched for free 2-categories or (∞,2)-categories generated by lax natural transformations between projection functors, lax idempotents, and absorbing objects in free monoidal categories. Found only lax-idempotent 2-monads (nLab; Kock; Zöberlein) and general lax 2-category theory (arXiv:2504.04467). Neither computes these initial models.


# Researcher Response 1

## Initial models for lax transformations between projections

## Result and scope

This gives a uniform, fully coherent presentation answering Question 1. For Question 1(b), it uses the option explicitly allowed in the question: **a hom can have unbounded truncation level**. The presentation is a sequence of specified Gray-tensor pushouts, with an explicit description of the resulting hom infinity-categories. It is not an existence assertion that refers back to an unspecified free model.

The main conclusions are:

1. The initial model has precisely the named points as representatives of its equivalence classes of objects.
2. The relative pushout construction in Section 2 computes its entire infinity-categorical structure, including every higher naturality coherence. Section 3 proves its initiality on mapping spaces.
3. The initial model is an (infinity,1)-category if and only if `m = 0` or `r = 0`. The same criterion characterizes when it is an ordinary 1-category.
4. If every selected index pair is diagonal, its off-diagonal homs are empty. When `r > 0`, each diagonal hom fails to be a poset. If any selected index pair is non-diagonal, every hom between named points fails to be a poset. Thus the only homs equivalent to posets are the empty or terminal homs listed in Section 5; they are also exactly the homs equivalent to sets.
5. For the signature consisting of one point and one transformation `alpha : pi_1 => pi_1` on `B^2`, there are `a` and `e : a -> a` in `C = M(g,g)` such that

   \[
   \pi_n\operatorname{Map}_C(a,a)\ne 0\qquad(n\geq1),
   \]

   with the basepoints specified in Section 6. Therefore `C` is not an ordinary category and has no finite truncation bound. This is actual homotopy of the mapping spaces of `C`, not homotopy introduced by groupoid-completing an ordinary category.
6. The canonical relation with the pseudo initial model is a localization **from the lax model to the pseudo model**, inverting its naturality 2-cells and their whiskerings. In the nontrivial cases there is no strong model morphism in the reverse direction.

These conclusions use the main-question route in the note. A finite presentation for the strict two-dimensional analogue is also given, but it is not substituted for the coherent presentation. In particular, the proof does not assert that the ordinary-category truncation question in the conditional binary fallback follows from a strict presentation.

## 1. Conventions and precise packaging

Write

\[
\mathcal K=\operatorname{Cat}_{(\infty,2)}
\]

for the underlying infinity-category of (infinity,2)-categories, functors, and equivalences between functors. All limits, pushouts and colimits below are taken in this infinity-category. Thus a pushout retains its comparison homotopy and all higher coherence; it is not a quotient in the ordinary category of strict 2-categories.

Use the orientation in the question:

\[
\alpha_{\mathbf u}:
u_t\alpha_{\mathbf x}\Longrightarrow
\alpha_{\mathbf y}u_s,
\qquad \mathbf u:\mathbf x\longrightarrow\mathbf y.
\tag{1}
\]

Composition is written in execution order from right to left. In a one-point model, `v tensor u` denotes `v` composed after `u`.

Let `G` be the discrete category on the `m` named points. Define two explicit endofunctors of `K`:

\[
 D(X)=\coprod_{j=1}^r\bigl(\partial[1]\otimes X^{k_j}\bigr),
 \qquad
 C(X)=\coprod_{j=1}^r\bigl([1]\otimes X^{k_j}\bigr),
\tag{2}
\]

where `partial[1]` is the discrete category with two objects. There are natural maps

\[
d_X:D(X)\longrightarrow C(X),\qquad
q_X:D(X)\longrightarrow X.
\tag{3}
\]

The first is induced by the two endpoints of `[1]`. On the `j`th summand, the second is `pi_(s_j)` at endpoint 0 and `pi_(t_j)` at endpoint 1.

A model, apart from its named points, is exactly a map

\[
b:C(B)\longrightarrow B
\]

with a specified boundary identification `b d_B ≃ q_B`. Its named points are a map `G -> B`. A strong morphism is a functor together with the operation comparison relative to this boundary and the named-point comparison. The relative comparison is the invertible modification in the question. Allowing specified endpoint identifications instead of literal equality is the equivalent homotopy-fibre packaging used here.

The background facts needed for the construction are that `K` is cartesian closed and that Gray tensoring preserves colimits separately; see Gagna–Harpaz–Lanari [R1, the discussion following Remark 1.23, and Corollary 2.15]. Finite powers consequently preserve sequential colimits: compute a power using separate preservation of colimits and the cofinal diagonal `N -> N^k`.

## 2. The uniform presentation

### 2.1 The recursion

Set

\[
X_{-1}=\varnothing,\qquad X_0=G.
\tag{4}
\]

All arities are positive, so `C(X_-1) = D(X_-1) = empty`. Suppose the preceding stage supplies

\[
i_{n-1}:X_{n-1}\longrightarrow X_n,
\qquad
a_{n-1}:C(X_{n-1})\longrightarrow X_n,
\]

with its boundary comparison. Define

\[
\begin{split}
A_n&=C(X_{n-1})
       \amalg_{D(X_{n-1})}D(X_n),\\[2mm]
X_{n+1}&=X_n\amalg_{A_n}C(X_n).
\end{split}
\tag{5}
\]

Every map in these pushouts is specified:

| Map | Definition |
|---|---|
| `D(X_(n-1)) -> C(X_(n-1))` | `d_(X_(n-1))` |
| `D(X_(n-1)) -> D(X_n)` | `D(i_(n-1))` |
| `C(X_(n-1)) -> X_n` | `a_(n-1)` |
| `D(X_n) -> X_n` | `q_(X_n)` |
| `C(X_(n-1)) -> C(X_n)` | `C(i_(n-1))` |
| `D(X_n) -> C(X_n)` | `d_(X_n)` |

The required agreement on `D(X_(n-1))` is the previous boundary comparison together with naturality of `q`. The second pushout supplies maps

\[
i_n:X_n\longrightarrow X_{n+1},\qquad
a_n:C(X_n)\longrightarrow X_{n+1}
\]

and coherent comparisons

\[
a_nd_{X_n}\simeq i_nq_{X_n},
\qquad
a_nC(i_{n-1})\simeq i_na_{n-1}.
\tag{6}
\]

The answer is

\[
\boxed{\displaystyle M_\Sigma=\operatorname*{colim}_{n\geq0}X_n.}
\tag{7}
\]

Because `C` and `D` preserve this colimit, the maps `a_n` induce

\[
a_\infty:C(M_\Sigma)\longrightarrow M_\Sigma,
\qquad
a_\infty d_{M_\Sigma}\simeq q_{M_\Sigma}.
\tag{8}
\]

Together with `G -> M_Sigma`, this is a Sigma-model. The recursion uses only the signature, finite powers, coproducts, the fixed walking-arrow Gray tensor, pushouts, and one sequential colimit.

### 2.2 What is adjoined

The first stage is

\[
X_1=G\amalg_{D(G)}C(G).
\tag{9}
\]

It is the free category on the directed graph with vertices `g_1,...,g_m` and arrows

\[
a_{j,\mathbf x}:x_{s_j}\longrightarrow x_{t_j},
\qquad \mathbf x\in\{g_1,\ldots,g_m\}^{k_j}.
\tag{10}
\]

The second stage applies the Gray cylinder to the categories of paths already generated. It adjoins the naturality 2-cells for those paths, with their composition comparisons. Subsequent stages apply the cylinder to the previously generated 2-cells and higher cells as well. This supplies naturality in 2-cells, coherence of that naturality, and all its further iterations.

The first pushout in (5) ensures that the next application agrees with the preceding one. The operation on an input already treated at an earlier stage is extended with its comparison data; it is not adjoined as an unrelated operation.

Thus (5) is also an explicit all-dimensional generators-and-relations prescription. The full Gray cylinder at each step specifies the higher relations, rather than the phrase “and all necessary coherence.”

Every 1-cell is equivalent to a path of the generators (10). One can also prove this directly from initiality: retain the named points and, in each hom, the full infinity-subcategory spanned by these paths and their equivalent 1-cells. Composition and every transformation restrict to these subcategories. Their inclusion is a strong model morphism, so initiality makes it an equivalence. The description does not assert that distinct paths remain inequivalent; their relations are prescribed by (5).

### 2.3 The hom infinity-categories

For an entirely simplicial description of the homs, compute the recursion in the scaled-simplicial-set model, using derived pushouts, and take a fibrant scaled simplicial set `K_Sigma` for its sequential colimit. The hom `H_(i,l)` is the marked simplicial set whose `n`-simplices are maps

\[
p:\Delta^n\times\Delta^1\longrightarrow K_\Sigma
\tag{11}
\]

such that the two ends are constant at `g_i` and `g_l`, and the triangles on

\[
((a,0),(a,1),(b,1)),\qquad 0\leq a\leq b\leq n,
\]

are thin. An edge is marked when its complementary triangle
`((0,0),(1,0),(1,1))` is thin. This is the usual mapping-infinity-category construction [R1, Notation 1.21]. In particular,

\[
M_\Sigma(g_i,g_l)\simeq H_{i,l}.
\tag{12}
\]

Equations (2)–(7) and (11) give every hom from the signature without presupposing `mu Sigma`. Composition is induced by composition of the generated paths and cells. For `m=1` this is a free monoidal infinity-category presentation; for several named points it is the corresponding presentation with specified sources and targets.

Fibrant replacements and choices of models for derived pushouts do not add parameters to the answer: their derived universal properties determine equivalent results. Ordinary pushouts of strict 2-categories are not interchangeable with these derived pushouts.

## 3. Proof of initiality

The proof must establish a contractible **mapping space**, not merely uniqueness of a functor up to an unspecified equivalence.

### 3.1 Partial algebras

Let `P` be the infinity-category of diagrams

\[
P=(X,Y,i:X\to Y,a:C(X)\to Y,
                 \ a d_X\simeq i q_X).
\tag{13}
\]

A morphism is a map of these diagrams, including the displayed boundary comparison and its coherence. A total algebra `(B,b)` gives the partial algebra

\[
\widehat B=(B,B,\operatorname{id}_B,b).
\]

Define an endofunctor `S` of `P` by

\[
\begin{split}
Z&=Y\amalg_{C(X)\amalg_{D(X)}D(Y)}C(Y),\\
S(P)&=(Y,Z,j:Y\to Z,a':C(Y)\to Z).
\end{split}
\tag{14}
\]

The pushout comparisons give a natural transition `P -> S(P)` with the two maps `(i,j)`.

### 3.2 One extension preserves the mapping space into a total algebra

For every total algebra `B`, restriction gives an equivalence

\[
\operatorname{Map}_{\mathcal P}(S(P),\widehat B)
\simeq
\operatorname{Map}_{\mathcal P}(P,\widehat B).
\tag{15}
\]

Here is the mapping-space calculation. A map from `Z` to `B` is, by the pushout property, a map `g:Y -> B`, a map `h:C(Y) -> B`, and their agreement on the attaching diagram. Being a partial-algebra map to the total algebra further specifies

\[
h\simeq bC(g)
\]

relative to `D(Y)`. The space of a map `h` together with its specified identification with this prescribed map is contractible. Eliminate it. The remaining attaching comparison is precisely

\[
g a\simeq bC(g i)
\quad\hbox{relative to }D(X).
\tag{16}
\]

That is the structure comparison for a map `P -> B-hat`; its source map `X -> B` is identified with `g i` by the arrow comparison. This elimination is an equivalence of homotopy pullbacks of mapping spaces. Consequently it also identifies their higher homotopies. It does not discard coherence between competing proofs of a relation.

### 3.3 Passage to the limit

Start with

\[
P_0=(\varnothing,G).
\]

Since `C(empty)=D(empty)=empty`,

\[
\operatorname{Map}_{\mathcal P}(P_0,\widehat B)
\simeq\operatorname{Map}_{\mathcal K}(G,B).
\tag{17}
\]

Iterating (14) gives the adjacent pairs

\[
(X_{-1},X_0),\ (X_0,X_1),\ (X_1,X_2),\ldots
\]

from Section 2. Filtered colimits of these partial diagrams are computed on `X` and `Y`, because `C` and `D` preserve them. The two sequences differ by a shift. Therefore both colimits are `M_Sigma`, and the colimit of the maps `X_n -> X_(n+1)` identifies with its identity. The colimit partial algebra is the total algebra `(M_Sigma,a_infinity)`.

Mapping out of that colimit, then applying (15) and (17), gives

\[
\operatorname{Map}_{\mathrm{Alg}(C,d,q)}(M_\Sigma,B)
\simeq\operatorname{Map}_{\mathcal K}(G,B).
\tag{18}
\]

Finally take the homotopy fibre over the named-point assignment of the target. It is contractible. Hence

\[
\boxed{M_\Sigma\simeq\mu\Sigma.}
\tag{19}
\]

This proves the universal property for the strong morphisms in the question, including their invertible modifications and all higher identifications.

## 4. The objects and the exact one-dimensional criterion

### 4.1 Exactly `m` object equivalence classes

The full subcategory of `M_Sigma` on its named points inherits every operation: each component of an operation has named endpoints, and the subcategory is full on those endpoints. Its inclusion is a strong model morphism. Initiality supplies a model morphism back to that subcategory, and the composite into `M_Sigma` is equivalent to the identity. Thus every object is equivalent to a named point.

To separate the named points, define an ordinary category `Z_m` with objects `1,...,m`, arrows `0_(i,l)` for every ordered pair, and additional identities `1_i != 0_(i,i)`. Any composite involving a zero is the corresponding zero. Interpret each component `alpha_(j,x)` as `0_(x_s,x_t)`. Its naturality equations are equalities of zero arrows, so these are even pseudo transformations. Distinct objects in `Z_m` are not equivalent. The universal map to this model separates distinct named points of `M_Sigma`.

### 4.2 A separating model for noninvertible 2-cells

Use the one-point bicategory whose endomorphism category is finite pointed sets with wedge. Its monoidal unit `I` has one point. Put `s=S^0`, with one non-basepoint, and interpret every transformation component as `s`. For any tuple of 1-cells, define

\[
\lambda_{\mathbf u}:u_t\vee s\longrightarrow s\vee u_s
\tag{20}
\]

to collapse `u_t` to the basepoint and send the non-basepoint of `s` to the `s` summand in the codomain. This works for every arity and every pair of selected indices, including equal indices.

The verification is direct:

- At the tuple of units, the map is `id_s`.
- In the composite naturality pasting, every element from either target input is collapsed, and the distinguished element of `s` is retained. This is (20) for the composite tuple.
- Any pointed map sends the basepoint to the basepoint. Both paths around each naturality square collapse the target input and retain the distinguished element of `s`.

If `s_j != t_j`, take `u_(t_j)=s` and every other input equal to `I`. The comparison `s vee s -> s` is not invertible. If `s_j=t_j`, take the selected input equal to `s`; the comparison `s vee s -> s vee s` collapses one non-basepoint and is not invertible.

A strong model morphism preserves these comparisons up to invertible modification. Consequently the corresponding comparison in the initial model is noninvertible.

### 4.3 Classification

If `m=0`, the empty category is a model and is initial: every arity is positive, so every required operation has empty domain. If `r=0`, the initial model is the discrete category `G`.

If both are positive, Section 4.2 gives a noninvertible 2-cell in the initial model. Therefore

\[
\boxed{
\mu\Sigma\text{ is an }(\infty,1)\text{-category}
\iff
\mu\Sigma\text{ is an ordinary 1-category}
\iff m=0\ \text{or}\ r=0.
}
\tag{21}
\]

The equivalence between the first two properties is a fact about these particular initial models, not a general equivalence between the notions.

## 5. Exactly which homs are posets or sets

Here a hom is “a set” if it is equivalent to a discrete infinity-category. It is “a poset” if it is equivalent to the nerve of an ordinary partially ordered set.

| Signature and endpoints | `M_Sigma(g_i,g_l)` | Equivalent to a poset? | Equivalent to a set? |
|---|---|---|---|
| `r=0`, `i=l` | Terminal | Yes | Yes |
| `r=0`, `i!=l` | Empty | Yes | Yes |
| `r>0`, all `s_j=t_j`, `i!=l` | Empty | Yes | Yes |
| `r>0`, all `s_j=t_j`, `i=l` | Has a nonidentity 2-endomorphism | No | No |
| Some `s_j!=t_j`, any `i,l` | Nonempty; has a nonidentity 2-endomorphism | No | No |

When `m=0` there are no pairs of endpoints to classify.

For all-diagonal signatures, map the initial model to the discrete category on the named points, with every transformation the identity of its selected projection. A nonempty off-diagonal hom could not map there; hence these homs are empty.

At a named point `g_i`, choose a symbol and put `a=alpha_(g_i,...,g_i)`. Its naturality comparison with selected input `a` is a 2-endomorphism of `a a`. In the wedge model it differs from the identity. The two 2-cells cannot even be connected by an invertible 3-cell, because their images are distinct pointed functions. This rules out a poset hom.

Suppose instead that some selected pair is non-diagonal. For any `i,l`, choose a tuple `A` with selected source `g_i` and selected target `g_l`, and put

\[
p=\alpha_A:g_i\longrightarrow g_l.
\]

Let `A'` change only the selected source to `g_l`, and put `q=alpha_(A'):g_l -> g_l`. Naturality for the tuple arrow `A -> A'` whose source-coordinate arrow is `p` gives

\[
\delta:p\Longrightarrow qp.
\]

Naturality at `A` with target-coordinate arrow `q` gives

\[
\mu:qp\Longrightarrow p.
\]

In the wedge model, `delta` includes `s` into the first summand of `s vee s`, while `mu` collapses that first summand. Thus `mu delta` is the zero pointed map, whereas `id_p` maps to the identity of `S^0`. These are distinct endomorphisms in the homotopy category of the hom. Every hom in this case therefore fails to be a poset, and hence fails to be a set.

In particular, the entire initial model is locally posetal, or locally discrete, exactly in the trivial cases `m=0` or `r=0`.

## 6. Unbounded hom truncation

### 6.1 The signature

Take

\[
m=1,\quad r=1,\quad k=2,\quad s=t=1.
\tag{22}
\]

Write `M=mu Sigma`, `C=M(g,g)`, and `a=alpha_(g,g)`.

The second coordinate is selected by neither endpoint projection. Freeze the first coordinate at `g`. The restricted transformation is between two constant functors with value `g`. It therefore supplies a functor

\[
T:M\longrightarrow C,
\tag{23}
\]

where the infinity-category `C` is regarded as an (infinity,2)-category with only invertible 2-morphisms. On the first two dimensions it is

\[
T(y)=\alpha_{g,y},\qquad
T(u)=\alpha_{(1_g,u)}.
\tag{24}
\]

The fact that both endpoint functors are constant makes naturality in a 2-cell of `M` an invertible 2-cell of `C`. The full functor (23) is the constant-endpoint case of the Gray transformation, including its higher data: the fibre of the lax-arrow category over fixed endpoints is the hom infinity-category [R1, Remark 2.19].

Put

\[
e=T(a):a\longrightarrow a.
\]

Applying `T` to this 2-cell of `M` gives an invertible 3-cell

\[
\gamma_1=T(e):e\Longrightarrow e.
\tag{25}
\]

Iterate:

\[
\gamma_{n+1}=T(\gamma_n)\qquad(n\geq1).
\tag{26}
\]

Let `P=Map_C(a,a)`. The first cell is a loop at `e` in `P`. The next is a loop based at `gamma_1` in `Omega(P,e)`. Concatenating with `gamma_1`'s inverse identifies this based loop space with the loop space based at the constant loop, so it gives a class in `pi_2(P,e)`. Continue in the same way at each level: all cells being translated are invertible, and concatenation with their inverses gives the required equivalences of based loop spaces. Thus `gamma_n` gives a class in `pi_n(P,e)`. These choices are sufficient; no canonical choice is needed. We next prove that the classes are nonzero; their mere construction would not prove this.

### 6.2 A target that detects every dimension

Let `V` be the nonnegative chain complex

\[
V_0=0,\qquad V_n=\mathbb Z\ (n\geq1),\qquad d=0.
\tag{27}
\]

Let `X=DK(V)`, regarded as a space. Dold–Kan identifies its homotopy groups with the homology of `V` [R2, Theorem 1.2.3.7 and the discussion immediately preceding its proof]. Thus

\[
X\simeq\prod_{n\geq1}K(\mathbb Z,n),
\qquad \pi_nX\cong\mathbb Z\quad(n\geq1).
\tag{28}
\]

Define a second nonnegative zero-differential complex by `W_n=V_(n+1)`. The chain map `f:V -> W` with `f_0=0` and `f_n=id_Z` for `n>=1`, together with `DK(W) ≃ Omega X`, gives a pointed additive map

\[
F:X\longrightarrow\Omega X
\]

whose map `pi_n X -> pi_(n+1) X` is the identity between these copies of `Z`. Equivalently, using (28), the coordinate of `Omega X` in `K(Z,n)` is the coordinate of `X` in `K(Z,n)`; its `K(Z,0)` coordinate is zero. Choose a loop `b` representing `1` in `pi_1 X`.

Regard `X` as an infinity-groupoid and hence an (infinity,2)-category, with named point `0`. Define

\[
\alpha_{x,y}=\text{the loop at }x
                 \text{ obtained by translating }b+F(y).
\tag{29}
\]

This is a genuine family of loops, equivalently a map

\[
X^2\longrightarrow\operatorname{Map}(S^1,X)
\]

over `pi_1:X^2 -> X`. It is a homotopy from `pi_1` to itself. Thus it is a pseudo transformation, and also a lax transformation after the comparison from the Gray cylinder to the cartesian cylinder. All coherence is supplied by this single map of spaces.

Initiality gives a strong model morphism `h:M -> X`. Transport along its named-point comparison gives a functor on homs `H:C -> Omega X`. The strong operation comparison gives a coherent equivalence

\[
H\circ T\simeq K\circ h,
\]

where

\[
K:X\longrightarrow\Omega X,\qquad K(y)=b+F(y).
\tag{30}
\]

The images of the recursively constructed cells are

| Cell in `M` | Detected class in `X` |
|---|---|
| `a` | `1` in `pi_1 X` |
| `e=T(a)` | `1` in `pi_2 X` |
| `gamma_n` | `1` in `pi_(n+2) X`, for `n>=1` |

Each step applies the degree-shift map. Additive translation does not change these homomorphisms, and basepoint conjugations act trivially in this abelian target.

The induced map on the hom mapping space is

\[
P\longrightarrow
\operatorname{Map}_{\Omega X}(b,b)\simeq\Omega^2X.
\tag{31}
\]

For every `n>=1`, the image of the class constructed from `gamma_n` generates

\[
\pi_n(\Omega^2X)=\pi_{n+2}X=\mathbb Z.
\]

It follows that the source class is nonzero. Therefore

\[
\boxed{\pi_n(P,e)\ne0\text{ for every }n\geq1.}
\tag{32}
\]

In particular, `C` is not equivalent to an ordinary category. No finite categorical truncation of its mapping spaces is exact.

### 6.3 Extension and the precise implication

The same argument applies whenever `m>0`, every symbol has equal selected indices, and at least one symbol has arity at least two. Use its selected coordinate for `x` in (29), any unused coordinate for `y`, interpret all other symbols as identity transformations, and send all named points to `0`. It proves unboundedness in every diagonal hom of the initial model.

This establishes the allowed alternative in Question 1(b). It also rules out a uniform answer by ordinary monoidal categories or strict 2-categories. It does not claim a decision procedure distinguishing finite from infinite hom truncation for every other signature; such a procedure is not needed for the unboundedness alternative requested in 1(b).

## 7. Relation to the pseudo initial model

Let `M_lax` denote the construction above. Let `W` consist of its naturality 2-cells, closed under whiskering and composition. Form its localization at these 2-cells:

\[
L:M_{\mathrm{lax}}\longrightarrow M_{\mathrm{lax}}[W^{-1}].
\tag{33}
\]

This is a localization in dimension two. It preserves the named points and the existing 1-cells, and localizes the hom infinity-categories compatibly with composition.

The transformations descend to the localization by the following extension argument. Suppose `F,G:A -> Z` invert a family of 2-cells, and `eta:F => G` is lax. For each pair of objects `x,y`, its comparisons form an ordinary natural transformation between the functors

\[
\begin{aligned}
A(x,y)&\longrightarrow Z(Fx,Gy),\\
u&\longmapsto G(u)\eta_x,\\
u&\longmapsto\eta_yF(u).
\end{aligned}
\]

Both functors invert the selected 2-cells, because whiskering preserves equivalences. For an infinity-categorical localization, restriction

\[
\operatorname{Fun}(H[S^{-1}],D)\longrightarrow
\operatorname{Fun}(H,D)
\]

is fully faithful, with essential image the functors inverting `S` [R3, Section 2.2]. Therefore the natural transformation, including its higher data, extends in a contractible space of ways. Its compatibility with composition is a comparison in a functor infinity-category on products of homs. Such products are localized by the coordinatewise selected families, so the same fully faithful restriction extends that compatibility and every higher coherence. The argument also extends modifications.

Apply this argument with `A=M_lax^(k_j)`, `F=L pi_(s_j)`, `G=L pi_(t_j)`, and `eta=L alpha_j`. Both endpoints invert every coordinatewise member of `W`. Hence the whole transformation descends to `(M_lax[W^-1])^(k_j)`. Every tuple of 1-cells there has representatives from `M_lax`, and its descended comparison is the image of the corresponding member of `W`, or a conjugate by equivalences. It is therefore invertible.

Now let `B` be any pseudo model. Every strong map from `M_lax` to `B` sends every element of `W` to an equivalence. The underlying functor factors through (33). The same fully faithful restriction argument extends its strong operation comparisons and all their higher coherence in a contractible space of ways. Hence the mapping space of strong maps from the localization to `B` is equivalent to that from `M_lax` to `B`, which is contractible. Thus

\[
\boxed{
M_{\mathrm{pseudo}}\simeq M_{\mathrm{lax}}[W^{-1}].
}
\tag{34}
\]

This is the canonical universal construction relating the two initial models.

The pseudo initial model is an (infinity,1)-category. Indeed, take the subcategory with the same points and 1-cells and only invertible 2-cells. All pseudo transformations restrict to it, so initiality makes its inclusion an equivalence. This argument does **not** say that the pseudo initial model is always an ordinary 1-category. The target and dimension-raising proof in Section 6 also apply to pseudo models, so that assertion would be false. The binary `pi_1 => pi_2` case in the question is a special case of its own.

There is no strong model morphism `M_pseudo -> M_lax` when `m>0` and `r>0`. Choose any symbol and its component `a` at a tuple of one named point. In the pseudo model, the naturality cell at the tuple with selected target input `a` is invertible. A strong morphism would identify its image with the corresponding naturality cell in `M_lax`, up to invertible modifications and transport of `a`. Section 4.2 proves that cell noninvertible. This is a contradiction.

Consequently one cannot obtain the lax initial model by adjoining 2-cells to the pseudo initial model while retaining a structure-preserving inclusion. For the binary example, retaining the pseudo relation `e^2 ≃ e` already contradicts the pointed-wedge target. The conclusion concerns this precise proposed kind of construction; it does not purport to rule out every construction one might call a relaxation of a presentation.

## 8. The finite two-dimensional presentation and the binary guess

For comparison, the strict analogue has the finite 1-generators (10). For a symbol `j`, input coordinate `i`, tuple `x`, and generating arrow `b:x_i -> z`, put `x'=x[i:=z]`, let `v_i=b` and all other `v` coordinates be identities, and adjoin

\[
L_{j,i;\mathbf x,b}:
v_{t_j}a_{j,\mathbf x}
\Longrightarrow a_{j,\mathbf x'}v_{s_j}.
\tag{35}
\]

There are four cases: insertion at a selected source coordinate, deletion at a selected target coordinate, a crossing at a coordinate selected by both projections, and an update at an unused coordinate. Extend these comparisons to paths by the transformation composition law. Impose interchange of distinct input coordinates and naturality in every generating 2-cell in every input coordinate. Induction on composites gives all strict naturality and composition equations.

In the binary signature of Question 2, there is one 1-generator `a`, and the two elementary 2-generators are

\[
\delta:a\longrightarrow a^2,
\qquad
\mu:a^2\longrightarrow a.
\]

The strict equations reduce to

\[
\begin{aligned}
\mu(\mu\otimes1)&=\mu(1\otimes\mu),\\
(\delta\otimes1)\delta&=(1\otimes\delta)\delta,\\
\delta\mu&=(\mu\otimes1)(1\otimes\delta),\\
(1\otimes\mu)(\delta\otimes1)\delta&=\delta,\\
\mu(1\otimes\mu)(\delta\otimes1)&=\mu.
\end{aligned}
\tag{36}
\]

For example, the third equation equates the two factorizations of the input pair `(a,a)` into its separate coordinates. Naturality in `delta` in the source coordinate gives coassociativity, and naturality in `mu` there gives the fourth equation. Naturality in `mu` in the target coordinate gives associativity, and naturality in `delta` there gives the fifth equation. The remaining naturality equations follow under tensor products and composition.

In the actual infinity-categorical presentation, these are specified coherent comparisons, followed by the further comparisons from (5). They cannot simply be replaced by equalities without proving a truncation theorem.

Accordingly, the free **monoidal infinity-category** guess in Question 2 is correct when “subject to the lax-transformation laws” means the complete coherent structure specified by (5). It has a one-point delooping, and the mapping-space argument of Section 3 proves its universal property. The ordinary monoidal category defined just by (36) is its strict analogue. The argument here does not identify that strict analogue with the coherent binary hom. The main solution does not rely on making that additional identification: it answers Question 1(b) through the requested unboundedness alternative.

The two generators do not satisfy `mu delta = id_a`. In the wedge model, `delta` includes the first summand and `mu` collapses it, so their composite is the zero map. This rules out the proposed special-idempotent simplification directly.

### 8.1 Exact binary homotopy-category calculation

The strict category can be computed completely. Its objects are `a^n`, `n>=0`. It has only the identity at `a^0`, and no morphisms between `a^0` and a positive power. For `n,m>0`, its hom-set cardinality is

\[
\sum_{k=1}^{\min(n,m)}
2^{2k-1}\binom{n-1}{k-1}\binom{m-1}{k-1}.
\tag{37}
\]

Appendix A proves this by explicit normal forms and a faithful finite-set interpretation. Examples are `2`, `10`, `18` and `66` morphisms for `(n,m)=(1,1),(2,2),(2,3),(3,3)`, respectively.

This also computes the ordinary homotopy category of the coherent binary hom. To justify that statement, apply the local homotopy-category reflector `tau_2`, which replaces each hom infinity-category by its ordinary homotopy category. Its target is bicategories considered up to biequivalence. It preserves products: taking the homotopy category of a product of infinity-categories is the product of their homotopy categories. Its left-adjoint universal property implies preservation of colimits. It also satisfies

\[
\tau_2([1]\otimes B)\simeq[1]\otimes_2\tau_2 B.
\tag{38}
\]

Indeed, test both sides against an arbitrary bicategory `D` and use the Gray internal-hom adjunction. The lax-arrow category of `D` is a bicategory, so a functor from `B` into it factors uniquely through `tau_2 B`, with the same mapping space. This proves (38) by the universal property. Applying these facts to (5) gives the initial model in bicategories. Its one-point hom is precisely the ordinary monoidal category presented by (36), because the composition and naturality comparisons above dimension two have become equalities. Equivalently, it follows by factoring the universal map to each bicategorical model through `tau_2 M`.

Consequently (37) is the number of connected components of the binary mapping space `Map_C(a^n,a^m)`. It does not compute the higher homotopy groups of those components. Their contractibility, which would make the coherent binary hom an ordinary category, is not proved here.

## 9. Verification and answer ledger

The accompanying executable checks the pointed-wedge interpretation for every selected index pair at arities 1, 2 and 3, including diagonal pairs. It checked 14 unit laws, 6,894 composition instances, 111,642 naturality instances, 14 noninvertibility witnesses and 14 parallel-endomorphism distinctions. A separate exact symbolic verifier checks the binary normal forms, their generator updates and compositions; its output records its finite bounds. These checks validate the stated finite ranges. The initiality and unboundedness theorems are proved above, not inferred from finite tests.

| Obligation in the main question | Result |
|---|---|
| A uniform presentation for every projection signature | Equations (2)–(7), with all maps specified |
| Explicit objects and hom infinity-categories | Sections 2.2–2.3 and 4.1 |
| Proof of initiality for strong morphisms | Mapping-space proof in Section 3 |
| When the model is an (infinity,1)-category or ordinary 1-category | Exact criterion (21) |
| Which homs are posets or sets | Exact endpoint-by-endpoint table in Section 5 |
| Truncation levels, or proof that they can be unbounded | Explicit unbounded example and nonvanishing theorem (32) |
| Universal relation with the pseudo reading | Localization theorem (34), and obstruction to a strong reverse map |

The solution is an all-dimensional presentation with a proof of its universal property. It does not promise a finite normal-form algorithm for every hom; the unbounded example proves that a uniformly ordinary 2-categorical answer would be incorrect.

## References

**[R1]** Andrea Gagna, Yonatan Harpaz, Edoardo Lanari. *Gray tensor products and lax functors of (infinity,2)-categories*. Advances in Mathematics 391 (2021), 107986. [arXiv:2006.14495](https://arxiv.org/abs/2006.14495). [Author-hosted paper](https://www.math.univ-paris13.fr/~harpaz/gray-products.pdf). Relevant locations: Notation 1.21 for homs; Section 2 for the transformation convention; Theorem 2.14 and Corollary 2.15 for the tensor and colimits.

**[R2]** Jacob Lurie. *Higher Algebra*, 3 August 2012 version, Section 1.2.3. [PDF](https://people.math.harvard.edu/~lurie/papers/HA2012.pdf). Theorem 1.2.3.7 gives Dold–Kan; the homotopy-group calculation is stated in the discussion immediately preceding its proof.

**[R3]** Ulrich Bunke, Denis-Charles Cisinski, Daniel Kasprowski, Christoph Winges. *Controlled objects in left-exact infinity-categories and the Novikov conjecture*. [PDF](https://smf.emath.fr/system/files/filepdf/BUNKE_CISINSKI_KASPROWSKI_WINGES.pdf). Section 2.2, equation (2.2.2), states the Dwyer–Kan localization universal property in terms of functor infinity-categories.

All signature-specific classifications, the relative construction and its initiality calculation, and the unboundedness detector are proved in this document. The references provide the ambient Gray and Dold–Kan constructions used in those proofs.


## Appendix A. Binary normal forms

This note proves the strict monoidal presentation and its normal forms. It does **not** assert that the hom infinity-category of the coherent initial model is ordinary. An additional coherence theorem is required for that assertion.

Throughout, juxtaposition denotes tensor product and a displayed composite is read right to left. Put

\[
\delta=\lambda_{s,1}:s\longrightarrow s^2,
\qquad
\mu=\lambda_{1,s}:s^2\longrightarrow s.
\]

The strict presentation has the following five relations:

\[
\begin{aligned}
\mu(\mu1)&=\mu(1\mu), &(A)\\
(\delta1)\delta&=(1\delta)\delta, &(C)\\
\delta\mu&=(\mu1)(1\delta), &(F)\\
(1\mu)(\delta1)\delta&=\delta, &(D)\\
\mu(1\mu)(\delta1)&=\mu. &(M)
\end{aligned}
\]

Here `1` denotes the identity of the single generating object in the position indicated. Neither `mu delta = id` nor `(1 mu)(delta 1) = id` is a consequence.

## A.1. Why these are precisely the strict relations

For powers of the generating object write

\[
D_b:s\to s^{b+1},\qquad M_a:s^{a+1}\to s,
\]

with `D_0=M_0=id`, `D_1=delta`, and `M_1=mu`. Coassociativity and associativity make the iterated definitions independent of parenthesization. Every laxity morphism is forced to be

\[
\lambda_{s^b,s^a}=D_bM_a.
\]

The two factorizations of `(s^b,s^a)` in the product give (F), and its iterates. Naturality of `D` in `delta` gives (C); naturality of `M` in `mu` gives (A). Naturality of `D` in `mu` gives (D); naturality of `M` in `delta` gives (M).

Conversely these equations imply the product-composition law and naturality for every tensor word in `delta,mu`. For the two pure directions this is induction using (A),(C). The interchange between directions is induction using (F). Naturality on a generating `delta` or `mu` tensored with identities follows by moving that generator through the iterated splitting or merging; the only overlaps are (A),(C),(D),(M). Naturality is stable under tensor product and composition, so this proves it for every generated morphism. There are no morphisms involving the monoidal unit except its identity.

## A.2. Two idempotents

Define

\[
z=\mu\delta:s\to s,
\qquad e=(1\mu)(\delta1):s^2\to s^2.
\]

For each power `s^k`, let `z_i` apply `z` at the `i`th factor and let `e_i` apply `e` at factors `i,i+1` (one-based indices).

The five relations imply:

* Each `z_i` and `e_i` is idempotent.
* All `z_i` and `e_i` on `s^k` commute with each other.
* `e delta=delta`, `mu e=mu`.
* `(z 1)delta=delta z`, `(1 z)delta=delta`.
* `mu(z 1)=mu`, `mu(1 z)=z mu`.

The first identity follows, for example, from

\[
z^2=\mu\delta\mu\delta
=\mu(\mu1)(1\delta)\delta
=\mu(1\mu)(\delta1)\delta
=\mu\delta.
\]

For completeness, the only non-disjoint idempotent commutations and merge-link slides have the following explicit derivations. In this table a positive integer `i` denotes a split at position `i`, a negative integer `-i` a merge at position `i`, positions are one-based, and words are read **left to right**. `T` denotes tensor interchange. The arity at each step determines the tensor identities. Each arrow is an instance of the indicated relation.

| Identity | Derivation |
| --- | --- |
| `e^2=e` | `(1,-2,1,-2) --T--> (1,1,-3,-2) --C--> (1,2,-3,-2) --M--> (1,-2)` |
| `z_1 e_1=e_1 z_1` | `(1,-1,1,-2) --F--> (1,2,-1,-2) --C--> (1,1,-1,-2) --T--> (1,1,-3,-1) --T--> (1,-2,1,-1)` |
| `z_2 e_1=e_1 z_2` | `(2,-2,1,-2) --T--> (2,1,-3,-2) --T--> (1,3,-3,-2) --A--> (1,3,-2,-2) --F--> (1,-2,2,-2)` |
| `e_1 e_2=e_2 e_1` | `(1,-2,2,-3) --F--> (1,3,-2,-3) --T--> (2,1,-2,-3) --T--> (2,1,-4,-2) --T--> (2,-3,1,-2)` |
| Move the preceding link across a merge | `(1,-2,-2) --A--> (1,-3,-2) --T--> (-2,1,-2)` |
| Move the following link across a merge | `(2,-3,-1) --T--> (2,-1,-2) --F--> (-1,1,-2)` |

Tensoring these derivations with identities covers every position. They can also be regenerated by `equational_paths.py`.

For `e^2`, the displayed derivation commutes independent steps, uses (C), and then applies (M). For the commutation of adjacent `e_i,e_{i+1}`, use (F) on the unique shared factor and tensor interchange on the two exterior factors. Commutation of a neighboring `z_i` and `e_j` follows by the same calculation using (C) or (A); disjoint positions commute by tensor interchange.

When a merge is moved left across these commuting idempotents, the idempotent on the left merged factor and the link between the two merged factors disappear. The idempotent on the right merged factor becomes the idempotent on the result. Links to the preceding and following factors become the corresponding links of the result. This is the collection of typed versions of the last three displayed identities and the adjacent-link calculation.

## A.3. Normal forms

For positive integers `n,m`, a normal form is determined by:

1. an integer `1 <= k <= min(n,m)`;
2. positive ordered partitions `n=n_1+...+n_k`, `m=m_1+...+m_k`;
3. bits `epsilon_1,...,epsilon_k`;
4. bits `tau_1,...,tau_(k-1)`.

Its morphism is

\[
\left(\bigotimes_{i=1}^kD_{m_i-1}\right)
\left(\prod_{i=1}^kz_i^{\epsilon_i}\right)
\left(\prod_{i=1}^{k-1}e_i^{\tau_i}\right)
\left(\bigotimes_{i=1}^kM_{n_i-1}\right).
\]

The two products of idempotents may be evaluated in any order.

### Existence: an explicit induction on a word

Start from the identity normal form and append one split or merge at a time.

Appending a split in output block `i` increases `m_i` by one, by (C).

Appending a merge has three cases.

* Its inputs lie in the same output block. Decrease that block's length by one. If the merged pair starts at the first output of that block, set its `epsilon_i` to one; otherwise its bit is unchanged. These are the identities `mu_0 D_l=D_(l-1) z` and `mu_j D_l=D_(l-1)` for `j>0`.
* Its inputs straddle two output blocks, and the left block has length greater than one. Decrease the left block's output length by one and set the intervening link bit `tau_i` to one. The local residual is exactly `e_i`.
* Its inputs straddle two output blocks, and the left block has length one. Use (F) to move the merge before all splittings of the right block; move it left across the idempotents using the identities above. Merge the two input blocks, remove the left output block, retain the right block's output length and `epsilon` bit, discard their internal link, and retain the exterior links.

These are all cases. This proves that every word equals a normal form using the five relations, without assuming confluence of an unstated rewriting system.

## A.4. A faithful model proving uniqueness

Let `X` be a set with at least two elements. In the cartesian monoidal category of sets let

\[
S=X\times X\times\{0,1\}.
\]

Write its elements `(L,R,b)` and define

\[
\begin{aligned}
\mu((L,R,b),(L',R',b'))&=(L,R',b'),\\
\delta(L,R,b)&=((L,R,b),(R,R,0)).
\end{aligned}
\]

Direct substitution verifies all five relations. These formulas give

\[
z(L,R,b)=(L,R,0)
\]

and

\[
e((L,R,b),(L',R',b'))=((L,R,b),(R,R',b')).
\]

For a normal form, let `a_i=n_1+...+n_i`, with `a_0=0`. Its output consists of `k` consecutive runs of lengths `m_i`. Every output in run `i` has right coordinate `R_(a_i)`. At the first output of this run:

* the left coordinate is `L_1` if `i=1`;
* for `i>1` it is `L_(a_(i-1)+1)` when `tau_(i-1)=0`, and `R_(a_(i-1))` when `tau_(i-1)=1`;
* the bit is `b_(a_i)` when `epsilon_i=0`, and zero when `epsilon_i=1`.

Every later output of the same run is `(R_(a_i),R_(a_i),0)`.

Different normal forms give different functions. The sequence of right-coordinate projections determines `k`, the input block endpoints `a_i`, and output run lengths `m_i`. The first left coordinate of each later run determines its link bit, since `L_j` and `R_j` are independent input coordinates. The first output bit of each run determines its `epsilon` bit. Each pair of distinct coordinate projections can be distinguished already with `X={0,1}`.

Consequently the normal forms are unique, and this eight-element-set model is faithful on every hom set of the presented category.

## A.5. Hom sets and strict initiality

The ordinary strict monoidal initial category has objects `0,1,2,...`, tensor given by addition, and

\[
|\operatorname{Hom}(n,m)|=
\sum_{k=1}^{\min(n,m)}
2^{2k-1}\binom{n-1}{k-1}\binom{m-1}{k-1}
\quad (n,m>0).
\]

There is exactly one morphism `0 -> 0`, and no morphisms `0 -> n` or `n -> 0` when `n>0`.

For example:

| `n,m` | Number of morphisms |
| --- | ---: |
| `1,m>0` | 2 |
| `n>0,1` | 2 |
| `2,2` | 10 |
| `2,3` or `3,2` | 18 |
| `2,4` or `4,2` | 26 |
| `3,3` | 66 |

The canonical laxity morphism `lambda_(s^b,s^a):s^(a+1) -> s^(b+1)` has `k=1`, no link bits, and its sole `epsilon` bit equal to zero.

The presentation and its naturality proof show strict initiality. For strong monoidal morphisms into an ordinary monoidal category, transport to a strict monoidal category and evaluate the generators; the monoidal coherence isomorphisms give the equivalent strong presentation. Section 8.1 applies this presentation to the ordinary homotopy category of the coherent initial hom.

## A.6. Limit of the normal-form calculation

The strict calculation identifies the candidate ordinary category and its normal forms. It cannot, by itself, identify the coherent initial hom infinity-category with the nerve of this category. For that one must prove that each space of coherently related expressions with a fixed normal form is contractible, and that the Gray naturality and composition data furnish the necessary higher compatibilities of the normalization.

In particular, counting strict normal forms, checking the five relations in concrete models, and proving ordinary confluence do not independently establish the vanishing of higher homotopy groups of mapping spaces. A recursive relative Gray-cylinder construction remains the valid unconditional coherent presentation until that extra coherence theorem has been supplied.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified.** Evidence archive `tools/researcher-checks/lax-squash-initial-model-evidence.zip` (both programs re-run, pass).

1. **Presentation and initiality (§§2–3):** the transfinite construction X_{n+1} = X_n ⊔_{A_n} C(X_n), C(X) = ⊔_j [1] ⊗ X^{k_j}, colimit M_Σ, is the standard free-algebra construction for an operation with boundary; the one-step mapping-space equivalence (15) and the passage to the colimit (18) are correct (C and D preserve sequential colimits because Gray tensoring preserves colimits separately and finite powers preserve sequential colimits).
2. **Criterion (21):** μΣ is an (∞,1)-category iff a 1-category iff m = 0 or r = 0. The pointed-wedge model (λ_u : u_t ∨ s → s ∨ u_s collapsing u_t) is a lax transformation for every arity and index pair, including s_j = t_j, and its cell at the input s is non-invertible. Checked by hand for the binary cases; the program checks arities 1–3.
3. **Hom table (§5):** off-diagonal homs empty for all-diagonal signatures (map to the discrete model); otherwise every hom between named points has a non-identity 2-endomorphism (μ ∘ δ maps to the zero pointed map). Correct.
4. **Unbounded truncation (§6):** for α : π₁ ⇒ π₁ on B², freezing the first coordinate gives T : M → M(g, g), and the target X = DK(V) with α_{x,y} = b + F(y) detects γ_n in π_{n+2}X. Argument read; correct. So the hom truncation level can be unbounded; the question's 1(b) alternative.
5. **Pseudo model as localization (§7):** M_pseudo ≃ M_lax[W⁻¹], W the naturality 2-cells; no strong map M_pseudo → M_lax when m, r > 0. Correct (fully faithful restriction along localizations of homs).
6. **Binary case (§8):** the bicategorical truncation τ₂ of the binary hom is the strict monoidal category presented by δ : a → a², μ : a² → a with the five equations (36); hom-set counts (37) proved by normal forms (Appendix A, program re-run). Whether the components of the coherent binary hom are contractible (so that End(g) is a 1-category for π₁ ⇒ π₂) is **not** settled; μδ ≠ id.

**Consequences.** F11e(c): answered. For the lax directed squash (one point, α : π₁ ⇒ π₂) Idem is the localization of the initial model at its naturality 2-cells (§7); the initial model itself is not a 1-category in the (∞,2) sense (non-invertible 2-cells), with homotopy-category hom given by (36)–(37); the diagonal variant has homs of unbounded truncation. Nothing in the kernel depends on the remaining truncation question for π₁ ⇒ π₂, so no follow-up prompt (rule of 2026-11-20); recorded as a closed-with-remainder item.
