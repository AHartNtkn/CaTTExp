# Which strict laws can a Gray-enriched CaTT absorb: the remaining readings of the wide relation, and return algorithms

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
- I_j: interchange along j-cells, in whiskering form: for j-composable cells a, b of dimension > j, (a ∗ⱼ s b) ∘ (t a ∗ⱼ b) = (s a ∗ⱼ b) ∘ (a ∗ⱼ t b), with s, t the source and target one dimension below and ∘ composition along them, together with the analogous laws for cells of unequal dimension. In the *immediate reading* the unequal-dimension law is imposed only at the cut k = min(dim a, dim b) − 1, using the iterated k-faces of the higher cell. In the *all-cuts reading* it is imposed at every smaller common cut too.

Write **I⁺** for the family I_j with j ≥ 1 (interchange inside a hom) and **I₀** for interchange along 0-cells (across objects). For a set S of laws, **≈_S** is the smallest congruence on terms and types, stable under well-typed substitution (Γ ⊢ σ : Δ), containing:
- (i) w ≈ w′ for all words w, w′ over a pasting context that are equal in the free algebra (globular set with composites and identities) satisfying exactly the laws in S;
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted, at every tuple σ that is well typed in the theory in which the application is formed (so also tuples typed only by conversion). Call this the *surface reading* of (ii). The *kernel reading* restricts (ii) to tuples σ with Γ ⊢ σ : Δ in CaTT_G itself.

In (i) the two words need not have literally the same type: for example (f ; g) ◁ β ≈_{A} f ◁ (g ◁ β), although their sources (f ; g) ; h and f ; (g ; h) differ. Write **≈ʳ_S** for the smaller relation in which (i) and (ii) are restricted to *raw-parallel* words: words that are each well typed in CaTT_G itself (not only by conversion) and whose types are syntactically equal. The typing restriction matters: if words typed only by conversion were admitted, (c ∗₁ 1_v) ; 1_t and 1_{s;1_v} ; c would be raw-parallel and equal, giving the wide unit law c ∗₁ 1_v ≈ c. Then ≈ʳ_S ⊆ ≈_S. Raw-parallel instances of A and U include rebracketing a top composite, removing a unit factor from a top composite, and 1ₓ ▷ (a ; b) ≈ʳ (1ₓ ▷ a) ; (1ₓ ▷ b), where 1ₓ ▷ – is whiskering by an identity 1-cell and both sides equal a ; b by U. The laws (f ; g) ▷ c = f ▷ (g ▷ c) and 1ₓ ▷ c = c for a single whiskering are not raw-parallel; only ≈_{A,U} contains them.

**Conservativity.** CaTT_G + ≈_S is CaTT_G with the conversion rule "from Γ ⊢ t : A and A ≈_S B infer Γ ⊢ t : B". It is *conservative in Γ* if every CaTT_G-type over Γ inhabited in CaTT_G + ≈_S is inhabited in CaTT_G.

## 2. What is known

All results below are for the variable form of the coherence case. Items 1–8 are proved (unpublished; the earlier round is available at a permanent link: <https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md>).

1. **I₀ is never conservative**: over ΣD¹ ∨ ΣD¹, the directed Gray square converts to its reverse, which CaTT_G leaves empty (dimension 3).
2. **Wide units with any inner interchange fail.** For every j ≥ 1, the wide relation ≈_{U, I_j} (and so every wide S ⊇ {U, I_j}) is not conservative. The failing context is the j-fold suspension of a globe with one scalar a : 1_x → 1_x. The failing type is E(a, a) → 1_{a;a} in dimension j + 4, where E is a binary writing of the Eckmann–Hilton braid. The conversion uses the wide unit law c ▷ 1 ≈ c, whose two sides are not raw-parallel. Separation is by a model of the raw kernel in which cells of dimension j + 2 are lists of colours and cells of dimension j + 3 are colour-preserving bijections.
3. **Wide A,U is conservative** in every finite context and every dimension. The proof is a rank induction with a separate coloured operad for each composition cut and functorial gap subdivisions, rectified by Berger–Moerdijk (*Resolution of coloured operads and rectification of homotopy algebras*, arXiv:math/0512576), returning along spans of raw globular trivial fibrations.
4. **Rank bound.** If the least exchange present is I_j and I₀ is absent, types through dimension j + 3 need only the A,U equations. So every such surface is conservative through dimension j + 3.
5. **Classification of the wide relation**, under the surface reading of (ii) and the immediate reading of exchange: the maximal conservative sets are {A, U}; {A, I_j} for each j ≥ 1; and the inclusion-maximal sets J of positive exchange cuts (without A or U) that contain no triple a < b < c = b + 1. The negative cases without units are {A, I_a, I_c} (0 < a < c) and {I_a, I_b, I_c} (a < b < c = b + 1). They use (ii) at a tuple typed by conversion.
6. **Image equality.** Full 𝔉-image equality is conservative in every finite context through dimension 3, and in every dimension exactly at the contexts where the strictification unit of the free CaTT_G-algebra is a homwise weak equivalence. It fails in dimension 5 at the suspended scalar context.
7. **Over plain CaTT**, every *raw-parallel* ≈ʳ_S with S ⊆ {A, U, I} is conservative in every finite context and degree (rank induction with a span of raw globular trivial fibrations at each rank; unpublished).
8. **No composable generators.** Let Γ be a finite computad in which no object is both the 0-source of one generator and the 0-target of a generator (possibly the same one). Then for every S ⊆ {A, U, I} the raw-parallel ≈ʳ_S is conservative over CaTT_G at Γ in every dimension, in both forms of the coherence case. This covers every suspension ΣΛ, including the context of item 2. So a raw-parallel counterexample must contain two generators composable along an object, or one generator composable with itself (a loop, or a cell on an identity 1-cell).

9. **Raw-parallel over CaTT_G.** Every raw-parallel ≈ʳ_S with S ⊆ {A, U} ∪ {I_j : j ≥ 1} is conservative over CaTT_G in every finite context and dimension, in the variable form. The proof is item 7's rank induction, with two changes. Distribution under an identity whisker, 1ₓ ▷ (a ; b) = (1ₓ ▷ a) ; (1ₓ ▷ b), is an extra equal-rank equation. A whisker by a non-identity 1-cell is an identity-preserving operation, which becomes a functor when a substitution sends the 1-cell to an identity. Lifting is used only on pasting contexts and finite globular sets (unpublished; checked twice). So the raw-parallel classification is complete: exactly the sets without I₀ are conservative.

## 3. Questions

**Q1 (main).** For the wide relation, settle the two cases item 5 leaves:
- (a) under the **kernel reading** of (ii), are the no-unit sets {A, I_a, I_c} and {I_a, I_b, I_c} (c = b + 1) conservative?
- (b) under the **all-cuts reading** of unequal-dimension exchange, which sets of three or more positive cuts, without A or U, are conservative? (Sets containing a triple a < b < c = b + 1 already fail, since the all-cuts relation contains the immediate one. The other rows of item 5, and all sets of one or two cuts, are the same under both readings.)

Answer Q1 by one argument covering both readings if possible, together with a statement of how the classification depends on the reading in general.

**Q2.** For each raw-parallel S of item 9, and each wide S that is conservative by item 5 or Q1, an algorithm that returns a CaTT_G term from a CaTT_G + ≈_S derivation, with a bound better than proof enumeration if possible.

## 4. What counts as an answer

A proof or counterexample in every finite context and every dimension. Small cases only as supporting evidence. State which coherence form (variable or full support) each result uses.

---

## Researcher response, part 1: raw-parallel conservativity and return (filed 2026-12-22)

### Raw-parallel word conversion over the Gray kernel

#### Result and proof inputs

**Raw-parallel conservativity (item 9).** Every subset of $\{A,U\}\cup\{I_j:j>0\}$ is conservative for the variable rule, on all finite computads in all degrees. This includes the all-cuts reading and surface instances of (ii). There is no least failing dimension. The larger presentation used in the proof even covers every pair of literally parallel words with the same Gray value on their pasting tree. This assertion is about **words**. It does not assert return for arbitrary equal-image terms on a computad.

**Q2.** Section 6 gives a terminating witness-return algorithm. At each finite budget it saturates all top-rank proofs by a linear-time Horn calculation. The general certificate-size bound is recursive.

Use the following previously established inputs, with the indicated scope.

* The [wide Gray answer](https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md), part on A,U §§2, 5–8, supplies the variable-form raw model structure, left properness, positional comparison on globular generators and the matching-space return. Write $H$ for free raw algebra, $F$ for free strict Gray algebra with raw reduct. In particular $H(P)\to F(P)$ lifts globes at specified boundaries for finite **globular sets** $P$. All raw algebras are fibrant. Use the globe cylinder and the rigid-target test for the free strict Gray tree as in the raw model inputs there.
* Use [round 2](https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-conservativity-r2-2026-11-25.md), Responses 227 and 230, for the mixed-cylinder construction and padding method. Use [round 3](https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-conservativity-r3-2026-11-27.md), Responses 2–5, for the flag, diagram and rigidification lemmas. Below I specify the modification to the sorted theory, its resolutions and the comparison on all substitutions. The ordinary CaTT conclusion alone would not justify the change of kernel.

For Q1 see [the wide cases](#researcher-response-part-2-the-wide-cases-filed-2026-12-22).

Two choices simplify the proof. We **may impose extra equations in an intermediate model**. In particular use functorial unary whiskering, including distribution for nonidentity arrows. For an identity coefficient the distribution equation is already required by U on the two raw-parallel endpoints, as observed in [the independent check](../../archive/reviews/raw-inner-interchange-gray-2026-12-22.md) §2. Taking all coefficients together avoids a change of operation when a substitution sends an arrow to an identity. And use the simplicial resolution of a moving disc, which is a trivial extension at each parameter vertex. There is no requirement of strict-image fullness on a computad of orientals in adjacent homs.

#### 1. An auxiliary theory

Write $D_N$ for the raw theory with the following equations through rank $N$. As usual in the intermediate theory, take equations at all matching tuples, and allow generic head types formed with the preceding conversions. At rank $r$ write a semicolon for composition at $d=r-1$.

1. Temporal composition and identities obey the category laws.
2. For $0<j<d$, the equal-rank product $F_j$ preserves composition and identity jointly,
$$
 F_j(a;b,c;e)=F_j(a,c);F_j(b,e),\qquad
 F_j(1_x,1_y)=1_{x*_j y}.
$$
3. For $r\ge2$, each **single** left or right whisker $W_f$ by a fixed arrow is a unary functor,
$$
 W_f(a;b)=W_f(a);W_f(b),\qquad W_f(1_x)=1_{W_f(x)}.
$$
Here $W_f(x)$ at $d=1$ is the corresponding binary arrow composite. The object function always uses the designated lower operation. At rank $r$ a whole arrow $f$ is a coefficient, even if it is composite or an identity. Impose no action law relating the functors of different coefficients, no equality $W_{1_x}(a)=a$, and no equation commuting the left and right actions. In particular no binary functor of two varying arrows across an object is used at rank two.

All three clauses preserve the generic Gray value. For the last one, enriched composition restricted to a fixed object of one hom is a strict functor on the other hom. This does not commute the two paths in a Gray square. Every displayed equation has the same written outside faces on both sides. Closing under congruence in generic head types uses the same binary or unary constructor for its entire generic type class. The different independent profiles are distinguished by the ranks, order and cut of their two discs. There is no rank-$r$ equation with a new consequence at a lower face. One can form the free algebras in rank order, then freely interpret the higher heads with their prescribed faces.

### Positional comparison

For $W=D_N$ and finite globular $P$, the maps
$$
 H(P)\longrightarrow W(P)\longrightarrow F(P)
$$
are raw weak equivalences and the second lifts globes at prescribed boundaries. Here and later $W(P)$ includes all ranks. We detail the verification needed to use the wide answer's positional lemma.

Project into the free ordinary strict category. A generic head uses its whole ordinary position tree by the variable rule and the projection of a total. Position trees compose by substitution. An expression thus lifts uniquely along a globular relabelling once the lift of its ordinary labelled positions is given. At a head split that lift along the substitution of its argument trees. Their shared lower faces agree by the same assertion one dimension lower. For passage to classes one must check transport of equality proofs. In a temporal law this is the same string, with an empty segment on a unit. In a positive grid it is the same two columns with the same temporal subdivisions. In the unary composition law it is **one** stationary arrow beside a subdivided moving column. On the distributed side both appearances of that arrow are the very same sublabelling on the common temporal face. This holds for a compound label by first splitting its full position tree. Thus lifting in the reverse direction really permits factoring out the coefficient. The two identity laws keep exactly the lower positions. These checks apply also after further substitution by the cartesian multiplication of ordinary position trees. Congruence lifts in the affected subtuple, and equality of generic types stays internal to the bound arity. This proves the lifting assertion by induction on formation and equality, including conversions.

On a tree, parallel equal-image expressions consequently restrict to the same positional subtree and remain parallel there. Each uses the whole subtree, so the variable-form comparison in either direction has identity value. To lift a strict cell first take a raw representative and correct its faces successively from low to high by these comparisons, using a left and a right whisker at each changed cut on all higher faces. The value stays fixed. For arbitrary globular $P$ first unfold the strict cell to its ordinary position tree. The cartesian projection of Gray positions and the lifting calculation give the prescribed faces there, agreeing on common faces. Apply the tree result and relabel. This is precisely the prescribed-boundary argument of the wide answer, including faces that were constructed using conversion. Two-out-of-three gives the first equivalence. No such projection property for compound attaching maps of the query is used.

#### 2. Interpreting the generator equations

Pad a mixed product at a **positive** cut to the larger rank by iterating identities on the smaller operand. Keep cut-zero whiskers unary. Interpret identities, arrow products and equal-rank products directly. This is globular since the face of a padded operand one rank above it is the operand itself, and further up its face has one fewer padding identity. The interpreted generic Gray value is unchanged.

**Word lemma.** On a pasting tree let two words of rank $r\le N$ have the same literal source and the same Gray image, with the same written type as in (i). Their readings in $D_N$ agree.

At rank one this is the edge path. At rank two use the common literal source tree of arrows, retaining all identities, parentheses and left/right positions. A step changes a variable leaf by a generating 2-cell, carried up by the single whisker at each ancestor with the actual current sibling. No step can move an identity leaf. Read a word as a sequence of such steps. An identity gives the empty sequence, a temporal product concatenates, and an outside whisker is distributed along the sequence by clause 3. Updating the indicated leaf gives the next literal arrow tree. This last assertion follows directly by induction, since an arrow variable in a pasting tree has variable ends and the two faces of a whisker have the same outer product.

The **ordered** sequences agree. In a hom $\nu(\lambda\Theta_{i+1}\otimes\cdots\otimes\lambda\Theta_j)$ the relevant cells are paths of degree-one tensor atoms. Each step moves one factor along a generating edge, leaving the other vertices fixed. The degree-one chain and starting vertex determine the order. For example number the ordered objects in each factor consecutively. Each edge increases the sum by one, so sort the occurring atoms by the sum at their source. The first-dimensional generators of a pasting tree run between consecutive objects. A common source has just one nonidentity leaf per traversed column, so each step is located uniquely even with inserted units. Reading the same steps from the same tree now gives the same unary strings. Projecting to the ordinary cartesian image **in this rank** would lose the order.

For $r\ge3$ use the ordinary projection. The literal source of rank $d$ has fixed variable leaves of degree $d$, with lower subtrees stationary. An active leaf has a path of generating $r$-cells. The paths are unique from the projected value and the initial positions because in the ordinary globular tree the $d$-positions are separate slots, each with its directed string of next generators. More explicitly, descend the iterated hom columns to degree $d$ in the position tree. A nonidentity $d$-leaf occupies one such slot. Parallel replacements at that slot follow the consecutive vertices of its next string. The projected $r$-chain records its generating steps. This is the ordinary leaf calculation of Response 230 applied to the projected **word**, before any relabelling. At cut zero a whisker projects to a product with an identity-padded stationary coefficient. It contributes no extra active leaf. In these ranks its arrow coefficient has degree strictly below $d$.

Read the paths up that fixed source. At a positive product combine the two readings by $F_j$, using identities on padded stationary operands. At a cut-zero node with an active child use the indicated unary functor. An entirely stationary subtree gives the identity on its interpreted value. To verify this prescription, induct on the word. The identity clauses give empty paths, a spatial constructor gives its displayed operation, and at a temporal seam the literal intermediate tree is the same with only the active leaf labels updated. The binary and unary composition laws concatenate the leaf paths there. Hence the readings agree. The proof neither changes the depth of a whisker at the literal source nor requires a functor that exchanges movements in adjacent homs.

### Heads and the original boundary

Interpret a head first on its generic tree, after interpreting its type. For a standard binary profile at the interpreted standard type use the designated reading above. For a strict identity with equal interpreted faces use the identity there. Otherwise take the head at the interpreted type. The standard independent binary profiles have distinct strict faces. All choices preserve strict tags and the variable support condition by §1. They depend only on the interpreted type and arity. Apply them to the translated tuple. The lemma proves (i), since all the proposed laws are Gray-sound. For (ii) the interpreted words already agree on the tree, so the identity choice works even at surface-only tuples. Use $N$ large enough to cover the finite derivation, including all its equality certificates. Equivalently one can first interpret into $D_\infty$ and keep the finitely many ranks used.

For precision, the raw action of this interpretation can differ from the original on an old type. Use the mixed cylinder of Response 227. Glue globe cylinders to $J_P$ on a tree, and put $K_P=J_P\amalg_{H(P)}W(P)$ at the right end. The map to $F(P)$ is a weak equivalence by §1 and the one-end trivial cofibration, hence a trivial fibration by the rigid strict-tree test (all reversible cells there are identities). At a raw head prescribe its original left value, translated right value and the already lifted proper faces. Lift the two-end latching map against $K_P\to F(P)$ over the common strict tag. Extend on the right by freeness. Substitution glues the cylinder maps and composes the right $W$-maps. For a $W$-algebra $Y$, labels $K_P\to Y$ that are $W$-maps on the right are exactly labels $J_P\to Y$, by unique free extension. They form the middle raw algebra between the original and translated actions. Both projections lift at exact boundaries by the one-ended globe cylinder cofibrations and raw fibrancy. Thus return to $W$ is at the written query, including every occurrence in the telescope.

#### 3. The rank step and its flags

Fix $r\ge2$, $d=r-1$, $W=D_{r-1}$, $V=D_r$ and a $W$-algebra $Y$. Hold its data through $d$ fixed. At each exterior (the boundary of a $d$-cell), the $d$-cells are objects of a temporal category. The sorts for arrows are the parallel pairs of these objects. The rank-$r$ theory consists exactly of these categories, the binary functors of §1, unary functors indexed by side and actual arrow coefficient at the appropriate exteriors, and free operations on fixed arrow sorts for every other generic head class at fixed lower arguments. This includes nullary operations. A top slot is maximal. No converted lower expression can refer to it by the arity-height bound.

Here is the extension of the flag lemma to these sorts. A row is a list of nonempty factors, with the empty row at its actual object. A factor is a variable, an opaque application with its ordered argument rows, or a box labelled by a functor with one or two component rows. Contract an all-empty box to its output identity. Merge touching boxes only if the labels and all component seams agree. Concatenate their components recursively.

These are free normal forms. A merge retains its outside component faces. Overlapping merges have the same label and the same matching triple of each component, so join by associativity inside. Contracting an empty box next to a merge gives the same result by the component units. Interior reductions leave the same reduced components by induction. Equivalently concatenate reduced rows by the single touching merge if possible, recursively in smaller depth. No exterior neighbour newly matches a nonempty merged box. This operation is associative by the triple check and has the free universal property by evaluation. A unary box retains its label even when the object map identifies two inputs.

Give a variable or opaque edge one event, a box the disjoint union of the component orders, and a list their ordinal sum. A factorization of a given arrow corresponds to a flag of ideals of this poset. For a binary split there is either a row boundary or the unique touching merge. In the latter case split inside each component recursively, reconstructing a stationary part by the identity at its own seam. Conversely every ideal gives just such splits. An internal split of a positive unary box is exactly an internal split of its sole component. Iteration gives the flags, including repetitions. This also proves that the simplex of a one-box total recovers its complete component flags. For an identity total the flags are constant.

Use quasicategories $T$ with the prescribed object sets, simplicial functor operations and opaque operations on fixed-endpoint arrow spaces as in Response 4. Over a finite sorted list $A$ write $C_A$ for its free temporal categories. Require a parameterized labelling $\Delta^m\times NC_A\to T$ to use these operations on all boxes and opaque edges, with objects fixed. Restriction to generating edges is a trivial Kan fibration. Indeed filter by depth (maximum for a list, one more for a nonempty constructor with arguments). Prescribe opaque edges and the whole nerves of the functor domains from lower depth. Their common prescriptions agree by flag recovery, including on stationary objects. A factor of an old arrow has at most its depth. The missing totals are serial rows of at least two positive factors. In increasing event count attach their ideal nerves along the chains missing bottom or top. To check inner anodyneness, choose a minimal event with a successor. Such an event exists in the first positive factor of the serial row. Collapse the proper nonempty ideal poset to a point by adjoining this event to each ideal missing it, in decreasing size, then using the resulting least element. The enlarged ideal is still proper since the successor is absent. Cone each reversed elementary collapse with bottom and top after the initial long-edge triangle. The missing faces are inner. Relative to parameter boundaries these give the same extensions by the inner horn product lemma. This proves the assertion even at coincident labels. Pullback of labellings is strictly natural under sorted substitutions, regardless of depth changes. The many-sorted rigidification argument of Response 4 therefore gives a zigzag to the evaluation on a strict simplicial sorted algebra $N$ with Kan sorts.

#### 4. Realizing and comparing the operations

Here are the raw inputs to that construction. The details about the indexing of the comparison are important for using a strict rank inside a higher attaching map.

**Rows.** Under the exterior boundary resolve the strict $d$-fold suspended ordinal $A^m$ by a Reedy cofibrant $U^\bullet$ with a Reedy trivial fibration to $A^\bullet$. Use the raw $d$-disc in degree zero and insert the raw $r$-disc at degree one before the matching factorization, with degeneracy the actual identity. These suspended rows have just one active hom. The disc inclusion at one is a trivial cofibration by §1 for raw trees. For the spine maps insert the discs into the spine and compare the temporal tree to the strict row. Two-out-of-three gives the same conclusion. The spine lemma gives the inner horn lifts of Response 4. Thus labels of $U^\bullet$ in $Y$ at fixed exterior form the required quasicategory, and raw fibrations give inner fibrations at fixed exteriors.

**Functor templates.** For the binary functors use $G^m=U^m\vee_j U^m$, $j>0$. For a right whisker use
$$
                   G^m=U^m\vee_0 H(D_1)
$$
and reverse the order for a left whisker. The coefficient panel is constant. Each diagram maps to the strict Gray tree on the indicated rows and coefficient by a levelwise weak equivalence. Indeed the free corresponding raw tree includes by trivial cofibrations on spines and the composite is the raw tree comparison. The canonical map on the strict side from the row is the diagonal for a positive cut, and composition with the distinguished arrow in the unary case. The latter exists cosimplicially since the stationary hom contributes the tensor unit. For $m=0$ it reads the specified object product. There is no strict diagonal across two moving homs.

Under the written output exterior factor the map to strict trees as a Reedy trivial cofibration $G\to\widehat G$ and a Reedy trivial fibration. Lift from $U$ over the indicated strict map prescribing the actual raw product at degree zero. Labels of $\widehat G$ restrict to those of $G$ by a trivial Kan fibration by relative latching. Choose a simplicial section and restrict along the lifted map. In the unary case fix the label on the coefficient panel to $f$ throughout. This constructs the required operations with exactly the prescribed object functions. The degree-zero object label is the actual lower operation also at a compound coefficient.

**Other heads.** Put $J_m=(\Delta^m\times\Delta^1)\amalg_{\Delta^m\times\partial\Delta^1}\partial\Delta^1$ and $V^m_{\rm disc}=U[J_m]$, using the colimit over simplices under the exterior. The latching inclusions relative to the two ends are cofibrations. Every vertex inclusion from $U^1$ is a trivial cofibration by the fixed-endpoint arrow-space lifting lemma of Response 4, since an inner fibration induces a Kan fibration there and lifts a simplex relative to a vertex. The panel projects onto the strict disc.

For an opaque rank-$r$ head on $P$, replace every rank-$r$ generator disc by this panel along its boundary. At each parameter vertex the inclusion of $H(P)$ is a trivial cofibration. This uses just pushouts along the given boundaries. In fact if there is such a slot, a coherence-case head would need full support in rank $r-1$, impossible. An operation with an $r$-slot has a column of local height $r-1$, so the total dimension formula forces every other column to have height zero. Heads with multiple active columns are allowed, but **they have no moving slot at this rank**.

For converted faces use the gadgets of Response 3. For a face $z$ take its supporting tree $S_z$ and start at $H(S_z)$, attaching the already made proper-face gadgets once along their domains, in incidence order. The result maps to $W(S_z)$ with the prescribed lifts of its boundary. It is a weak equivalence by §1 and the trivial cofibrations already attached. Factor as a trivial cofibration and a trivial fibration and lift $z$ at those very faces. Do the same for the head on $P$. Attach the proper-face gadgets once on the shared lower data and the head gadget once per parameter vertex, with its argument disc readouts there. Reindexing takes each copy to its image copy. The resulting $K^\bullet$ maps levelwise by equivalences to constant $F(P)$ by the vertex inclusions and §1. Labels use $W$-evaluation on the gadgets. Factor as for $G$ and lift the output disc panel over the strict tag, prescribing its designated head lift at degree zero. A section on labels yields the required simplicial operation. This procedure uses no fullness theorem on any complex of replaced orientals.

**Comparison on substitutions.** Use the full diagram of Response 5, with one change to its item 2. For a globular $Z$ through $r$, over the raw reduct $L_Z=W(Z_{\le d})$, represent the following labels by $B_Z^m$.

* Label $\Delta^m\times NC_Z$ at constant objects, where the formal categories are free over the lower data of $Z$.
* For every functor label its hatted template over the parameter times the nerve of its domain. The domain for a unary functor is the **single** input category. The moving restriction is the corresponding label above and the stationary disc uses the actual formal coefficient in $L_Z$. The diagonal restriction is the output flag. At objects use the constant parameter extension of a degree-zero lift.
* Label the opaque templates at all formal argument tuples with the specified input and output edges, lower and proper-face labels, keeping the head vertex copies as part of the data.

These are colimits of raw diagrams. They map to $F(Z)$ by strict evaluation and are covariant on all formal substitutions. In particular a coefficient becomes its **whole image**. A unary template goes to that template, never to a template chosen from a factorization of the image. Flags sent to identities use the degree-zero prescription.

Under $L_Z$ the inclusion from the union of the generating panels $R_Z^\bullet$ is a Reedy trivial cofibration. In the relative latching test against a raw fibration, extend vertex gadgets along their trivial cofibrations and opaque panels by relative latching. For the functor labels use first the object lifts, then the relative latching lifts over the remaining simplices of the domain, with parameter boundary fixed. The stationary disc is already fixed at every step. Output prescriptions agree by §3, and the serial attachments there finish each depth. This proves the test. The generating panels are Reedy cofibrant under the base and levelwise equivalent to $F(Z)$ via their augmentation. To see this, extend the lower raw base to $L_Z$ by §1 and left properness, then use the panel vertex inclusions. Hence $B_Z^\bullet$ is a resolution as required in Response 5. At an actual lower labelling into $Y$, evaluation by the chosen sections gives the natural map from the labellings of §3 to labels of $B_Z^\bullet$. Both restrict by trivial fibrations to the same generating arrow spaces. All choices were made in the single target, so the comparison is natural even when different formal coefficients become the same arrow.

#### 5. Higher faces and return

For a general globular $P$ factor $B_{P_{\le r}}^\bullet\to\operatorname{const}F(P)$ functorially as a Reedy cofibration and a Reedy trivial fibration. Mapping the intermediate resolution into $Y$ over each fixed lower label gives the diagram nerve, equivalent on the low site to the labels of §4. On the raw site compare with a right frame by the common resolution over $F(P)$ of the source
$$
       L_P\amalg_{H(P_{\le d})} H(P).
$$
Its map to $F(P)$ is a weak equivalence by §1 and left properness. This is the two-frame comparison of Response 5. The rest uses its matching argument unchanged. For clarity, the data it returns are as follows.

Change the nerve over the low site along the natural zigzag to strict $N$-tuples by composition and fibration pullback. Above $r$ factor the map from each globe to the already formed matching sphere by a trivial cofibration and a fibration. Tuple restrictions are equivalences since those matching limits compute homotopy limits and the raw frame tuple restriction is an isomorphism. For each higher head extend its diagram readout over the mapping cylinder of path start from tuples with paths ending at the diagram slots. The terminal inclusion is a trivial cofibration by the tuple equivalence. The boundary is prescribed by the earlier heads and, in low ranks, by strict evaluation on paths. This yields a $D_r$-action on vertices. Use a common presheaf mapping by equivalences to the raw frame and the changed nerve on the raw site. Factor each joint globe map relative to its sphere and repeat the raw head lifts prescribing both projections. Both separate matching projections are trivial fibrations, by induction on the sphere. On vertices this gives a span of raw globular trivial fibrations from $Y$ to the new model.

Rank one is just the temporal category rank, equivalently the rank-one A,U step of the wide answer with ordinary free remaining heads. One may start directly with its rank-one model and forget any extra generic identity prescriptions. Beginning with the free raw algebra on the actual computad, perform the finitely many rank steps and finally the mixed comparison of §2. Lift the telescope forward in declaration order. Evaluate the surface term and lift it back through each span at the boundary evaluated at the middle assignment. The leftmost value is a raw term at the exact original type. This proves raw-parallel conservativity by inclusion.

#### 6. Returning an actual term

Given a certified surface derivation at a raw query $T$ over $\Gamma$, put $m=\dim T$ (the dimension of an inhabitant). For $m=0$ return an object variable. There must be one, since no head outputs an object. For $m>0$ there is a search which **never enumerates top-dimensional proof trees**. The crucial distinction is between the size of the lower data in a *single* application and the size of the derivation.

A record consists of a raw tree $P$, a generic raw type $A$ of rank $m$ passing the Gray head test there, and a raw labelling $\rho$ in $\Gamma$ of $P_{<m}$. Check the head by finite tensor tableaux on $P$, the variable condition in its own scope, and the lower assignment by raw type synthesis. Use ordinary finite encodings with explicit tuples, de Bruijn indices and a binary alphabet. All expressions in the generic type and lower tuple have rank below $m$. Indeed $\dim P\le m$ by the total dimension formula and variable support. The same observation applied recursively bounds all the slots of a lower subexpression. A rank-$m$ variable of $P$ is maximal and can occur neither in $A$ nor in the type of any other variable.

At budget $b$ list all valid records of bit length at most $b$. Each gives a Horn rule on *literal raw types over* $\Gamma$,
$$
       \{\,(\operatorname{type}_P i)[\rho] : i\in P_m\,\}
                         \ \Longrightarrow\ A[\rho].
$$
Keep the ordered slot list for reconstruction. Include rank-$m$ declarations of $\Gamma$ as facts. A head with no rank-$m$ slots gives another fact. Intern the literal types. Queue facts and fire rules by counting unmet premises using incidence lists. On first reaching each type save the declaration or the fired rule and pointers to the already reached premises. When $T$ is reached, follow these pointers, interleaving the recorded lower entries and the premise witnesses in telescope order. Output the resulting shared term, or expand it if tree syntax is required. If the queue empties first, increase $b$ by one. Rules can also be added incrementally, initializing counters from the reached set.

**Exactness at each budget.** A firing assembles a typed substitution since no top choice can affect another requirement or the output type. Reusing the same witness for repeated types is safe for the same reason. In the other direction any witness using only these records on its rank-$m$ branches yields a firing proof by induction on those branches. Conservativity supplies a raw witness with a finite maximum record size. This saturation argument also applies to each conservative wide relation because it uses only the existence of a raw witness at the input query. This proves termination independently of the chosen presentation of $S$.

**Cost.** Let $B$ be the minimum such maximum record size, allowing zero for a variable. If $C(s,b)$ bounds the cost of checking one candidate and writing and interning its instantiated types for an input of size $s$, record generation takes $O(2^{B+1} C(s,B))$ with a monotone bound, using a trie and scanning each string once. $C$ can be computed by a finite maximum of terminating syntax checks. After interning, saturation and shared reconstruction take linear time in the total instantiated record size plus the declarations. Each type is added once and each premise occurrence visited once. A successful branch has length at most the number of distinct conclusions plus the initial facts. Even exponentially repeated top subproofs require just one node per reached type. Tree printing incurs its output cost. Thus there is a single-exponential candidate count in a **local lower-data bound**, with no search factor in the number of top compositions. The improvement concerns search at a given record size. It gives no elementary bound on $B$ in terms of surface certificate size.

For a total recursive bound in the latter parameter, use explicit equality traces, including free-algebra equational proofs, as part of the input. Check certificates in the maximal positive-cut theory, so there is no oracle for membership in an infinite $S$. Run the algorithm on all accepted certificates of length at most $s$ and take the maximum time, including raw validation and printing. This finite maximum terminates by the theorem.

#### 7. Checks and scope

Run `python3 notes/conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22-check.py` from the repository root. The [checker](semistrict-surface-gray-kernel-r2-2026-12-22-check.py) compares literal types for both unary functor equations in ranks 2–7 with single and composite coefficients. It tests substitution of an identity arrow in the single-arrow templates and checks that changing bracketing in the composite case changes the written type. These are raw syntax checks using the ordinary checker on profiles with only one moving hom. A separate calculation recovers 2,612 paths from their degree-one tensor chains, including both orders of the directed square. The fixed-budget algorithm of §6 reconstructs 225 checked witnesses on temporal lines in ranks 1–5 and excludes all 180 backwards queries in that fragment. The same file tests §3 and §4 of the wide note. The [temporal ideals](../../../tools/surface/semistrict_surface_temporal_ideals.py) and [evaluation depth](../../../tools/surface/semistrict_surface_evaluation_depth.py) programs check the underlying flag calculations. These finite tests support the argument. The proof is on paper, relative to the listed inputs.

---

## Researcher response, part 2: the wide cases (filed 2026-12-22)

### Wide conversion and the two substitution conventions

This note addresses Q1 of [the question](#1-setting). It uses the variable rule. The raw-parallel theorem and algorithm are in [the main analysis](#researcher-response-part-1-raw-parallel-conservativity-and-return-filed-2026-12-22). I use “round 1” for [the Gray answer](https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md).

#### 1. Which substitution is at issue?

With closure under **surface substitutions**, restricting the generating list (ii) to kernel tuples makes no difference. Use (ii) at the identity of the generic tree and substitute. In particular both no-unit counterexamples of round 1 hold in this interpretation. The distinction in Q1(a) is substantive for closure under **kernel substitutions**, as in the repository's [surface equality interface](../../../archive/agda/src/CaTTExp/Surface/Conservativity.agda). I take this latter convention for the rest of this note. Use congruence also in the type of a generic head.

There is a useful intermediate result. In either example of round 1, overlap §§1–5, it suffices that **one** of the two top route equalities $P_H\approx Q_H$, $P_K\approx Q_K$ hold, without any extra clause (ii) on the two tiles. Indeed the two edgewise identifications use only (i) on raw tuples. Thus all four routes then agree. On a generic pair of $n$-discs the tile with type $P\to Q$ is congruent to the head with type $P\to P$ by (i) on the tree. The latter compares both ways with $1_P$ by raw coherences on the same tree. Their applications at the tuple of rows are well typed. Since the four routes now agree, conversion identifies the types needed to use these comparisons on the original tiles. The edge comparisons use kernel (ii) and compare to identities as in round 1. The rest of the separation and weak-equivalence return is unchanged. Thus even extending **only (i)** to surface tuples suffices for both failures.

The last argument needs the route equality. Congruence of two applications formed from equivalent generic types does not itself imply equivalence of their substituted types under kernel-only closure.

#### 2. A bound using the whole set of cuts

Let $J$ consist of the positive exchange cuts, $I_0$ absent. Call a set of laws **available** if it belongs to any of these conservative regions of round 1, including their subsets.

* $A,U$ without exchange.
* $A$ with at most one exchange and without units.
* At most two exchanges without $A,U$.
* In the immediate reading, exchanges alone with no $a<b<c=b+1$ in the set.

In dimension $h$ it suffices that the laws left after retaining only $j\le h-4$ from $J$ be available. This works with either tuple convention. In particular with $A$ and no $U$ the second exchange $c$ can first cause failure in dimension $c+4$. Without $A,U$ even all-cuts exchange is conservative through **the third cut plus three**. In the immediate reading one can replace the third cut by the smallest top of a forbidden triple, taking infinity if none exists. These bounds are sharp for the corresponding round 1 surface failures when the first obstruction has that top.

To prove this use the rank truncation of round 1, A,U §8, with the *retained* rank theory in place of the A,U theory. For $h\ge4$ put $m=h-1$. Through rank $m-1$ a discarded exchange cannot act. Its first possible rank is $j+2\ge m$. Restricting a higher equation to a face either gives the same exchange on still moving arguments or equal faces at and below the execution cut. The retained theory has prescribed-boundary lifting on globular arities and return, by the corresponding positive part of round 1. Use its free algebra through the imposed ranks, with raw higher operations and the generic head convention of that proof.

At $m$ pass to mutual reachability at fixed boundary, at $m+1$ take the reachability preorder, above it the unique fillers. A top slot is monotone by thickening it in the one active column. Equations in rank $m$ have parallel representatives by the lower-face check and give mutual reachability by the arity lifting. On a rank $m+1$ generic head choose representatives on the $m$-slots. Comparability at the exact endpoints follows by pre- and postcomposition, so the head descends to the preorder. This gives the raw map at the original query, hence a witness before truncation and then raw return. This proof uses nothing about the particular retained equations beyond the lower-face test, arity lifting and return. For $h\le3$ use the strict-image bound. The diagonal braid with $U$ still works for kernel tuples, as detailed in the [independent check](../../archive/reviews/semistrict-surface-answers-2026-12-22.md) §1.

#### 3. Why the two routes do not become equal under kernel closure

Here is a more stringent test than checking the displayed tuple of the tile. In the two contexts of round 1, overlap §1, **$P_H\not\approx Q_H$ under kernel closure and kernel (ii)** for the indicated minimal sets. This concerns definitional equality. It makes no assertion that the raw separating type is uninhabited in the surface.

Write $d=c+1$, $n=d+1$. Suppress all nonmaximal arguments of a binary constructor and retain its cut, input ranks and ordered operands. An $X$-edge has outer cut $c$, one moving row of rank $n$ and a stationary row of rank $d$. The $Y$-edge has the same description. Here is the invariant on the moving rows, displaying their full top structure up to the indicated variable leaves.

| Case | Moving $X$ row | Moving $Y$ row |
|---|---|---|
| Associative | $X *_a v^\pm$ | $u^\pm *_a Y$ |
| Triple | $X *_b R_+(v^\pm)$ | $Y *_b L_+(u^\pm)$ |

Use the definitions in overlap §1, so $L_e(z)=z *_a v_b^e$ and $R_e(w)=u_b^e *_a w$. Either order of the two rows inside an edge is allowed. An entire route has outer cut $d$ and its two edge children in their original **temporal** order.

The following details justify inspecting syntax in this test.

1. At the outermost constructor, a step of the generated relation is either congruence or a generating equation on a kernel tuple, in either direction. This follows by flattening transitivity and pushing kernel substitutions through the proof. They preserve congruence and compose on kernel instances. In particular a step with a word instance at the root starts or ends at a raw term there. In the no-unit laws neither a variable nor an identity can have a product at the other end. A binary product head cannot be turned into a collapsed head by changing its generic type. On its two independent discs its strict tag is a nonidentity using both slots, and the generic types in the equality have the same strict faces. In these profiles the two moving positions give distinct outer faces. Congruence in the tuple preserves maximal slot numbers. An inverse use of (ii) needs an identity at the root. These tests apply to the individual variable leaves too.
2. On product expressions one may overestimate (i) by allowing associativity where present and all typed flips, including all lower face instances, after inserting the actual arguments. To see the shape consequence even for an equality through converted intermediates, compute in the free word theory with all these flips as in round 1, exchange §1. Root cut is invariant. At a cut with associativity flatten its consecutive list. An exchange acts on two adjacent entries, both with the same smaller product cut, retaining the moving inputs and replacing stationary partners by the indicated faces. Without associativity it acts on the two children only. Identity and variable roots are inert. This description is valid already on the generic tree. When an input is a substituted word one may expose it as well. Otherwise keep it atomic, with its given faces when a flip calls for them.
3. At the $c$-root of an edge the only possible flip uses $a$ in the associative case, $b$ in the triple case. In the first case the moving $a$-list has length two, with $X$ or $Y$ atomic, so the split is forced. The stationary $d$-row is a three-letter $a$-list with just one $d$-letter, the other two of rank $c$ (one is $g$). The partner of $X$ is $v_l$ and the partner of $Y$ is $u_i$, since the complementary $c$-part is the two-letter face of $X$ or $Y$. Thus a flip still has the displayed shape. In the triple case the moving $b$-row admits no flip at $b$ since its first child is a variable. The stationary row has the two presentations $L_-(z)*_b R_+(w)$ and $R_-(w)*_b L_+(z)$, with one $d$-letter and one $c$-letter among $z,w$. The placement of the high input forces the required presentation. The $a$-products themselves have unique splittings. This proves the stated edge invariant under all interior steps. It also checks a word step at the edge root, where a generic equation might perform several flips at once. In particular the two $c$-entries cannot split further at $c$.

Now suppose **a raw term** had this route shape. At the common $d$-corner the two $c$-products must agree literally. If the moving rows of the two edges are in the same $c$-position, their restricted rows must agree. In the associative case their $a$-trees have the $d$-letter on different sides, and in the triple case the first $a$-product has its $d$-letter on different sides. So the moving positions are opposite. The corner must then be the two actual restricted moving rows, one from each edge. Its own $c$-seam would have to be literal. For the associative case this requires
$$
          (u^\epsilon *_a g)*_a v^\eta
           = u^\epsilon *_a (g *_a v^\eta)
$$
as syntax, impossible in either order. In the triple case it requires the $b$-products beginning with $L_-(u^\epsilon)$ and $R_-(v^\eta)$ to coincide. Their first $a$-products have rank patterns $(c,b)$ and $(b,c)$. Again this is impossible. The argument uses the written attaching maps of $X,Y$ and raw typing, even if irrelevant lower tuple entries were changed by congruence.

Thus **no first change of temporal order is possible**. Prior to it the invariant holds by congruence on the two edges. A root word step would require a raw representative with this shape, and a root (ii) step cannot apply. This proves the claimed separation. Similarly neither tile tuple can become kernel-typed simply by changing representatives of the two moving rows. Consequently a proof under the kernel convention must do more than apply the generic endo comparison of §1 to this square.


#### 4. What changes with a gap

For the all-cuts convention **every** set containing $a<b<c=b+1$ still fails with surface (ii), by inclusion. A tempting extension to arbitrary $a<b<c$ keeps the same two columns and the same $X,Y$ as in overlap §1. The matching calculation does extend. At $b$ use
$$
 L_-(z)*_b R_+(w)=R_-(w)*_b L_+(z)
$$
for the required faces. When $|z|=|w|=c>b+1$ the displayed equality follows even if the all-cuts addition is only for unequal ranks. Apply the unequal rule to $1_z,w$ at $b$ and take the $c$-source in the globular algebra. Its two sides are literally the displayed words. No unit equation is needed. The edge comparisons at $c$ and the two top tiles still exist.

But for **each** $b<l<c$ the following factors in the ordinary strict label algebra are composable at $l$:
$$
       X *_b R_+(s_l v),\qquad Y *_b L_+(t_l u).
$$
Indeed the target of the first and source of the second are exactly the two displayed orders for $z=t_l u$, $w=s_l v$. In particular the obstruction is already visible at $l=b+1$ by immediate equal-height exchange. This calculation strengthens the observation in the [first review](../../archive/reviews/semistrict-surface-answers-2026-12-22.md) §3.

There is a direct contradiction to the proposed integer correction on this example. Call the two $l$-composable labels $x,y$. On the generic pair of $n$-discs glued at $l$, take the $c$-composable rows $x*_l s_c y$ and $t_c x *_l y$ (first write them on the formal variables). Apply the $I_c$ tile, with the rows changing in opposite temporal orders on its two faces. Evaluating the tile as an application places the two changes in distinct tracks separated at $c$ in that tile. It gives correction one. Evaluating instead the single comparison head on the original $l$-pair with those very two route expressions for faces places the changes in tracks separated at $l$. It gives correction zero. Neither computation has an input integer. Both terms use the whole generic $l$-pair and have the same identity value there. A raw head one rank up therefore compares them. The proposed interpretation, locally discrete above the integers, cannot interpret this head. This rules out that model even without having to find a filler for the original two-order query.

#### 5. Status

| Wide family, positive cuts only | Surface (ii) | Kernel (ii) with kernel substitution |
|---|---|---|
| $U$ present | Conservative exactly when $J$ is empty | Same |
| $A$ present, no $U$ | Conservative exactly when $\lvert J\rvert\le1$ | Positive for $\lvert J\rvert\le1$, unresolved here for more |
| Neither, immediate | Conservative exactly when there is no $a<b<c=b+1$ in $J$ | Positive without such a triple, unresolved here with one |
| Neither, all cuts | Positive for $\lvert J\rvert\le2$, negative with such a triple, other sets unresolved here | Positive for $\lvert J\rvert\le2$, larger sets unresolved here |

The positive entries use round 1 and inclusion. Adding $I_0$ fails in either reading by the directed square. Section 3 blocks a particular derivation of the kernel failures. Section 4 blocks a particular separation argument for spaced triples. Neither block proves the converse classification. The [finite checks](semistrict-surface-gray-kernel-r2-2026-12-22-check.py) build the attaching maps, try both orders in both ranks for all four signs, and check the two intermediate faces against their explicit formulas at $l=b+1$.

---

## Verification (thread "Settle what the surface may identify", 2026-12-22)

*Prompt as sent: the version above, the outbox file at commit 192ae85, with the raw-parallel theorem as known item 9, Q1 the wide readings and Q2 return algorithms. An independent check is with the thread "Verify the repaired inner interchange proof".*

**Script.** `semistrict-surface-gray-kernel-r2-2026-12-22-check.py` reproduces its stated counts:
- 24 unary profiles, 12 identity substitutions and 12 bracketing controls;
- 2,612 tensor paths recovered from their chains;
- 225 witnesses reconstructed and checked, and 180 reverse queries excluded;
- 35 overlap contexts, 560 literal clashes and 40 seam checks.

**Part 1 (raw-parallel), construction level.** This is a second proof of item 9, by a different intermediate theory. D_N imposes functoriality of **every** single whisker W_f, identity coefficients included. That is stronger than the project's D̃^G, which imposes distribution only for identity coefficients. It is allowed because an intermediate theory may have extra Gray-sound equations: whiskering by a fixed arrow is a strict functor of homs in 𝔉, and the return uses only strict tags. It also avoids the change of template when a substitution makes f an identity, which the project's repair needs (`../../reviews/raw-inner-interchange-gray-2026-12-22.md` §3).
- The word lemma at rank 2 orders steps by the source sum in the tensor hom. That is the same device as Lemma 2.1's atoms, read in degree one.
- The head step uses the same observation as the review: a rank-r slot forces every other column to have height 0.
- I read §§1–5 at construction level. They agree with the project's proof wherever both make the same claim.
- The response also covers the all-cuts reading and surface instances of (ii) for raw-parallel words. The project's second reading covers both readings too, by inclusion in ≈ʳ_{A,U,I⁺} (`../../reviews/raw-inner-interchange-gray-second-reading-2026-12-22.md` §5, "Subsets S"), so the two proofs agree here.

**Part 1, §6 (return algorithm), construction level.** Horn saturation over records of bounded size is exact at each budget, because top-rank slots are independent. Termination follows from conservativity. The bound is recursive, not elementary, and this is stated. Q2 is answered for every conservative S.

**Part 2 (wide).**
- *§1, the substitution convention.* Correct. With closure under **surface** substitutions, take (ii) at the identity tuple of the generic tree, which is kernel-typed, and substitute. So the kernel reading of (ii) equals the surface reading, and both no-unit sets of item 5 fail. The project's convention is settled below.
- *§2, the dimension bound, construction level.* In dimension h it suffices that the laws retained from J ∩ {1, …, h − 4} lie in a conservative region of round 1. The proof is the rank truncation of round 1 (A,U §8) with the retained theory in place of A,U. The sharpness claims match the round-1 failures. One consequence: without A and U, the all-cuts exchange surfaces are conservative through the third cut plus three.
- *§3* concerns kernel-only substitution closure. Under the convention below it is not needed. It is recorded as a correct side result at argument level: under kernel closure the two routes of round 1's overlap example stay distinct.
- *§4.* Spaced triples a < b < c with c > b + 1, in the all-cuts reading: round 1's construction does not extend. The matching calculation goes through, but the factors become composable at every l between b and c. The proposed integer separation model is also excluded, because a raw head one rank up compares two evaluations with corrections 1 and 0. Both are obstructions to particular arguments; neither decides the case.

**The convention (decided here).** ≈_S is closed under substitutions that are well typed in the **surface** theory T_≈. Reason: in T_≈ substitution must be admissible, which CaTT-style theories need because substitution is their only operation on terms. From Γ ⊢ t : A and a surface-typed σ, deriving t[σ] : A[σ] needs every conversion step A ≈ B to survive σ. `Surface/Conservativity.agda` assumes only kernel-substitution stability. That is a weaker hypothesis, which the surface-closed relation also satisfies, so its theorems apply unchanged. With this convention the kernel/surface reading of (ii) makes no difference, and Q1(a) is closed: both no-unit sets fail.

**Independent check (2026-12-22, `../../reviews/semistrict-surface-gray-kernel-r2-partial-2026-12-22.md`).** The raw-parallel theorem, the return algorithm, the dimension bound, the gap obstruction and the status table all pass. Part 1 is recommended as the proof of record, because it proves more: ≈ʳ_𝔉, which identifies every pair of kernel-typed words with literally equal types and equal 𝔉-image, is conservative. That includes f ▷ (a ; b) ≈ (f ▷ a) ; (f ▷ b) for every arrow f. Two repairs:
- *Part 1 §6, uniform bound for wide S.* Do not check certificates in the maximal positive-cut theory, which is not conservative for wide relations. Accept a certificate only if its finite set of laws is one of the known conservative sets. These are closed under subsets, and membership is decidable, so one recursive bound covers them all.
- *Part 2 §3* (the two routes stay apart under kernel-only closure). The written argument skips words typed only by conversion. The claim still holds by the case analysis in review §4 (associative case, three exchanges, larger variables) and the test `kernel_seams.py`. This concerns only kernel-only closure, which is not the project's convention.

**What stays open.** The all-cuts reading of unequal-height exchange, without A and U, for sets J of three or more positive cuts with no consecutive triple a < b < c = b + 1. That reading is not the project's: the project uses the immediate reading, under which the classification is complete. Nothing in the project depends on the all-cuts reading, so this case is closed as not needed (2026-12-22). The follow-up prompt written for it was withdrawn unsent: `../retired/semistrict-surface-gray-kernel-r3.md`.
