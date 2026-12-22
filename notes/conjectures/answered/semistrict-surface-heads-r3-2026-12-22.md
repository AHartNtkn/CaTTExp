# Conservativity of semistrict associativity under congruence for heads and binders with coherent cylinder actions

## 1. Setting

**CaTT** is Finster–Mimram's type theory for weak ω-categories (*A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv:1706.02866).
- Contexts are finite computads, written as lists of typed variables.
- Types are ⋆ or `t →_A u`.
- Terms are variables, `coh_{Δ, A}[σ]` (Δ a pasting context, A = `t →_B u` a type over Δ, σ : Γ → Δ a substitution) and, below, operation heads.
- The `coh` rule has a side condition on (Δ, A) alone.
- There is no definitional equality: types are compared syntactically, and substitution is the only operation on terms.

**The Gray variant CaTT_G.**
- Every pasting context decomposes uniquely as Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ. Let 𝔉(Δ) be the free category on Δ enriched in strict ω-categories with the lax Gray tensor, with homs ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ). Here ν, λ are as in Steiner (*Omega-categories and chain complexes*, HHA 6, 2004) and ⊗ is the Ara–Maltsiniotis tensor.
- A term t over Δ built from variables and coherences has an image ⟦t⟧ ∈ 𝔉(Δ).
- The head (Δ, t → u) is accepted iff one of:
  - (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, where τ_Δ is the total cell;
  - (coherence, variable form) ⟦t⟧ = ⟦u⟧, and t and u each use every variable of Δ.
- t and u must be head-free (they have images).
- In 𝔉, composition is strictly associative and unital, and interchange inside a hom is strict. The interchanger of cells in adjacent homs is a non-invertible generator.

**Invertibility marks.** Terms carry a judgment `t inv`:
- a declared variable may be marked `inv`;
- a coherence is `inv` when its value in 𝔉(Δ), with an inverse adjoined for each `inv` argument, has a two-sided inverse.

For `t : u → v` with `t inv` there are destructor terms t⁻ˡ, t⁻ʳ : v → u, λ_t : t⁻ˡ ; t → 1_v and ρ_t : t ; t⁻ʳ → 1_u. All four are `inv`. There are no equations.

**Operation heads.** A signature is a set of heads h, each with an arity context Γ_h and a type A_h over it. The rule is: from Δ ⊢ σ : Γ_h, conclude Δ ⊢ h[σ] : A_h[σ]. Substitution acts on arguments: h[σ][τ] = h[σ ∘ τ]. A head may declare marks on its value. Write T for CaTT_G with marks, destructors and a signature.

**Words and the relation ≈.**
- *Words* over a pasting context are terms built from variables, identities, vertical composition and whiskering.
- Two words are *raw-parallel* if their types are syntactically equal.
- Let **≈** be the smallest equivalence on raw terms and types that is stable under well-typed substitution (Γ ⊢ σ : Δ), is a congruence for **every** term former (arrow types, coh, destructors, and every head: h[σ] ≈ h[σ′] whenever σ ≈ σ′ componentwise), and contains:
  - (i) w ≈ w′ for raw-parallel words, each well typed in T itself (not only by conversion), equal in the free algebra satisfying associativity and unit laws (A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z); U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b);
  - (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted and every well-typed σ.
- Examples. Raw-parallel instances of (i) include rebracketing a top composite, removing a unit factor from a top composite, 1_{f ∗ₖ g} ≈ 1_f ∗ₖ 1_g, and 1ₓ ▷ (a ; b) ≈ (1ₓ ▷ a) ; (1ₓ ▷ b), where 1ₓ ▷ – is whiskering by an identity arrow and both sides equal a ; b by U. The laws (f ; g) ▷ c = f ▷ (g ▷ c) and 1ₓ ▷ c = c for a single whiskering are not raw-parallel, because the two sides have different types.

**Conversion and conservativity.** T_≈ is T plus the rule: from Γ ⊢ t : A and A ≈ B with Γ ⊢ B, conclude Γ ⊢ t : B. T_≈ is *conservative over T* if every T-type over a T-context that is inhabited in T_≈ is inhabited in T.

**Invertible cylinders.** For a context Δ, Cyl(Δ) is the context with two copies Δ⁰, Δ¹ of Δ and, for each variable x of Δ, a cell x̃ marked `inv`:
- for an object x, x̃ : x⁰ → x¹;
- for f : x → y, f̃ : f⁰ ; ỹ → x̃ ; f¹;
- for a higher cell, x̃ fills the square formed by x⁰, x¹ and the cylinder cells of its boundary, whiskered and composed by the standard coherences. This is the construction of path or cylinder types in Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types* (arXiv:2501.11620), with all cylinder cells marked invertible.

Write ι⁰, ι¹ : Cyl(Δ) → Δ for the two end substitutions (each variable of Δ goes to its copy in Δ⁰, resp. Δ¹).

**Weak reflexivity.** For every context Δ there is a substitution ρ_Δ : Δ → Cyl(Δ), the reflexivity cylinder. It sends x⁰ and x¹ to x, and x̃ to the canonical invertible comparison of its type. For f : x → y this is the unitor comparison f ; 1_y → 1_x ; f, and at higher variables it is the coherence fitting the square (Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types*, arXiv:2501.11620). It is not an all-identity tuple: 1_f does not have the type f ; 1_y → 1_x ; f, and T has no conversion. For head-free Δ, ρ_Δ is built from coherences. When a type in Δ mentions a head g, the component of ρ_Δ there uses g's (C2′) cell below. So ρ is defined by recursion along the signature (heads in formation order), using the (C2′) cells of earlier heads.

**Actions.** A head h has a **weak invertible cylinder action** if there is a T-term h̃ over Cyl(Γ_h) such that
- (C1) h̃ has the cylinder type from h[ι⁰] to h[ι¹] (for an object former, h̃ : h[ι⁰] → h[ι¹]) and is `inv`;
- (C2′) h̃[ρ_{Γ_h}] is joined to the reflexivity cylinder of h at the identity (the component of ρ at the type A_h, applied to h) by an invertible cell of the next dimension.

The term h̃ may use other heads. A signature is **closed under actions** if every head, including those used in the actions, has a weak invertible cylinder action.

**Binders.** A binding head takes, besides its free parameters, a body: a term or type over an extended context Γ, Ξ (for example a representability former ∀Ξ.Φ with factorization Λ and invertible comparisons β, η). Congruence includes bodies: if Φ ≈ Φ′ over Γ, Ξ then B(Φ) ≈ B(Φ′). A binder has a **body action** if for each invertible cylinder between bodies over Γ, Ξ (an invertible cell, or a cylinder over Cyl(Ξ)) there is an invertible cylinder between the binder applications, satisfying (C1)–(C2′) in the body variable.

**Composition of cylinders.** Cylinders compose: for invertible cylinders C : Γ → Cyl(Δ) from σ⁰ to σ¹ and C′ from σ¹ to σ², the composite C ∗ C′ from σ⁰ to σ² is built componentwise from the cylinder cells by the standard coherences (for an object, x̃ ; x̃′; for f, the pasting of the two squares; and so on upwards). Body changes compose in the same way: a cylinder between bodies Φ ⇒ Φ′ and one between Φ′ ⇒ Φ″ give one Φ ⇒ Φ″.

**Coherent actions.** A head h, or a binder with its body action, has a **coherent invertible cylinder action** if it assigns to every cylinder C on its arguments (and on its body) an action h̃[C] satisfying (C1), (C2′) and, in addition:
- (C3) for composable C, C′ there is an `inv` cell h̃[C] ∗ h̃[C′] ⇒ h̃[C ∗ C′] (the composition comparison);
- (C4) the action extends to cells between cylinders: if C and C′ have the same ends and Θ : C ⇒ C′ is an `inv` cell between them (componentwise, in the evident sense), there is an `inv` cell h̃[Θ] : h̃[C] ⇒ h̃[C′], and likewise for `inv` cells between such cells, in every dimension;
- (C5) the cells of (C2′), (C3) and (C4) satisfy the associativity, unit and naturality coherences of a weak functor, and every coherence between them in every higher dimension is witnessed by an `inv` cell.

In short: the action is a coherent functor from the weak ω-groupoid of invertible cylinders on the arity, bodies included, to the cylinders on the output. Two conventions apply.
- *Boundaries.* If the output type A_h mentions other heads, the two sides of (C2′), (C3) and (C4) have boundaries that agree only up to the corresponding cells of those heads. The displayed cell is then taken after pasting with those cells, by recursion along the signature. Only for an object former are the two sides parallel as they stand.
- *Substitution.* All the data commute with substitution in the ambient context: h̃[C][τ] = h̃[C[τ]], and the same for the cells of (C2′)–(C5). For a head without a body this is automatic when the data are given by terms over the generic contexts.

The requirement is uniform: it is one law stated for every head of every signature, not a choice of diagrams for one presentation.

## 2. What is known

1. **Head-free case (H0).** For CaTT_G **without marks, destructors or heads**, T_≈ is conservative over T in every finite context and degree, in the variable form (unpublished; rank induction with strict temporal rows, returned along a span of raw globular trivial fibrations). The same holds for the wide relation, in which clause (i) applies to all words equal in the free A,U-algebra, not only raw-parallel ones. Nothing is known for marks and destructors: congruence under t⁻ˡ, t⁻ʳ, λ_t, ρ_t is itself an instance of Q1, with the destructors as heads. *Q1 below takes (H0) only for that bare kernel and treats the destructors as part of the signature.*
2. **Opaque heads.** If no step of a T_≈ derivation is a congruence step inside a head's arguments or a binder's body, (H0) gives conservativity by abstracting head subterms as variables.
3. **Generic heads fail.** A head h with arity (x, y : ⋆, f : x → y), type ⋆ and no other rules: over a → b → c → d, the type h[a, d, (f;g);k] → h[a, d, f;(g;k)] is inhabited in T_≈ and not in T. Object terms are coloured by whether they are literally the first application, and every derivable 1-cell preserves the colour (machine-checked).
4. **A level-wise invertible cylinder action at ≈-related arguments is necessary** for conservativity.
5. **Literal reflexivity is degenerate.** If (C2′) is replaced by "on the all-identity degenerate cylinder, h̃ is joined to the identity", that tuple types only when Γ_h has object parameters only, and if every head other than the destructors is of this kind, conservativity follows, by rigidity of object trees, from conservativity for the kernel with marks and destructors only (which is not known, see item 1).
6. **Dimension-raising lemma (signatures without binders).** In this item "head" means a head other than a destructor; the weight argument covers the destructors directly, so they do not supply the head of higher dimension. In a signature without binders: if the actions used on the output boundary of h do not use h, a C1 action of a head of nonempty arity and output dimension m needs a head of nonempty arity and output dimension > m (an invariant weight counting occurrences of h[ι⁰]). So a signature closed under actions, in which the actions are fixed in an earlier part of the signature, has heads of unbounded dimension or only nullary heads. If every head has object type, every head is nullary. The weight argument excludes every non-nullary former of output dimension m + 1, and a binder can be such a former. So with binders the lemma holds only if binders are counted as formers of nonempty arity.
7. **Free-parameter actions do not suffice for binders.** An object-valued binder whose body is a closed term over the line a → b → c → d (no free parameters, so its free-parameter action is trivially the identity, with all higher coherence) is a counterexample. The bodies (f;g);k and f;(g;k) give a surface arrow and no kernel arrow, by the colouring of item 3.
8. **Per-change actions do not suffice (round 2 of this problem; answered and checked, unpublished).** With weak reflexivity (C2′), body actions and a signature closed under actions, but no (C3)–(C5), conservativity fails for both the raw-parallel and the wide relation. The example is a 2-type in the empty context. A binder B on closed bodies over one bound point has, as its body action, a free marked constant P_{s,t} : B(s) → B(t) for each pair of bodies. A square of bodies b_{ij} = a_i ; a_j with a₀ = 1ₓ, a₁ = 1ₓ ; 1ₓ gives two composite transports U = P_{00,10} ; P_{10,11} and W = P_{00,01} ; P_{01,11}, and a weight invariant in 𝐅₂² shows that no kernel 2-cell closes the square, although the surface closes it by conversion. One `inv` cell U ⇒ W repairs the example. A coherent action supplies it: (C3) compares U and W with the actions of the two composite body changes, and (C4) compares those two actions, because the composite body changes are joined by an `inv` coherence. (C3) alone does not give it, since an action may depend on the change and not only on its ends. Text: <https://github.com/AHartNtkn/CaTTExp/blob/b6fff8539f6ec105824273f3f86d45d227841e46/notes/conjectures/outbox/semistrict-surface-heads-r2-analysis.md>.
9. **The same work shows** that, when the prescribed invertible diagrams may be chosen presentation by presentation, there is in general no least sufficient collection of them, and that no condition on which invertible comparisons exist is both necessary and sufficient: an unmarked filler can restore conservativity without making the action coherent. So a coherent action is at best sufficient, not necessary.
10. **Formers with universal properties.** For the destructors, comparisons given by a universal property (fibre-uniqueness: whiskering by an `inv` 1-cell is essentially ω-surjective and essentially ω-injective on homs, Fujii–Hoshino–Maehara arXiv:2406.13240 Lemma 3.2.7 and Theorem 3.2.14, transferred to the Gray kernel using only interchangers with an `inv` factor) form a coherent action (C1)–(C5). For a representability binder ∀Ξ.Φ with Λ, β, η, the comparisons Λ(transported cone) form a coherent action provided transport of cones along invertible cylinders on the diagram is itself coherently functorial and commutes, up to coherent `inv` cells, with precomposition at the apex. (Unpublished sketches.)

## 3. Questions

**Q1 (main).** Assume (H0) for the bare kernel. Let T be CaTT_G with marks and a signature (the destructors included as heads) of heads and binders in which **every head and binder has a coherent invertible cylinder action (C1)–(C5)**, body changes included, and the heads used in the actions also have such actions. Prove that T_≈, with ≈ a congruence for every former including binder bodies, is conservative over T in every finite context and degree. Or give a counterexample satisfying these hypotheses, with its least failing dimension.

**Q2.** If Q1 holds only with more hypotheses, which uniform hypothesis suffices? For example, actions given by a universal property, as in item 10: heads whose actions are unique up to a contractible space of choices. Prove sufficiency for that class, or give a counterexample within it.

**Q3.** Does the answer change for the wide relation of item 1 in place of the raw-parallel one?

## 4. What counts as an answer

A proof or counterexample covering every finite context, degree and signature that satisfies the hypotheses. A result only for bounded signatures, or only for object-valued heads, is not an answer, by item 6. A counterexample to Q1 must satisfy (C3)–(C5), not only (C1) and (C2′).

## Researcher response (filed 2026-12-22)

### A path acting on a pair of parameters

[Finite checks](semistrict-surface-heads-r3-2026-12-22-check.py)

**Q1.** For the binding rules specified in the question the implication is false. There is a 2-type over a loop separating the theories. One further binding rule gives the least possible failing dimension, **zero**, in the empty context.

**Q2.** The actions in the example can be given by contractible lifting problems. Even the choices of substitution-compatible actions themselves are connected with all higher comparisons. The obstruction concerns the *result type of a binder applied to a body typed by conversion*. It is invisible to the whole groupoid of raw changes of bodies.

**Q3.** The same example works for both relations. Only $1_y\approx 1_y;1_y$ is needed.

### Scope of the binding rule

I use a binder with a body-indexed family of result types. For each index the type is an ordinary type over one fixed parameter arity. The family is computed by composing permutations of two parameters along the body. It commutes strictly with ambient substitution and respects the surface congruence. There is one formation rule, accepting **every** body of the displayed type, in both theories. There is no test of derivability, additional side condition on bodies, or equation on terms.

This feature matters. The question prescribes a fixed type over a first-order arity for ordinary heads. For binders it specifies a body over an extension, body congruence, the cylinder laws and strict ambient substitution. It does not require that the family of types be given by a single expression with a metavariable for the body, using that metavariable only by instantiating its bound variables. The path computation below uses the freedom to give a family. Thus this refutes the stated general criterion. It does not settle a restriction to that latter syntax of templates, or the particular constructive rules for representability and destructors.

### 1. The signature

Write $i_y=1_y$ and $j_y=1_y;1_y$. The first binder is
$$
 \frac{\Gamma\vdash a:\star\qquad \Gamma,y:\star\vdash t:y\to y}
      {\Gamma\vdash B(a;t):\star}.
$$
Bound names are always fresh. For every **closed in the indicated scope** raw loop $t$ over $(y:\star)$ give an ordinary marked head
$$
                 u_t(a):a\to B(a;t)
$$
of arity $(a:\star)$. The body on the right is weakened. Each $u_t$ is a separate symbol. In particular $u_i$ and $u_j$ have different names. Congruence changes their arguments and can identify their result types. The index in a name is never an argument. This is the ordinary signature convention of [round 2](semistrict-surface-heads-r2-2026-12-22.md).

Here is the second binder $H$. Its free telescope is
$$
                a,b:\star,\qquad r_0,r_1:a\to b .
$$
Its body $s:x\to x$ is over $\Gamma,x:\star$. Read an arrow expression in that scope as a permutation of two places by the following rules.

* On $u_i(x)$ take the transposition. On every other arrow atom, including a variable, take the identity. The test on the argument is literal equality to the bound variable $x$.
* On a line coherence compose the permutations on its consecutive arrow slots. On an identity use the empty product. On either inverse invert the permutation.

These cases exhaust arrow expressions in the signature. A generic arrow operation has a line as arity, and the variable rule for an equal-image arrow with object endpoints permits only a point. The calculation skips the arguments of an atom. In particular it never enters the data in a name. Write $\pi_x(s)$ for the resulting permutation. The rule is
$$
 \frac{\Gamma\vdash a,b,r_0,r_1\ \text{as above}\qquad
       \Gamma,x:\star\vdash s:x\to x}
      {\Gamma\vdash H(a,b,r_0,r_1;s):
                         r_0\Rightarrow r_{\pi_x(s)(0)}}.       \tag{1}
$$
Here is the same type calculation entirely with substitutions. On the parameter telescope $P$ take the identity substitution and the renaming exchanging its last two variables. Read a line by composing substitutions. Pair the identity tuple with the resulting tuple over the common $a,b$ to get $P\to P\times_{(a,b)}P$. Pull back the fixed type “first arrow of the first pair $\Rightarrow$ first arrow of the second pair” and apply the free parameters. This specifies the index family even on strings before checking a seam. The two copies are internal to the result calculation, with just one pair of free arguments. The head has a fixed output dimension. We leave its value unmarked.

For the dimension-zero version include
$$
 \frac{\Gamma,z:\star,l:z\to z\vdash p:l\Rightarrow 1_z}
      {\Gamma\vdash Z(p):\star}.
$$
For explicit action witnesses include $E$ and $D$ with the same body premise as $Z$ and free parameters for an arbitrary pair of objects, respectively parallel arrows. They return a marked arrow, respectively a marked 2-cell, at that pair. An $E$ is an arrow atom in the permutation rule. The group $Z,E,D$ is optional for the 2-type separation.

### Supplies of comparisons

Use bits in $\mathbb F_2$. In a context give arrow variables bits. For the following *declaration test* give every $u_t$ and $E$ bit **zero**, use addition on a line, zero on an identity and negation on an inverse. Denote this evaluation by $|f|$. It is distinct from the transposition calculation in (1). A valuation is admissible if the two arrow faces of every 2-variable have equal bits, irrespective of marks.

* For any raw telescope and any pair of parallel raw arrows in it with equal bits at every admissible valuation, give a marked ordinary 2-head at this pair with that telescope as arity.
* For each $n\ge3$ give one marked ordinary $n$-head on the globular arity of two parallel $(n-1)$-cells, with those cells as source and target. Its inputs need no marks.

The first prescription is a finite truth table on a declaration. For strict substitution below it is important to use a chosen symbol on a **generic** diagram and then substitute it. The second prescription takes the literal faces of any pasting as arguments.

This is a set of heads in formation order. Start with the binding rules and globular fillers, adding $u_t$ and the truth-table heads in stages on the already formed data, once per name. Equivalently use finite trees of declarations with earlier names in their indices. The transposition letter $u_i$ is available as soon as $B$ is declared. Take the union. Each finite derivation uses only finitely many earlier declarations. In particular every raw loop in the point scope eventually has its symbol. Membership in the signature is fixed before considering surface typing.

### 2. Well-definedness and the surface derivations

For every ambient substitution $\theta$,
$$
                  \pi_x(s[\theta^+])=\pi_x(s).
$$
Indeed an ambient arrow variable is replaced by an expression weakened from outside the scope. Its permutation is the identity since it cannot contain the fresh letter $u_i(x)$. For an object argument $a$, $a[\theta^+]=x$ literally iff $a=x$. An ambient variable cannot acquire the fresh name and a constructor keeps its root. The line and inverse cases follow by recursion. This proof includes substitutions typed by conversion. Thus (1) has the ordinary substitution rule on its nose.

The permutation also descends through congruence. At objects the equivalence class of a variable is a singleton. There is no object equation changing a root, and substitution instances of trivial object equations are reflexive. At arrows the A,U word laws just reassociate a path and insert or omit empty paths. An instance of (ii) of arrow dimension has only a point and is read as the empty path on both sides. Higher word equalities cannot change the reading of an arrow atom. Congruence at $u_i$ preserves the literal-variable test, and the other clauses preserve products and inverses. More formally the same induction on equalities can be made with arbitrary permutations assigned to free arrow variables, and a predicate on object variables indicating which are read as the distinguished point. Read object constructors as false. Pull back both assignments along a substitution by evaluating its entries. This handles the substitution step even when a formerly free variable is sent to $x$. For a binder's own index use the fresh point and trivial values outside its scope as above. Thus congruent bodies give the very same target selection in (1).

In the extended surface context take
$$
                 s_* = u_i(x)\ ;\ (u_j(x))^{-\mathrm l}.
$$
The seam is $B(x;i_y)\approx B(x;j_y)$ by the raw-parallel unit law on the point and body congruence. Convert the inverse to start at the first object. Both $u$'s are marked and the inverse is formed at its original type. This is a loop with a single transposition. Consequently (1) gives $r_0\Rightarrow r_1$ over the parallel pair, in particular
$$
         z:\star,l:z\to z\ \vdash_{\approx}\
                 H(z,z,l,1_z;s_*):l\Rightarrow 1_z .           \tag{2}
$$
Applying $Z$ to (2) gives $\vdash_{\approx} Z(\cdots):\star$. The queried types and contexts are raw. The only additional typing step was conversion at the seam. In particular the rule (1) ran the same permutation calculation it runs on raw terms.

### 3. Raw invariants

The following three facts hold together.

1. Over $\Gamma,x:\star$ every raw loop on $x$ is weakened from $(x:\star)$ and has trivial permutation.
2. In every raw telescope, at every admissible valuation, each raw 2-term has faces of the same bit. Substitution evaluates bits at the induced valuation, which is admissible for a typed tuple.
3. There is no raw premise for $Z,E,D$, over **any** ambient context.

Here are the details of the simultaneous induction on derivations.

**Paths from a fresh point.** Call the objects obtained from $x$ by repeatedly taking $a\mapsto B(a;t)$ with a closed index $t$ the tree at $x$. Each non-root object has a unique parent and edge label by raw syntax. A raw arrow with either end in this tree stays in the tree and is written entirely there. For an arrow variable neither end can be there, since its declaration precedes $x$. For $u_t(a)$ the assertion follows from the parent description in either direction. An $E$ would require the smaller impossible premise of 3. An inverse exchanges the ends. For a line start at the given end and follow the slots, in reverse order if needed. All its object entries are thereby fixed as well. These cases prove the assertion including the claim about weakening, since a point identity has just its one object argument.

Put potential 1 on the whole subtree entered by the first edge $u_i(x)$ and 0 elsewhere. The permutation of each edge is its potential difference, using $\mathbb F_2\cong S_2$. The same holds in reverse and sums telescope along a line. Loops have difference zero. This proof applies to the actual free extension by one point even over telescopes with arbitrary higher declarations. In particular it proves 1 for the body premise of any raw application of (1).

**Two-dimensional terms.** For the bit test, substitution of an arrow evaluates it at the bits of the substituted arrows by the line, atom and inverse clauses. For a typed tuple, every equation required of the induced valuation follows by 2 for the corresponding 2-entry and the arrow substitution formula. Thus the declaration test for a 2-head applies at every tuple. For a variable use admissibility. For $H$ use 1 on the smaller body premise, so that its two faces are literally the same. The case $D$ uses 3 on its smaller body premise.

For a pure equal-image 2-coherence the two generic arrow paths have identical sums. For an operation of dimension two, the total has dimension one plus the sum of the dimensions of the desuspended columns. Exactly one column is a string of 2-generators. The others are stationary arrows. The sum at the beginning and end agrees by the equations for the string's 2-entries. Apply the tuple observation in both cases. The inverse laws for arrows have face sums zero and inverting a 2-cell reverses an equality. These exhaust the possible 2-terms. In particular a higher filler does not yield a new constructor at dimension two.

**The extra premise.** Give every ambient arrow variable bit zero. All ambient arrows then have bit zero, so all ambient equations hold. Extend by $z,l$ with $|l|=1$. There is no new 2-variable. Fact 2 on a derivation of the proposed body would give $1=0$. This proves 3, with no consistency assumption on the ambient telescope. To see the induction order explicitly, at $E,D,Z$ apply the bit assertion to their strictly smaller body derivation with this extended valuation. At $H$ use the path assertion for its strictly smaller body. Neither inference uses a result about the conclusion being proved.

It follows that (2) has no raw inhabitant. A closed raw object would have to be a $B$ with a smaller closed object parameter or a $Z$ with the impossible body. Induction therefore excludes a closed raw object. This proves the least-dimension assertion.

### 4. Coherent actions with strict substitution

For any raw application of $B$, §3 gives a unique index over the point by strengthening, up to bound renaming. Ambient substitution preserves that very index. This is why the following formulas work even for non-injective substitutions.

### Objects

For a change of $(a;s)$ to $(b;t)$ over $v:a\to b$ marked, use
$$
             P_{s,t}(v)=(u_s(a)^{-\mathrm l};v);u_t(b).
$$
This is marked. It works for every change of bodies, with the bound variable fixed or moving, and ignores the witness. Its bit is $|v|$. Use the following **generic** truth-table heads.

| Comparison | Free data in addition to the fixed point indices | Bit equation |
|---|---|---|
| (C2′) $P_{s,s}(1_a)\Rightarrow 1_{B(a;s)}$ | one object | $0=0$ |
| (C3) $P_{s,t}(v);P_{t,w}(v')\Rightarrow P_{s,w}(v;v')$ | two successive marked arrows | $\vert v\vert+\vert v'\vert=\vert v;v'\vert$ |
| (C4) $P_{s,t}(v)\Rightarrow P_{s,t}(v')$ | parallel marked arrows and their marked 2-change | $\vert v\vert=\vert v'\vert$ |

For (C4) with a square written with exterior units one uses that written square in the arity, which gives the same equation. For body changes alone set $v=1_a$ and use the unit adjustments of the question. In particular neither identifying two objects nor making an arrow reflexive triggers a new selection of a comparison.

For $Z$, use $E$ on the two endpoint objects with the source proof as body. Use $D$ for its unit, composition and 2-change comparisons with the same proof. These are uniform term formulas. In fact the domain of this body action is empty by §3. The main separation at (2) needs none of these three binders.

### Arrows

For $u_t$ on $v:a\to b$ take a single marked head over the generic marked arrow at
$$
             u_t(a);P_{t,t}(v)\ \Longrightarrow\ v;u_t(b).
$$
Its two sides have bit $|v|$. This is the specified boundary action of $B$ on the two weakened copies of the fixed body. For $E$ use $D$ with the source proof on the required square.

For either inverse of a marked arrow $f:c\to b$, the generic square with legs $p,q$ gives
$$
             |f^0|+|q|=|p|+|f^1|.
$$
Hence $-|f^0|+|p|=|q|-|f^1|$, giving the generic marked square for the inverse by the same declaration test. For a line, paste the slot squares, or use the generic test since the interior legs cancel. The identity square is included.

### Higher outputs, boundaries and coherence

For clarity about existence of the generic contexts, construct a cylinder along the declarations in order. A compound object leg uses the formula for $B$ on its closed index. The two copies of a loop body at a fresh point are read by the same point expression. Its change over the cylinder of the point can also be built by the arrow induction just given. For an arrow expression the square has bit equation
$$
                 |f^0|+|q|=|p|+|f^1|.
$$
Use the cylinder variable for a variable, the displayed squares for atoms, and the line and inverse rules for composites. Thus squares exist before they are needed in the next declaration. All further components are at least 3-dimensional. At reflexivity use the question's actual unitor comparison and the earlier (C2′) adjustments at compound ends. The arrow equation still holds. Higher reflexivity pastings have the supplied fillers. This constructs the boundaries also for the arities of the truth-table heads. No generic data have to be formed by inspecting a substituted tuple.

For $H$ the two raw indices in **any** change select $r_0$ at both ends by §3. Its boundary action is just the given action on the parameter $r_0$ on each side. For (C1) take the generic marked 3-filler on the actual resulting pastes. This works for arbitrary simultaneous parameter and body changes. It uses no comparison of a converted body with a raw one. The same prescription applies to $D$, the inverse laws, inverses of higher cells, the truth-table heads and all higher fillers themselves. For every output of dimension $m\ge2$ it uses the filler of dimension $m+1$. The signature thus includes actions for the witnesses, without a dimension bound.

Here and in (C2′)–(C5) form the written pastes with the lower comparisons inserted, as in the boundaries convention of the question. Up through dimension two the complete list of new action data is the object legs, their unit, composition and 2-change comparisons, and the arrow squares. These were given above. For instance at three successive changes of $B$ the two pastes of composition comparisons, with the associators, are a parallel pair of 2-cells. Take the marked 3-filler. Do this for unit, naturality and action on higher changes, and continue inductively on the dimension of each coherence boundary. Each step has a parallel pair by the matching of its already given faces and applies the next globular filler to precisely that pair. This covers all higher functor laws, including those for arrow and higher outputs after adjusting the boundary.

All low choices used fixed generic terms with fixed names on the strengthened body indices. Higher choices are applications of a single symbol per dimension to the pasted data. Substitution preserves the indices, the reading of (1), the indicated pastes and the lists of arguments. Induction gives the **literal** substitution equality for all five clauses, including every coherence. In particular (C4) is an action on modifications, even when two different input changes have the same ends.

### 5. Contractible actions (Q2)

There are two checks here, uniqueness in a prescribed fibre as in item 10, and comparison of choices even without prescribing that fibre.

**Universal problem.** For $B$ require an arrow $p$ equipped with a marked triangle
$$
                    u_s(a);p\ \Longrightarrow\ v;u_t(b).
$$
This is lifting along precomposition by an equivalence. More generally given marked $u:a\to b$ and $w:a\to c$, take $p=u^{-\mathrm l};w$ for the problem $u;p\Rightarrow w$. It is marked when $w$ is. A generic truth-table head gives the triangle, also with the bracketing in §4. For two lifts with their triangles, cancellation in the bit equation gives equal bits on the lifts. Use the truth-table head **over the generic context of both lifts and triangles** to compare them. The condition over the triangles is now a 3-boundary. Fill it, and iterate, first comparing the underlying cells and then giving the cell over the comparison data. Every sphere in the fibre has a marked filler. This argument is stable under arbitrary substitution of the entire problem, and the representing $u_s$ themselves are stable under ambient substitution. For actions at positive output dimension the space of marked lifts at the prescribed boundary is already contractible by the fillers from dimension three up. For $Z$ one has $D$ with the proof premise. Coherence of choices at subsequent dimensions uses those same fillers.

**All coherent choices.** The point requiring care is dimension one. Fix two point indices $s,t$. There is a canonical body change between them. At a fixed point use the truth-table head on the two loops there, both of bit zero. Over the cylinder of the point use the head on the square with the bound leg on both sides, whose two bits are the bit of that leg. These are choices depending on closed indices alone. Any given change of the same shape compares to this one by a marked 3-filler under the binder. For simultaneous changes leave the free leg $v$ fixed, using its reflexivity comparison. Applying (C4) for **each** candidate action reduces comparison of their values to the canonical body change. Use inverse and composition to orient the resulting zigzag.

At that canonical change strict substitution reduces the two action values to arrows over just
$$
                  a,b:\star,\quad v:a\to b\ \mathrm{inv}.
$$
Every arrow there from $B(a;s)$ to $B(b;t)$ has bit $|v|$. Give the objects rooted at $a$ potential 0 and those rooted at $b$ potential $|v|$. The $u$ edges have zero difference, $v$ has the stated difference, and there are only line sums and inverses left. Consequently a single generic marked 2-head compares the two values. Substitute this comparison back and use the (C4) comparisons above. All these selections commute strictly with ambient substitution. In particular this is a comparison of families, not a selection of unrelated pointwise paths.

For the entire system compare the earlier boundary data first, pasting their comparisons into the later boundaries as in the question. The comparison of two squares, and compatibility of the preceding object comparisons with units, composites and 2-changes, start at dimension three. Use the literal globular fillers. For a sphere of comparisons between systems the lowest new cells likewise have dimension at least three. Induct on dimension with the same boundary convention. This proves contractibility in the all-higher-fillers sense of the question. Thus even uniqueness of the action data does not control (1) on the new loop. No choice of action affects either typing derivation or the raw invariants.

### 6. One sufficient uniform hypothesis

A positive alternative for Q2 is to require contractible comparisons on **raw representatives of common labels**, and that every result type, including a computed family, respects these labels on its whole domain. This is stronger than contractibility for actions on raw cylinders. Here is a precise version that works for both relations. It need not be minimal.

Use labels on expressions and types in variable lists, before checking tuple matching. Equality of labels must be an equivalence preserved by all constructors, scope extension and simultaneous substitution, with disjoint star and arrow labels and injective formation of arrow labels from the base and two endpoints. Require the following.

1. Include the generic wide A,U word identifications and (ii) in the labels, including identity padding and the unit whiskers with all their face entries. Identify pure expressions on a tree with the same defined strict Gray image, allowing the generic faces to be read in the strict algebra. These tests are on generic arities. One may use coarser term labels.
2. For each binding rule, equally labelled parameter and body data give equally labelled bound declarations and result types, including when matching is checked only on labels. The ordinary template rules satisfy this by substitution. Require the same declared marks on these data.
3. For every literally parallel pair of **raw** terms $p,q$ of equal label in any raw telescope there is a marked raw comparison $p\to q$ of the label of $1_p$. Iteration on two choices and their higher parallels gives the contractibility. No lifting of general directed surface inhabitants is assumed.

For example the laws apply to template signatures with a generic marked filler on every parallel pair from dimension one up, using one term label and type labels by dimension. The hypotheses allow distinct term labels. In the example of §1 the problem with these requirements can already be seen at $B(x;i)$ and $B(x;j)$. They must have equal labels. A comparison of identity label from the first to the second would allow insertion at the seam in $s_*$. By the unit equations the resulting raw loop would have the label of $s_*$. The two selections in (1) would have to give equally labelled targets. Condition 3 would then give a raw comparison at (2), contrary to §3.

**Proof of the positive criterion.** Generated surface equality preserves labels by 1, congruence and substitution. First, a raw term at a raw type can be moved to any raw type of the same label, preserving its term label and any mark. Read off the labels of corresponding faces by injectivity. Starting with objects, suppose the lower faces through dimension $k-1$ have already been corrected. Each actual $k$-face is now literally parallel to the corresponding requested face. Apply 3 from the requested source to the actual source and from the actual target to the requested target. Precompose and postcompose at cut $k$, using temporal composition at the top and whiskering below it. At cut zero these are single arrow whiskers. Inside a hom use iterated identity padding as needed. The $k$-faces are now exact, all lower faces stay fixed, and the same whiskers occur on both sides above the cut. All changed higher faces and the term keep their labels by the wide unit equations. These operations preserve marks by the generic inverse test, since temporal products of invertibles are invertible and fixed whiskering preserves inverses. Continue to the top.

For pure generic heads with faces written using conversions, use [tree fullness](../../lax-sc-completeness.md) (Theorem 1, variable form). At the common strict faces choose raw representatives from the bottom up at the already chosen lower boundary. For an operation use the same total with those raw faces. For an identity tag use the identity on a representative of the common strict face. These have the required labels by 1. The operation retains its strict mark test and the identity is marked. This is the only generic realization step. It can equivalently be included as a hypothesis on the generic labels. No assertion of strict-image fullness on a computad is used.

Induct on typing, allowing a raw telescope on the same variable list with corresponding declaration labels and required marks. Translate a type to a raw type with its label, and a term to a raw term at **any prescribed raw type** of the required label, preserving its label and requested mark.

* For an arrow translate the base and get both endpoints at that base. For a variable correct the boundary of the given variable. Conversion leaves the required label unchanged.
* For a tuple proceed in declaration order, using the raw type obtained by substituting earlier choices into the next declaration. Its label is correct by substitution. Apply the actual head or the pure generic representative above and correct the output boundary. The generic mark test still succeeds with at least the same marked arguments. For destructors obtain the marked input at a raw type of the required label and apply the destructor, including for the two inverse laws.
* For a binder, the chosen parameters give a raw bound telescope with the corresponding labels by 2. Apply the induction under that extension to obtain the body at the specified raw type, or the translated type for a type body. Apply the binding rule. By 2 the result type has the required label, so boundary correction finishes. Successive dependent slots work in the same order.

Choose the original raw context and type themselves at the end. This proves return in all finite contexts and degrees under 1–3.

### 7. Verification scope

The [script](semistrict-surface-heads-r3-2026-12-22-check.py) checks the syntax of the unit pair, raw and converted seams, path permutations, ambient substitutions, the two independent bit calculations and the finite equations for the action comparisons. The unbounded conclusions use the inductions in §§3–6. The counterexample is compatible with (H0). It uses a head in the seam and a binding rule inspecting a path in its own scope. It gives no negative conclusion for the specific kernel operations of S66(c).

## Verification (thread "Settle what the surface may identify", 2026-12-22)

*Prompt as filed: the outbox version after PR 1246, which added (C4) for cells between changes and (C5). The coordinator noted that Anthony may have sent the version from before that correction. The response refers to (C2′)–(C5), (H0) and item 10, so it answers the corrected version. The finite script runs: 4 seams, 2 raw loops, and both converted cross terms swap; 59,235 raw walks and 1,290 nonempty raw loops, all fixing; 144 reindexed edges; the triangle, unit, composition, change and inverse-square equations.*

**Verdict.** The counterexample holds for the hypotheses as written. The project's kernel lies outside its scope.

- **The gap in the prompt.** The prompt's Binders paragraph says what a body is and that congruence includes bodies. It never says how a binder's result type may depend on the body. The response's binder H uses this freedom. Its result type r₀ ⇒ r_{π_x(s)(0)} is selected by reading the body's syntax: u_i(x) counts as a transposition, everything else as the identity. That is a legitimate reading of the prompt, and the response says so itself (Scope paragraph).
- **The separation, re-derived.**
  - π_x commutes with every ambient substitution, because x is fresh.
  - π_x descends through ≈: object classes of variables are singletons, the A,U laws only reassociate and pad, and S₂ is abelian, so reassociation is harmless anyway.
  - The surface body s_* = u_i(x) ; u_j(x)^{-l} is typed through the seam B(x; 1_y) ≈ B(x; 1_y ; 1_y). Its permutation is the transposition, so H gives l ⇒ 1_z and Z gives a closed object.
  - Over the raw theory, every loop at x lies in the tree of B-objects at x and has potential difference 0, so it fixes. The raw composite through P_{i,j} cancels the transposition. Z's body l ⇒ 1_z is excluded by the 𝔽₂ bit invariant (|l| = 1, |1_z| = 0), which every raw 2-term respects: truth-table heads are declared only where the bits agree, and equal-image coherences have equal bit sums.
  - So there is no closed raw object, and the failure is in dimension 0. I agree.
- **Coherent, contractible actions (§§4–5).** The object comparisons P_{s,t}(v) = (u_s(a)^{-l} ; v) ; u_t(b), the truth-table heads for (C2′)–(C4), and the globular fillers from dimension 3 give (C1)–(C5) with literal substitution stability. The bit equations in the table are right. The contractibility argument reduces any two choices to the canonical body change, where every arrow B(a;s) → B(b;t) has bit |v|. I agree at argument level. So Q2's example class (actions unique up to contractible choice) does not suffice either, **for computed result families**.
- **Q3.** The example uses only the raw-parallel unit law 1_y ≈ 1_y ; 1_y, so it works for both relations.
- **The positive criterion (§6) [argument level, checked here].** Suppose labels are preserved by every constructor and by substitution, contain the wide A,U word identifications and (ii), and are respected by every binder's bound declarations and result type (condition 2). Suppose also that every pair of literally parallel raw terms with equal labels has a marked raw comparison (condition 3). Then T_≈ is conservative, with return.
  - The proof translates a surface derivation to a raw one at any prescribed raw type of the same label. It corrects faces one dimension at a time with the comparisons of condition 3, by whiskering, and uses tree fullness for generic heads whose faces were written with conversions.
  - I re-derived the face correction. The corrected faces are literally parallel to the requested ones by the induction, and whiskering by a comparison of identity label keeps the label because labels contain the wide unit laws.
  - In the counterexample, condition 2 fails for H. B(x;i) and B(x;j) must have equal labels, but H's result type is not determined by the body's label.

**What it means for the project.** The question is whether the kernel's formers fall in §6's safe class.
- **Condition 2 holds for the template binders, and is open for the computed shapes.** FULL's Full(L; x. c ms), ι and η (spec §6.8) and SUB (spec §6.9) build their result types from one fixed expression in which the body occurs only by substitution. So do BREP's ∀Δ.Φ, π, Λ, β and η for a fixed bound context. DES has no binder: its heads t⁻ˡ, t⁻ʳ, λ, ρ have fixed types. For these, condition 2 holds for any labelling that is a congruence preserved by substitution, provided marks respect labels. Coherence marks, which are read off 𝔉-images, and declared marks both do. The computed shapes are different. Cone(Γ; c) (spec §5), Tr_n(Γ; c) and Desc^μ(Γ; γ) (spec §9.2) enter the limit rules, BREP, INIT and DESC, and they are computed from Γ by a recursion that inserts chosen fillers. The independent check (`../../reviews/semistrict-surface-heads-r3-2026-12-22.md` §4) points out that P(coh_{Q,B}[γ]) = Π(Q, B)[Cone(γ)] with Π a chosen filler. So the cones over (f ; g) ; k and f ; (g ; k) use different fillers, and they have equal labels only if the labels identify those fillers on the join context. I had first read these shapes as depending on γ only by substitution, which overlooks this. Condition 2 for them is therefore a real check: either the labels identify the two fillers, or condition 3 supplies raw comparisons between them. Relative coherence on join contexts is the natural source.
- **Condition 2′** (added by the independent check): the side conditions of each rule, such as `inv` premises, positivity and restrictions on the shape of Γ, must depend only on labels or be preserved by the translation. For the kernel, this is to be checked rule by rule.
- **Condition 1 holds** with labels := the surface relation ≈, or any coarser congruence preserved by substitution.
- **Condition 3 is the open part.** It asks for a marked raw comparison between **any** two literally parallel raw terms with equal labels, and that comparison must itself have the label of an identity.
  - The natural proof is by induction on the term: a word layer by raw coherence with opaque heads, heads by their actions (C1), binders by body actions.
  - Two things are not yet established. First, the label relation is generated on untyped expressions, so a chain between two raw terms may pass through terms that are typed only by conversion. The induction therefore needs normal forms for labels, that is, a confluent rewriting of the label relation. Second, the action cells of the kernel's formers (Λ of a transported cone, DES comparisons) are not ≈ an identity, because there is no definitional β/η. So the labels must be coarsened to make action cells of label-trivial cylinders label-trivial, and condition 3 must then be shown for that coarser relation. Coherence of the actions, (C3)–(C5), which §§4.2–4.3 of `../../r222-full-kernel.md` give at sketch level for DES and BREP, is what that coarsening needs.
- **What depends on it.** The scope of T₁'s promise and of the surface's conversion rule. That means whether conversion may act inside head arguments, binder bodies and marks (`../../two-tier-redecisions.md` §1.1: "Gaps that need congruence under a head, binder or mark … are not covered (S66(c))"). Until condition 3 is settled for the kernel, T₁ promises only T₀'s core for such gaps.
- The counterexample uses a binder that inspects its body's syntax, which no kernel former does, so no rule changes now. Conjecture 4.1″ is **false for computed result families** and **open for template signatures**. For template signatures, §6 reduces it to condition 3.
