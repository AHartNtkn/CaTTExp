# Conservativity of semistrict associativity under congruence for heads and binders with weak cylinder actions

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
  - (i) w ≈ w′ for raw-parallel words equal in the free algebra satisfying associativity and unit laws (A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z); U: 1 ∗ₖ x = x = x ∗ₖ 1 and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b);
  - (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted and every well-typed σ.
- Examples. Raw-parallel instances of (i) include rebracketing a top composite, removing a unit factor from a top composite, 1_{f ∗ₖ g} ≈ 1_f ∗ₖ 1_g, and 1ₓ ▷ (a ; b) ≈ (1ₓ ▷ a) ; (1ₓ ▷ b), where 1ₓ ▷ – is whiskering by an identity arrow and both sides equal a ; b by U. The laws (f ; g) ▷ c = f ▷ (g ▷ c) and 1ₓ ▷ c = c for a single whiskering are not raw-parallel, because the two sides have different types.

**Conversion and conservativity.** T_≈ is T plus the rule: from Γ ⊢ t : A and A ≈ B with Γ ⊢ B, conclude Γ ⊢ t : B. T_≈ is *conservative over T* if every T-type over a T-context that is inhabited in T_≈ is inhabited in T.

**Invertible cylinders.** For a context Δ, Cyl(Δ) is the context with two copies Δ⁰, Δ¹ of Δ and, for each variable x of Δ, a cell x̃ marked `inv`:
- for an object x, x̃ : x⁰ → x¹;
- for f : x → y, f̃ : f⁰ ; ỹ → x̃ ; f¹;
- for a higher cell, x̃ fills the square formed by x⁰, x¹ and the cylinder cells of its boundary, whiskered and composed by the standard coherences. This is the construction of path or cylinder types in Markakis, *Naturality for higher-dimensional path types* (arXiv:2501.11620), with all cylinder cells marked invertible.

Write ι⁰, ι¹ : Cyl(Δ) → Δ for the two end substitutions (each variable of Δ goes to its copy in Δ⁰, resp. Δ¹).

**Weak reflexivity.** For every context Δ there is a substitution ρ_Δ : Δ → Cyl(Δ), the reflexivity cylinder. It sends x⁰ and x¹ to x, and x̃ to the canonical invertible comparison of its type. For f : x → y this is the unitor comparison f ; 1_y → 1_x ; f, and at higher variables it is the coherence fitting the square (Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types*, arXiv:2501.11620). It is not an all-identity tuple: 1_f does not have the type f ; 1_y → 1_x ; f, and T has no conversion. For head-free Δ, ρ_Δ is built from coherences. When a type in Δ mentions a head g, the component of ρ_Δ there uses g's (C2′) cell below. So ρ is defined by recursion along the signature (heads in formation order), using the (C2′) cells of earlier heads.

**Actions.** A head h has a **weak invertible cylinder action** if there is a T-term h̃ over Cyl(Γ_h) such that
- (C1) h̃ has the cylinder type from h[ι⁰] to h[ι¹] (for an object former, h̃ : h[ι⁰] → h[ι¹]) and is `inv`;
- (C2′) h̃[ρ_{Γ_h}] is joined to the reflexivity cylinder of h at the identity (the component of ρ at the type A_h, applied to h) by an invertible cell of the next dimension.

The term h̃ may use other heads. A signature is **closed under actions** if every head, including those used in the actions, has a weak invertible cylinder action.

**Binders.** A binding head takes, besides its free parameters, a body: a term or type over an extended context Γ, Ξ (for example a representability former ∀Ξ.Φ with factorization Λ and invertible comparisons β, η). Congruence includes bodies: if Φ ≈ Φ′ over Γ, Ξ then B(Φ) ≈ B(Φ′). A binder has a **body action** if for each invertible cylinder between bodies over Γ, Ξ (an invertible cell, or a cylinder over Cyl(Ξ)) there is an invertible cylinder between the binder applications, satisfying (C1)–(C2′) in the body variable.

## 2. What is known

1. **Head-free case (H0).** For CaTT_G **without marks, destructors or heads**, T_≈ is conservative over T in every finite context and degree, in the variable form (unpublished; rank induction with strict temporal rows, returned along a span of raw globular trivial fibrations). The same holds for the wide relation, in which clause (i) applies to all words equal in the free A,U-algebra, not only raw-parallel ones. Nothing is known for marks and destructors: congruence under t⁻ˡ, t⁻ʳ, λ_t, ρ_t is itself an instance of Q1, with the destructors as heads. *Q1 below takes (H0) only for that bare kernel and treats the destructors as part of the signature.*
2. **Opaque heads.** If no step of a T_≈ derivation is a congruence step inside a head's arguments or a binder's body, (H0) gives conservativity by abstracting head subterms as variables.
3. **Generic heads fail.** A head h with arity (x, y : ⋆, f : x → y), type ⋆ and no other rules: over a → b → c → d, the type h[a, d, (f;g);k] → h[a, d, f;(g;k)] is inhabited in T_≈ and not in T. Object terms are coloured by whether they are literally the first application, and every derivable 1-cell preserves the colour (machine-checked).
4. **A level-wise invertible cylinder action at ≈-related arguments is necessary** for conservativity.
5. **Literal reflexivity is degenerate.** If (C2′) is replaced by "on the all-identity degenerate cylinder, h̃ is joined to the identity", that tuple types only when Γ_h has object parameters only, and if every head other than the destructors is of this kind, conservativity follows, by rigidity of object trees, from conservativity for the kernel with marks and destructors only (which is not known, see item 1).
6. **Dimension-raising lemma (signatures without binders).** In this item "head" means a head other than a destructor; the weight argument covers the destructors directly, so they do not supply the head of higher dimension. In a signature without binders: if the actions used on the output boundary of h do not use h, a C1 action of a head of nonempty arity and output dimension m needs a head of nonempty arity and output dimension > m (an invariant weight counting occurrences of h[ι⁰]). So a signature closed under actions, in which the actions are fixed in an earlier part of the signature, has heads of unbounded dimension or only nullary heads. If every head has object type, every head is nullary. The weight argument excludes every non-nullary former of output dimension m + 1, and a binder can be such a former. So with binders the lemma holds only if binders are counted as formers of nonempty arity.
7. **Free-parameter actions do not suffice for binders.** An object-valued binder whose body is a closed term over the line a → b → c → d (no free parameters, so its free-parameter action is trivially the identity, with all higher coherence) is a counterexample. The bodies (f;g);k and f;(g;k) give a surface arrow and no kernel arrow, by the colouring of item 3.

## 3. Questions

**Q1 (main).** Assume (H0) for the bare kernel. Let T be CaTT_G with marks and a signature, containing the destructors as heads, of heads and binders that is closed under weak invertible cylinder actions ((C1), (C2′)), with every binder also having a body action. Prove that T_≈, with ≈ a congruence for every former including binder bodies, is conservative over T in every finite context and degree. Or give a counterexample satisfying these hypotheses.

**Q2.** If the hypotheses of Q1 are not enough, give the weakest additional coherence on the actions (for example, preservation of composition of cylinders up to invertible cells, or a full coherent functor on the ω-category of cylinders) that makes Q1 true, with a counterexample showing that it is needed.

**Q3.** Does the answer change for the wide relation of item 1, in place of the raw-parallel one?

## 4. What counts as an answer

A proof or counterexample covering every finite context, degree and signature satisfying the hypotheses. A result only for bounded signatures or object-valued heads is not an answer by item 6.

---

## Researcher response (filed 2026-12-22)

### A square of closed bodies obstructs conservativity

**Q1 is false. Q3 has the same counterexample.** The query is a 2-type in the empty context. Its surface proof uses just the top unit law on arrows, congruence in closed bodies and vertical composition. The signature has actions in unbounded dimension, including actions for the comparison heads themselves and for all four destructors.

**Q2 has no weakest set of additional invertible comparison laws in general.** Two specific composition triangles will each suffice to repair the example. Even *all* invertible comparisons common to the two repairs fail to suffice. There is also a conservative extension with exactly the original marked comparisons in low dimensions. These are different obstructions to asking for a least sufficient collection of diagrams and to asking for a necessary and sufficient coherence condition. Sections 5–7 specify the order on laws and the scope of these statements.

The distinction that matters is between a comparison **for each** change of closed body and compatibility of comparisons for **successive** changes. Another distinction matters for Q2. The requested return is an inhabitant, with no requirement for a mark on it. This refutes the general assertion with binders. The binder-free subproblem and the particular representability formers with additional laws are separate questions.

#### 1. The four sides

Use the closed-body convention of item 7 of the question. Bind the point $x:\star$. A body is a closed expression in this scope of type $x\to x$. In particular put
$$
 a_0=1_x,\qquad a_1=1_x;1_x,\qquad b_{ij}=a_i;a_j.
$$
The two $a$'s are distinct and raw-parallel, and $a_0\approx a_1$ by (i). All four $b$'s are literally distinct. A semicolon inside a formula denotes execution order.

Take a constant object $C$ and these binding heads, with no free parameters and a single body $s$ each. Indices $i,j$ range over $0,1$.
$$
 B(s):\star,\qquad
 L_j(s): C\longrightarrow B(s;a_j),\qquad
 R_i(s): C\longrightarrow B(a_i;s).
$$
The outputs use ordinary substitution of the body in the displayed expression under the same bound point. Each $L$ and $R$ may be marked, and we mark them. Write $X_{ij}=B(b_{ij})$. The two arrows at corner $ij$ are $L_j(a_i)$ and $R_i(a_j)$, both from $C$ to $X_{ij}$.

Add three **ordinary nullary** 2-heads
$$
 d_{10}: L_0(a_1)\Rightarrow R_1(a_0),\qquad
 d_{11}: R_1(a_1)\Rightarrow L_1(a_1),\qquad
 d_{01}: L_1(a_0)\Rightarrow R_0(a_1).
$$
Mark all three. Ask for
$$
 \boxed{\quad L_0(a_0)\Rightarrow R_0(a_0)\quad}                         \tag{1}
$$
over $C\to X_{00}$. This is a literal raw type.

In the surface the chain reads
$$
 \begin{aligned}
 L_0(a_0)&\approx L_0(a_1)
 \overset{d_{10}}{\Longrightarrow} R_1(a_0)\approx R_1(a_1)\\
 &\overset{d_{11}}{\Longrightarrow} L_1(a_1)\approx L_1(a_0)
 \overset{d_{01}}{\Longrightarrow} R_0(a_1)\approx R_0(a_0).
 \end{aligned}
$$
More precisely, take $C\to X_{00}$ as common type, use conversion on each arrow, form the three 2-types at that common type using the indicated representatives, convert each $d$ to its 2-type, then use two binary vertical composites. This works for both relations without (ii).

#### 2. The comparison arrows and their weights

Use $V=\mathbf F_2^2$, writing $0=00$, $e=11$ and $q=10$ for **weights**. The two coordinates distinguish two possible repairs later. Either coordinate alone separates (1).

For each pair of distinct literal raw bodies $s,t$ introduce an ordinary marked constant
$$
 P_{s,t}: B(s)\longrightarrow B(t).
$$
Write $P_{s,s}=1_{B(s)}$. The subscripts of a constant name are metatheoretic labels. It has empty arity. In particular the action of $B$ for each supplied closed body comparison is witnessed by an actual term. We do not postulate a further binder taking a *variable comparison* as argument. That stronger uniformity is absent from the question's body-action clause. These choices work for **every** comparison between the indicated ends, including if the comparison is given over the cylinder of the point. Weakening or substituting ambient parameters fixes them. The constants themselves will have actions.

Here and below there is no recursion problem with the set of indices. One can first take all the raw loops on the point generated by identities, arrow coherences and the two inverse operations with their mark premises. These are exactly the possible raw bodies in the final signature. Indeed, object syntax separates $x$ from $C$ and all $B$'s. By induction every arrow in this scope has both ends in one part. The arrows at $x$ use only that part. An arrow coherence is an identity or a path along a line, and an inverse reverses its input. No later operation of output dimension at least two enters an arrow. Section 3 gives the low-dimensional arity check. Thus we can name all the constants in advance. Equivalently generate the closed syntax in stages.

Give $L_j(s)$ and $R_i(s)$ weights $l_j(s),r_i(s)$ as follows.
$$
 l_0(s)=r_1(s)=0,\qquad r_0(s)=e,\qquad
 l_1(s)=\begin{cases}e&s=a_0,\\0&\text{otherwise}.\end{cases}
$$
For the weight $p$ of $P$ require
$$
 \begin{aligned}
 p(s;a_j,t;a_j)&=l_j(t)-l_j(s),\\
 p(a_i;s,a_i;t)&=r_i(t)-r_i(s).
 \end{aligned}                                                       \tag{2}
$$
Here the comma separates the two *whole* bodies. A row and a column meet in just one expression, by injectivity of the raw binary constructor. Hence both prescriptions on a pair can apply together only on the diagonal, where both give zero. Give $P_{b_{00},b_{11}}$ and the reverse weight $q$. Put zero on every remaining pair. This defines $p$ everywhere, including the identity convention.

The table records the two views of each corner.

| $ij$ | $l_j(a_i)$ | $r_i(a_j)$ |
|---|---|---|
| 00 | 00 | 11 |
| 10 | 00 | 00 |
| 11 | 00 | 00 |
| 01 | 11 | 11 |

In particular all three $d$'s preserve weights. A comparison changing $s$ to $t$ in $L_j$ requires the square
$$
 L_j(s);P_{s;a_j,t;a_j}\ \Longrightarrow\ 1_C;L_j(t).              \tag{3}
$$
The analogous $R_i$ square uses the second line of (2). Both squares preserve weight, for arbitrary bodies. This explains why a separate action along each side can coexist with the mismatch in (1).

#### 3. Completing the signature

Here is a precise supply of comparison heads. It makes the verification of all-dimensional closure short and permits a test of *all* common comparison laws for Q2.

**Low syntax.** In a telescope, assign a bit to each arrow variable. Evaluate an arrow in coordinate $k=1,2$ by using the $k$-th bits of the constants and binders above, zero on identities, addition along the generic path for an arrow coherence and negation on either chosen inverse. A valuation is admissible in this coordinate if it equates the weights of the two faces of each *marked* 2-variable. No condition is imposed by an unmarked variable or a variable of higher dimension. The two coordinates are tested independently, even when one of the sets of valuations is empty.

For clarity, the following facts about the kernel justify this calculation.

* A head-free object is a variable. An arrow operation has a line as arity and reads the whole path. An arrow coherence in the equal-image case has the point as arity. A 2-operation has a line with one nontrivial column consisting of a vertical string of 2-generators. Indeed the total dimension is one plus the sum of the dimensions of the desuspended columns. In dimension two there is just one dimension-one factor. A 2-coherence in the equal-image case uses only a line or a point since its two generic arrow expressions have that support bound. These checks also follow by induction on head formation using the variable condition. In particular generic 1- and 2-heads cannot take hidden higher inputs.
* The weight of a substituted arrow is its evaluation with the substituted arrow weights. For the closed binders and the named constants this uses that substitution fixes the index. For a generic line it is concatenation of path sums.
* At a 2-operation the endpoint sums agree if each input 2-generator has equiweight faces. For a **marked** such operation each 2-generator must have been supplied marked. To see this, map the generic diagram to the strict 2-category with one object, one arrow and 2-endomorphism monoid $(\mathbb N,+)$. Send a chosen unmarked 2-generator to 1 and the others to 0. This respects all the adjoined inverses, including inverses on arrows. The total string uses the chosen generator once and has no inverse there. This contradicts the mark test if any input was unmarked. For the equal-image case the two paths have the same sum without assumptions.

**Marked 2-heads.** Over each finite telescope of objects, arrows and marked 2-variables, for every raw parallel pair $f,g$ of arrows, add a fresh marked 2-head $f\Rightarrow g$ if
$$
 \text{in each coordinate, every admissible valuation gives } |f|=|g|.       \tag{4}
$$
Only existing low syntax occurs in these declarations. In particular a marked 2-variable has a type given just by arrows. This is a set of ordinary free symbols with fixed arities, determined by finite truth tables. There is no new inference rule testing arguments at application time. The same provision supplies terms in arbitrary larger telescopes by projecting onto the indicated variables. Variables of dimension at least three and unmarked 2-variables cannot occur in the retained declarations.

**Higher heads.** For each $n\ge3$ add a marked $n$-head on the generic parallel pair of $(n-1)$-cells, with their common globular boundary. Its input cells need no marks. Thus every higher raw type has a marked filler by literal substitution, also when the faces are compound.

**Two optional unmarked heads.** Include the following heads in the example so Q2 can be tested on the very same presentation. Abbreviate $P_{b_{ij},b_{mn}}$ by $P_{ij,mn}$, and put
$$
 U=P_{00,10};P_{10,11},\quad W=P_{00,01};P_{01,11},\quad D=P_{00,11}.
$$
Their weights are respectively $00,11,10$. In particular transporting from $00$ to $11$ via $10$ or via $01$ produces parallel arrows with distinct weights. The *defect* of a parallel pair is the difference of its weights. Define the raw triangle types
$$
 A_U=(U\Rightarrow D),\qquad A_W=(W\Rightarrow D).
$$
These are actual composition comparisons for the $B$-action. The four $b$'s are words over the point with equal strict image and full support. The side comparisons exist by the coherence rule and are marked. Acting on a composite of two of them gives $D$ by the choice in §2.

For each $A\in\{A_U,A_W\}$ add an **unmarked** 2-head
$$
 (z:A\ [\mathrm{inv}],\ y,y':\star,\ f,g:y\to y')\quad\vdash\quad
 H_A[z,y,y',f,g]:f\Rightarrow g.                                     \tag{5}
$$
The premise $z$ is a single marked 2-variable with closed boundary. The two types have defects $10$ and $01$. Neither is equiweight in both coordinates. Call the resulting theory $T$. No use of (5) is needed for Q1, and the same counterexample works in the presentation just through the higher heads.

### All action obligations

Use the stipulated full squares, with their actual brackets.

1. At $C$ use $1_C$. At $B$ use $P_{s,t}$ on body changes. On the reflexive input this is literally the identity, with its identity 2-comparison. The free actions on the fixed closed indices use the same diagonal choices. All object reflexivity legs are therefore literal identities.
2. Each constant arrow has the usual invertible comparison $f;1\Rightarrow1;f$ on the arrow disc. Use (3) and its column version for changes of body, available marked by (4) in the empty telescope. The boundary action on the composite body is precisely $P$ at its two ends, independently of the particular induced comparison. For instance composing the given change with the fixed factor by whiskering gives a comparison of those bodies. At reflexivity these squares and the actual reflexivity squares are parallel. A marked 3-filler supplies (C2′).
3. For either inverse of a marked arrow $f:x\to y$, the generic cylinder has a marked square implying $|f^0|+|\widetilde y|=|\widetilde x|+|f^1|$. Thus $-|f^0|+|\widetilde x|=|\widetilde y|-|f^1|$. This is exactly (4) for the inverse square. Use the generic marked head and a marked 3-filler for its unit comparison. For an arrow coherence, summing the successive square equations cancels the intermediate object legs. This gives the required marked square as well.
4. For **every** head of dimension $m\ge2$, including both inverse laws, the higher inverses, the $d$'s, (4), (5), and the higher fillers themselves, substitute the two prescribed pastes into the $(m+1)$-filler. At weak reflexivity substitute the prescribed parallel pair into the $(m+2)$-filler. These are generic terms in the required contexts. The filler declarations use only globe variables, so their types are available independently of any action choices. There is no descending requirement to obtain one top-dimensional action from itself.

Use the question's pure reflexivity on head-free contexts. In mixed telescopes proceed in declaration order. At arrows the legs are identities and the actual disc unitor fits. From the next dimension on, after the already fixed lower comparisons are used, every required reflexivity type has dimension at least three and has the specified filler. In particular this construction never supplies $1_f$ at the unitor type. All choices used for heads can be fixed on their generic arities before substitution. For closed bodies the choices are indexed by their actual closed inputs, as in §2.

#### 4. Separation and the wide relation

**Lemma.** Every closed 2-term of $T$ has equiweight faces in both coordinates, irrespective of its mark.

Induct on the finite term with its actual argument derivations. The three closed heads satisfy the table. In (4) the images of the marked variables have equiweight faces by induction, so the evaluated arrow tuple is admissible in each coordinate. A use of (5) would contain a strictly smaller proof of a triangle with nonzero defect, impossible by induction. The coherence cases are the path calculations in §3. Inverses of 2-cells reverse an equality. In either inverse law on an arrow the cancelling sum and the identity have weight zero. There are no other closed 2-term cases. In particular a high-dimensional marked filler has no operation extracting a fresh 2-face.

Now (1) has defect $11$. The lemma rules it out. The surface derivation of §1 already lives in the smaller relation, so this proves both negative answers. The example needs no assumption about the proof of H0. Its empty context, dimension two and one unbounded signature refute the fully quantified assertion.

#### 5. Two sufficient composition laws

Fix this presentation and its chosen actions. An additional comparison law requires a marked cell between **specified** parallel pastings of actions in a specified raw parameter context. Such comparisons start in dimension two, since even an object action is an arrow. A later comparison can have earlier comparisons on its boundary. A collection requires all its diagrams, possibly in all dimensions. We can even allow arbitrary raw parallel pastings, and arbitrary marked hypotheses in the parameter context.

Order collections by implication over extensions by comparison witnesses, with the initial action data fixed. A collection is weaker if it holds whenever the other holds. It is sufficient if every such extension satisfying it is conservative. This makes precise the question of which composition and higher diagrams to require. Q2 specifies no formal language for conditions. We treat alternatives to prescribing diagrams separately below.

Let $T_U$ adjoin one marked constant of type $A_U$, and $T_W$ one of type $A_W$. These are two additional laws for precisely the same $B$-action. Their own actions are supplied by §3. In either case (5) now fills **every** parallel pair of arrows, in every context. All higher types already have fillers.

Here is the low-dimensional check needed to deduce conservativity. It also applies after adding any ordinary 2-heads or higher heads to this presentation, keeping object and arrow formation fixed.

* Objects are variables, $C$ and $B(s)$. All closed objects are joined to $C$ by raw marked arrows in both directions. Indeed use $L_0(a_0)$, the $P$'s and inverses. An object query $\star$ has $C$.
* In any raw context make a directed graph with a vertex for each object variable and one vertex for all closed objects. Draw the declared arrows and the reverse edges of the marked ones. A surface arrow gives a path in this graph, and a marked surface arrow gives paths both ways. Object conversion preserves vertices. One direct check is to interpret each object variable by a separate colour and all constant and binder objects by the closed colour. No word law or (ii) has an object constructor at its root except the trivial object equality. The only changed object arguments are inside $B$. For arrows, the head cases are at the closed vertex, inverse formation uses the reverse path, and a line concatenates paths. A marked line requires each traversed edge marked by the same counting argument as in §3, now using the one-object category with arrow monoid $\mathbb N$. This proves the graph claim by induction, including conversion. Equivalently the relation on object colours can be read in the reachability preorder, with the marks interpreted by isomorphisms.
* At raw endpoints realize such a path using the declared arrows, their indicated inverses and the closed connectors at each mismatch of representatives. Use an identity for a stationary step with identical ends. All resulting composites are raw.

Thus each triangle **by itself** suffices for all finite contexts and degrees, for either surface. This conclusion is stable under further ordinary comparison heads of output dimension at least two. In particular it does not depend on selecting any witnesses for future converted derivations.

#### 6. Why there is no least collection of diagrams

**Intersection lemma.** Every fixed marked 2-comparison over the original presentation realizable in both $T_U$ and $T_W$ is already realizable in $T$, with the exact prescribed faces. This includes generic contexts, not just closed comparisons.

For $T_U$ keep coordinate 2, and for $T_W$ keep coordinate 1. In each theory, in every context, a marked 2-term preserves its retained bit at **every** admissible valuation for that bit. The new constant preserves that bit. The induction for (4) uses only the current coordinate. Variables use admissibility, and the inverse cases are as in §4. The unmarked outputs (5) need not preserve the bit, but they cannot be the root of a marked term or contribute an unmarked step to a marked 2-operation, by the mark calculation of §3. This proves the assertion independently in the two theories. The two conclusions together are exactly (4) for the proposed boundary, so a generic head in $T$ supplies the comparison. Testing the coordinates separately in (4) avoids any extension assumption on valuations.

There is no change to the available arrows or their marks. For comparisons from dimension three up simply fill the actual prescribed boundary in $T$. Consequently the lemma applies to entire towers of diagrams. After choosing the 2-comparisons, higher comparisons use those choices literally. If an earlier comparison is a parameter, keep it as a marked variable. No 2-comparison can inspect a chosen 2-term in its 1-faces. Generic choices can be substituted throughout. The same proof works for diagrams required for every head by restricting the requirements to the original heads.

Suppose a weakest sufficient collection existed. It must follow from the single $U$ triangle and also from the single $W$ triangle. By the lemma $T$ itself satisfies it. But (1) fails there. This disproves leastness, even allowing an infinite list of prescribed diagrams. It also shows the two sufficient requirements are incomparable, since the other triangle fails the retained-bit test in each repair.

The fixed presentation matters for the logic of this conclusion. A recipe assigning the weakest additional diagrams to each presentation must work here. The same obstruction applies if one orders such recipes by implication simultaneously at all presentations. Given a purported least sufficient recipe, keep it everywhere else and prescribe just $A_U$ here, or just $A_W$ here. Both recipes are sufficient by §5. Leastness forces the original prescription here to follow from both, giving the contradiction above. Q2 does not prescribe a smaller menu of uniform laws from which to pick a minimum.

**A sharp version if alternatives are allowed.** Over this presentation, for extensions by ordinary **marked** comparison symbols in dimensions at least two, the exact criterion is
$$
      (\exists\,z:A_U\ [\mathrm{inv}])\quad\text{or}\quad
      (\exists\,z:A_W\ [\mathrm{inv}])                                 \tag{6}
$$
in the empty context. Sufficiency was proved above. Conversely any closed marked 2-term with nonzero defect forces one of the triangles. Take its two actual closed faces $f,g$. In the context $z:f\Rightarrow g$ marked, every coordinate on which they differ has no admissible valuation. Choose the triangle whose defect is supported on one such coordinate. Its boundary satisfies (4) there, and substituting the given term proves the triangle. If both alternatives fail, (5) is unavailable on closed inputs and all closed marked 2-terms have zero defect. The induction of §4 now works for all closed terms, since the additional 2-symbols are marked. This contradicts return at (1). Thus neither alternative is dispensable in (6), and their disjunction is not expressible by a collection of fixed invertible diagrams. This sharp calculation is about the example, not a proposed triangle test for unrelated signatures.

#### 7. Necessity and the scope of Q2

There is a second problem even if one allows disjunctions. Adjoin instead an ordinary **unmarked** filler on the generic parallel pair of arrows, without the extra premise in (5). Call this theory $T_+$. Its action and unit use the same higher fillers. By §5 it is conservative in all contexts and dimensions. Yet the marked induction of §6 works in **both** coordinates in $T_+$. Hence the original and extended theories agree on the entire profile of available invertible comparisons at old boundaries, including in parameter contexts and for successive higher choices. In particular both triangles still fail. A full coherent functor for this chosen $B$-action would supply both.

Even rechoosing the actions cannot make them jointly functorial in $T_+$. Use the body-cell version of the question and whisker a marked $a_0\Rightarrow a_1$ by the respective fixed factors. For each of those four input changes, the marked $L$ and $R$ squares force the weight of the corresponding $B$ transport by (2). The constant $C$ leg has weight zero by (C2′). Thus the two composite transports have weights $00$ and $11$ for **any** compatible choices. The two composite input 2-cells are parallel over the point, hence connected by a marked 3-filler. Preservation of their compositions and action on that 3-cell would give a zigzag of marked 2-cells between the composite transports, contradicting the weights. So even existence of such coherent choices is not necessary for return.

Thus even an arbitrary predicate of which invertible diagrams on the given actions can be filled cannot characterize inhabitation conservativity. In the usual universal formulation of coherence laws, every required invertible diagram on the original heads would restrict back from $T_+$ to $T$. The extra head's directed output is what changes the answer. This argument concerns judgments of marked comparison, exactly the notion of invertibility asked for. It does not equate having arrows both ways with having a mark.

In summary, a least sufficient set of prescribed invertible action diagrams fails by §6. A **necessary and sufficient** test solely of availability of such comparisons fails by §7. If “coherence” is allowed to mean an unrestricted property of the entire directed theory, the logically weakest sufficient property is just conservativity itself. That reading gives no coherence law on actions. The examples do not claim that every stronger sufficient hypothesis fails, or decide sufficiency of a separately specified functorial calculus. They show why the requested weakest one with a necessity claim does not exist in the stated generality. All three arguments use the same raw-parallel conversion and remain valid for wide A,U.

#### Verification

The companion `semistrict-surface-heads-r2-2026-12-22-check.py` evaluates the raw constructors on finite body trees, checks the row and column prescriptions including their overlaps, forms the directed surface paste, and tests the coordinate implications used in (4)–(6). The all-context proofs above use induction on syntax. The finite calculation is a check on the example and the separation algebra.

---

## Verification (thread "Settle what the surface may identify", 2026-12-22)

**Verdict: Q1 and Q3 are refuted, at argument level. Q2 is answered only in the narrow sense below.** The independent check (`../../reviews/semistrict-surface-heads-r2-2026-12-22.md`, a different thread) agrees on every point.

- *Hypotheses.* I re-read §§1–3 against §1 of the prompt.
  - B is an ordinary binder on closed bodies over one bound point. Over (x : ⋆), a term of type x → x uses no ambient variable, so this is not a restriction.
  - Its body action is the family of marked constants P_{s,t}, with P_{s,s} = 1. This satisfies (C1) and (C2′) as the prompt states them, since the prompt asks for a comparison **for each** change of body and nothing about successive changes.
  - The L, R squares hold by the weight rules (2). These overlap only on the diagonal.
  - Every head of dimension ≥ 2 gets its action from the marked fillers from dimension 3 up. The (C2′) reading for compound faces does not matter, since every reading has dimension ≥ 3.
- *Surface chain.* It types at each step, using only the raw-parallel pair 1ₓ ≈ 1ₓ ; 1ₓ, congruence in bodies and two vertical composites. It does not use (ii).
- *Separation.* The case list of closed 2-terms in §4 is complete: operations (one column), equal-image coherences, the d's, heads (4) and (5), and the destructors. Each preserves both weight coordinates. Heads (5) need a triangle of nonzero defect, which is excluded by induction.
- *Scripts.* `semistrict-surface-heads-r2-2026-12-22-check.py` reproduces its counts: 677 bodies, 1,833,316 action squares, query defect 11, composition defects 10 and 01. The weight-free test of the independent check, `tools/researcher-checks/semistrict-surface-heads-r2-2026-12-22/holonomy.py`, also passes. Up to depth 3, over F₂ and over F₁₀₀₀₀₀₃, the query is outside the span of all action squares and the d's, and inside it once U ⇒ W is added.
- *Q2.* "No weakest set" holds for laws chosen presentation by presentation (§6). It does not decide a uniform law, one statement for every signature, such as "the action is a coherent functor on cylinders, composition of body changes included". §7 shows that marked comparisons alone cannot give a **necessary and sufficient** criterion. It does not exclude a useful sufficient one.

**What it means for the kernel** (carried into `../../r222-full-kernel.md` §4.2).
- The defect is the absence of compatibility between successive body changes. Its first instance is the square: U = P_{00,10} ; P_{10,11} against W = P_{00,01} ; P_{01,11}.
- The counterexample's P_{s,t} are free constants with no universal property. The kernel's formers are different. DES's comparisons are fibre-uniqueness lifts (§3.4 there), so any two composites of comparisons fill the same contractible fibre problem and are joined by an `inv` cell. BREP's comparisons are factorizations through Λ, so composites are compared through η, provided transport along composite cylinders on the diagram is compatible up to `inv` cells. That is a composition clause, which has to be added to (Nᴸ_inv).
- Conjecture 4.1′ is false as a general claim. The live statement is sufficiency of a **coherent** action, and it is the follow-up prompt `../outbox/semistrict-surface-heads-r3.md`.
