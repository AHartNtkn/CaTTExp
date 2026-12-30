# Chapter 5. Cylinders, cones and naturality cells

This chapter adds **no rules**. It describes programs that write contexts and terms, and the kernel checks what they write like any other input. They are needed because the contexts of this theory are large. The cone over a diagram, for example, has one entry for each cell of the diagram, and the types of those entries need pastings that nobody wants to write by hand.

The constructions, in order:
- §5.1: a cell between any two terms that have the same strict meaning;
- §5.2: the naturality cell of a coherence;
- §5.3: the cylinder Γ ⊗ D¹, whose maps are transformations of diagrams;
- §5.4: the cone and the cocone over a diagram, whose maps are used for limits and colimits;
- §5.5: a term for each cell of a Gray tensor of pasting diagrams.

**Notation.** F(Γ) is the free strict ω-category on Γ, and Free(Γ) is the free weak one (chapter 4). The **strict image** π(t) of a term t over Γ is the cell of F(Γ) that t names. A **strong Steiner** context is a context Γ such that the basis of F(Γ) has no loops, in the strong sense of Steiner. Pasting contexts, their Gray tensors and joins, and the cylinders over them are strong Steiner. ∗ₖ is composition along dimension k, in diagrammatic order.

## 5.0 Where the constructions apply

The programs are written for plain CaTT, whose coherences are checked in F(Γ). Two situations have to be kept apart when their output is used in the kernel.

**Inside one hom** 𝒦(X, C), the kernel's coherence rule is that of CaTT (chapter 2), so every construction applies as it is. This is the usual case, since the elements and the cells of an ω-category C live in 𝒦(⊤, C).

**Across objects,** the kernel refuses the coherences that invert an interchanger. So a construction applies if each coherence that it writes is of one of these kinds:
- **(H1)** at most one hom of its pasting context has cells of hom-dimension ≥ 1, and they form a vertical chain of globes. Whiskerings, vertical composites, and unitors and associators of 1-cells are of this kind.
- **(H2)** its interchanges are all inside one hom.
- **(H3)** in every mixed Gray cell that it inverts, some factor is invertible, or the later factor is pseudo (chapter 3, §3.4). This case is used through Theorem 3.5.2.

| Construction | Data needed across objects |
|---|---|
| §5.1 for 1-terms | none |
| §5.1 for higher terms | as in (H3) |
| §5.2, for a transformation given as a cylinder | naturality squares pseudo |
| naturality of a transformation α of 𝒦 itself | none: it is the Gray cell c ⊗ α, one coherence |
| §5.3.1 and §5.4.1 | none: they write contexts only |
| §5.3.2, §5.4.2 | as §5.1 |
| §5.5 | none |

## 5.1 Relative coherence (RC)

**Input.** A strong Steiner context Γ, and two parallel n-terms T, T′ over Γ with the same strict image.

**Output.** An (n+1)-term K(T, T′) : T → T′ over Γ. It is built from coherences and it is invertible.

*Why it is needed.* A coherence joins two terms over a *pasting* context. The contexts of the later sections, such as cylinders and cones, are not pasting contexts. RC says that they behave as if they were: two ways to write one strict cell are still joined.

*Example, n = 1.* Let T and T′ be two bracketings of the same path of arrows w in Γ. The path is a substitution out of a chain x₀ → x₁ → … → x_m into Γ. A chain is a pasting context, and one coherence over it joins the two bracketings. So for n = 1 any context Γ is allowed.

**Algorithm, in outline.** The recursion is on the dimension n and on the part of Γ that the common value c = π(T) uses.
1. If that part is a globe, or can be contracted to one, a single coherence is enough.
2. Otherwise c is a composite. It is divided into pieces by the poset of its decompositions (Campion; `notes/strict-equals-weak-steiner.md` §3).
3. In each piece, T and T′ are joined to terms over a pasting context. The cells for this come from calls with a smaller part or a lower dimension.
4. The local cells are glued along the poset. It is contractible for the reason that Campion's proof gives, a chain of comparable monotone maps from the identity to a constant map.

Every call is on a smaller input, and nothing is searched for. The steps and their proof are in `notes/relative-coherence.md`.

**Further contexts.** RC holds over Γ in all dimensions iff Γ is homotopical (chapter 4, §4.2). For a homotopical context that is not strong Steiner, the cell is found by a search that terminates because the cell exists. *Counterexample.* Over (x, a : 1_x → 1_x) RC fails, because of the braiding of the powers of a.

**Fullness.** A consequence is used below: if t and t′ are parallel terms, every cell π(t) → π(t′) of F(Γ) is the strict image of a term t → t′.

## 5.2 Naturality of coherences

A lax transformation of diagrams gives a cell for each variable. This section gives its cell for each composite of them.

**Input.** A pasting context Q, a coherence c over Q, and a set Y of variables of Q that contains, with a variable, every variable above it. Y says which variables move.

**Output.** The naturality cell of c over the context **Q↑Y**. This context has two copies of Q that agree outside Y, and for each y in Y a cell y↑ between its two copies. If Y is all of Q, it is the cylinder Q ⊗ D¹.

**Algorithm.** Recursion on terms.
1. The lift of a variable y of Y is y↑. The lift of any other variable is an identity.
2. For a coherence coh_{P,B}[γ], first lift the boundary. This gives two parallel terms over the cylinder of P, with the same strict image. RC joins them.
3. Substitute the lifts of γ into the result.

*Example.* For the chain x → y → z → w and its associator, the output is a 3-cell. It says that the associator is natural in the three arrows.

## 5.3 Cylinders and the Gray tensor of contexts

Maps out of Γ ⊗ D¹ are lax transformations between Γ-shaped diagrams, and maps out of D¹ ⊗ Γ are oplax ones.

### 5.3.1 Cylinders by a formula

**Input.** A context Γ in which the boundary of every variable is a variable (a *globular* context), and a length p.

**Output.** Γ ⊗ Pₚ for the path Pₚ with p edges: p + 1 copies of Γ, and for each variable x and each edge e : a → b a cell x⊗e. For the other order, cells e⊗x.

**Formula.** Write xₐ and x_b for the copies of x at the two ends of e. For an object x, x⊗e : xₐ → x_b. In dimensions 1 and 2, with ▹ and ◃ for whiskering along objects:
```
f : x → y      f⊗e : x⊗e ; f_b  →  fₐ ; y⊗e
α : f → g      α⊗e : f⊗e ; (αₐ ▹ y⊗e)  →  (x⊗e ◃ α_b) ; g⊗e
```
The first line is the naturality square of a lax transformation. In general, for x : s → t of dimension m ≥ 1, and ";" along dimension m − 1:
```
right:   x⊗e : (s⊗e) ; L_m(x_ε)  →  R_m(x_ε′) ; (t⊗e)        (ε, ε′) = (b, a) for m odd, (a, b) for m even
left:    e⊗x : L′_m(xₐ) ; (e⊗t)  →  (e⊗s) ; R′_m(x_b)
```
L_m, R_m, L′_m and R′_m whisker a cell so that the two sides fit. They are the identity for m = 1, and for m ≥ 2, with ▹ and ◃ along dimension m − 2, s x and t x for source and target:
```
L_m^x c  = R_{m−1}^{sx} c ▹ (t s x)⊗e        R_m^x c  = (s s x)⊗e ◃ L_{m−1}^{sx} c
L′_m^x c = L′_{m−1}^{sx} c ▹ e⊗(t s x)       R′_m^x c = e⊗(s s x) ◃ R′_{m−1}^{sx} c
```

### 5.3.2 The Gray tensor with a globe

**Input.** A context M whose strict ω-category has a loop-free basis (in the weaker sense of Steiner), and n ≥ 1.

**Output.** A context T_n M with F(T_n M) ≅ F(M) ⊗ Dⁿ, and a translation of terms over M into terms over T_n M. The same for Dⁿ ⊗ M.

**Algorithm.** For each variable x of M and each cell y of Dⁿ there is a variable x_y. Its type is a *template* that depends only on the dimensions of x and y, filled with the variables for the boundary of x. A coherence of M is translated by a second template, one for each coherence. Both kinds of template exist by RC, since M ⊗ Dⁿ is again homotopical.

*Example.* If M is an arrow and n = 1, T₁M is the lax square. If M is a pair of composable arrows, T₁M is the cylinder of §5.3.1.

**Only globes.** For two loop-free contexts M and N in general, the strict chain-complex formula for M ⊗ N can have cells that the Gray tensor lacks. So this construction tensors only with globes.

**The Gray tensor of two pasting contexts** Γ ⊗ Δ is a context in the same way, with one variable x ⊗ y for each x in Γ and y in Δ.

## 5.4 Cones, cocones and transfor shapes

### 5.4.1 The cone over a globular context

**Input.** A globular context Γ and a name c for the apex.

**Output.** Cone(Γ; c): the entries of Γ, then c : ⋆, and for each variable t of Γ a leg p_t.

**Formula** (Mikhail).
```
p_x : c → x                                                                    x an object
p_t : p_{τt}  →  p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} ( … (p_{σᵐt} ∗₀ t)))         dim t = m ≥ 1,  σ and τ for source and target
```
*Example.*
```
f : x → y      p_f : p_y → p_x ∗₀ f
α : f → g      p_α : p_g → p_f ∗₁ (p_x ∗₀ α)
```
So the triangle over f commutes only up to a directed cell, and the cell runs from the leg p_y to the composite. The strict ω-category on Cone(Γ; c) is the join of a point with Γ.

### 5.4.2 The cone over any finite context

**Input.** A finite context Γ whose types are built from variables and coherences.

**Algorithm.** The leg p is extended from variables to terms:
```
P(x)              := p_x
P(coh_{Q,B}[γ])   := Π(Q, B)[Cone(γ)]
```
Cone(γ) sends q to γ(q), c to c, and p_q to P(γ(q)). Π(Q, B) is a cell over Cone(Q; c) that says how the legs over Q combine to a leg over the coherence. It exists by RC on Cone(Q; c).

*Example.* For a 2-cell τ : f ∗₀ g → h the leg p_τ starts at p_h and ends at P(f ∗₀ g) ∗₁ (p_x ∗₀ τ). Here P(f ∗₀ g) is made from p_f and p_g.

**Who chooses.** The kernel computes no cone. The rule for last structures (chapter 9, §9.3) takes a cone as a context, and checks that its entries are well typed. The cells Π(Q, B) and the bracketing in §5.4.1 are choices of the program, and they can be read in the cone that it writes. Two choices give two cones over the same diagram, with a map between them whose comparison cells are terms.

### 5.4.3 Cocones and transfor shapes

- **The cocone** Cocone(Γ; c) is the cone with odd dimensions reversed. For f : x → y its legs are q_x : x → c, q_y : y → c and q_f : q_x → f ∗₀ q_y.
- **Tr_k(Γ; c)** is the context of a k-transfor between cones with apex c. A cone is a 0-transfor. A 1-transfor is two cones with a lax transformation between them, that is, a map of cones. In general it is the cylinder Dᵏ ⊗ (–) on the legs, with Γ fixed. It uses the cells of §5.2, applied to the boundaries of the legs. Tr_k(Γ; c) contains Tr_l(Γ; c) for every l-cell of Dᵏ.
- **coTr_n(Γ; c)** is the same for cocones, with the tensor factors in the other order. It has an entry N(v, l) for each variable v of the cocone and each cell l of Dⁿ. Across objects the cells of §5.2 cannot be used directly, since the kernel accepts them only over pasting contexts. So for each coherence over a pasting context Q, one cell over coTr_n(Q; c) is chosen, by fullness (§5.1), and it is then substituted. The result does not depend on the choice, up to an equivalence that fixes Γ.

## 5.5 Canonical Gray terms

To read off the components of a lax cell needs no construction. To *introduce* one from components needs a way to fill Gray-shaped contexts.

**Input.** Pasting diagrams P₁, …, P_k.

**Output.** For every cell of the strict Gray tensor P₁ ⊗ … ⊗ P_k, a term over the context of that tensor whose strict image is the cell. The terms are compatible with maps between the Pᵢ, up to comparison cells.

*Size.* Written as trees, these terms are larger than any polynomial in the size of the input. There are descriptions of them of polynomial size, from which a program can write them.
