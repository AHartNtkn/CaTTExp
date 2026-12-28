# Chapter 9. Ordinary mathematics

The aim of the system is that for any ordinary structure one can build an object that behaves like an instance of it: the natural numbers, quotients, function sets, the circle, the category that a graph generates. This chapter explains the rules that do this, and shows the constructions.

## 9.0 Overview

There are two sources.
- **First and last structures** (§9.3). A *signature* is a list of operations and cells on a variable object. One rule gives its first structure, the one with a map to every other structure, and its last one, the one with a map from every other. Limits, function objects, streams and the groupoid core are last structures. Colimits, free objects, ℕ, truncations and higher inductive objects are first structures. The notation is ∀Δ for the last structure and μΔ for the first one, as in chapter 6.
- **Descent** (§9.2). A family of ω-categories over a glued object is the same as families over the pieces that agree on the overlap. This is the same rule, applied to families in place of an object. It does not follow from the rule for objects.

The other assumptions are about single objects and maps: (img) and (fill) in chapter 6, §6.8, and (prod) in chapter 8, §8.0. Some results below use them too.

None of this needs a universe. Induction, for example, comes from the universal property of ℕ, and a family over B is a map into B.

| Construction | How | Section |
|---|---|---|
| ℕ, lists, finitary W-types | first structures | 9.3 |
| free objects on graphs, circle, spheres, suspensions, with directed or invertible cells | first structures | 9.3 |
| truncations, quotient sets | first structures with a truncation datum | 9.1, 9.5 |
| streams, conatural numbers | last structures | 9.3 |
| induction, families, sections | derived from the universal properties | 9.4 |
| disjoint coproducts, effective quotients, homs of glued objects, families over graphs | descent | 9.2, 9.4, 9.5 |
| function sets | A\ᵐB of chapter 8 | 9.6 |
| colimits of families, Kan extensions, families defined by recursion | first structures and descent | 9.7 |
| lax functors | substitutions into a computed context | 9.8 |

**Notation.** [⟦Θ⟧, C] is the lax cotensor of chapter 6, §6.5, C_jC := [⟦Dʲ⟧, C], and Hom_C(a, b) is the ω-category of all arrows from a to b. A cell into C has *level* j if it is a cell of dimension j of C, that is, a cell of dimension j between maps W → C.

## 9.1 h-levels

**What is defined.** C is **n-truncated**, `trunc n`, if two parallel cells of C of level ≥ n + 1 are always joined, and cells of level > n are invertible. So
- n = −2: C is ⊤;
- n = −1: C is a proposition, any two points are joined;
- n = 0: C is a set;
- n = 1: C is a category, with sets of arrows; and so on.

**The definition as data.** Let m := max(n, 0). Let P_m(C) be the object of parallel pairs of cells of level m − 1 in C, with P₁(C) = C × C and P₀(C) = ⊤. There is a map δ_n : C_mC → P_{n+2}(C) that sends a cell x to the pair (1_x, 1_x), or to (x, x) for n = −1, and that is the map to ⊤ for n = −2. C is n-truncated if δ_n is invertible: *every parallel pair of cells of level n + 1 is a pair of equal identities.* The datum for this is a section s_C of δ_n, with its cell δ_n ∘ s_C ≡ 1. For n = −2 it is a point s_C with s_C ∘ ! ≡ 1 (sheet §9).

*Why this is one finite datum.* The pair in P_{n+2}(C) is the universal one, and every other pair is a restriction of it. For n ≥ −1 one equation is enough because δ_n has a retraction, a source map. The datum is a property.

**Use.** Let C be `trunc n`.
```
(T-fill)  u, v parallel cells into C of level ≥ n + 1       ⟹   fill(u, v) : u → v, and it is invertible
(T-inv)   n ≥ 0,  u a cell into C of level n + 1            ⟹   u is invertible
(T-ctr)   n = −2,  c : ⋆                                    ⟹   a map c → C
```
C also has the `grpd_{max(n+1,1)}` datum of chapter 3. The converse fails: `grpd_k` says that cells are invertible, and `trunc n` also that they exist between any two parallel ones.

**How an object is shown to be truncated.** No rule concludes `trunc n`: one gives the datum. For most objects a library term does it.
```
(T-var)    a variable may be declared with the datum, C : ⋆^{≤n}
(T-cum)    trunc n  ⟹  trunc (n + 1)
(T-unit)   ⊤ is trunc (−2),  the empty object ⊥ is trunc (−1)
(T-lim)    a limit of n-truncated objects, with any marking, is n-truncated
(T-hom)    C trunc n  ⟹  Hom_C(a, b) trunc (n − 1),   n ≥ −1
(T-exp)    B trunc n  ⟹  A\B and B/A are trunc n,  for every A
(O-init)   a first structure whose signature gives its carrier the datum has it, if the carrier is unbased
           or its base has the datum;  so (T-trunc): ‖A‖_n is trunc n
(T-init)   first structures with operations K × ∏ⱼ[Aⱼ, X] → X,  K an n-truncated groupoid,
           are trunc n,  n ≥ 0;  also ℤ
(T-coprod) coproducts of n-truncated objects are n-truncated, n ≥ 0
(O-colim)  a pseudo colimit of grpd_k objects is grpd_k;  directed cells of dimension < k, indexed by groupoids,
           may be added
(T-hom-pt) C is trunc n if its homs between points, taken over the core of C, are trunc (n − 1), n ≥ 1
```
(T-init), (T-coprod) and (T-hom-pt) use descent. *Why the carrier's base matters in (O-init).* Let X be over ⟦D¹⟧, with the condition that every arrow of X over an identity is invertible, and with a section ⟦D¹⟧ → X. The first structure is ⟦D¹⟧ itself, and it is not a groupoid. *Why (O-colim) is about pseudo colimits.* ⟦D²⟧ is made from points by attaching directed cells, and its 2-cell is not invertible. *Examples.* ⊤ ⊔ ⊤ is a set by (T-coprod), ℕ and the trees with finite branching by (T-init).

**Truncation is not closed under colimits.** The circle is a colimit of points. So there is no general rule for first structures.

**Free categories.** The free category on a graph of sets is 1-truncated (T-graph). By descent its arrows are the paths in the graph (§9.4), and these form a set.

## 9.2 Fibrations and descent

### Fibrations

A family of ω-categories that varies functorially over X is a map p : E → X in which arrows of X can be lifted: given a point e of E and an arrow f : p(e) → x, there is an arrow e → f_!(e) over f, and it is the first one: every other arrow out of e, over a composite f · g, factors through it. This is a *cocartesian fibration*. It has to hold in every dimension.

**As data** (sheet §7, Fib(X)). As with groupoids, it is enough to lift one arrow, the universal one. Let T E := E ×_X [⟦D¹⟧, X] be the object of pairs (e, f) with f an arrow out of p(e). The data are
- α : T E → E, which sends (e, f) to f_!(e), with p ∘ α ≡ the target of f;
- ℓ : pr → α, the arrow e → f_!(e), lying over f;
- the statement that ℓ is *cocartesian*.

An arrow a : u → v of E is **cocartesian** if every arrow m out of u whose image factors through p(a) factors through a, in one way: an arrow w out of v is the same as an arrow m out of u together with a factorisation of p(m) through p(a). The arrows of the two kinds form two last structures L(v) and R(a). There is a map χ(a) : L(v) → R(a), composition with a, and the statement is Inv(χ(a)). Here u and v may be maps T → E, as they are for ℓ, with T = T E.

*Why this is enough in every dimension.* L(v) and R(a) are objects, so Inv(χ(a)) speaks about arrows and all higher cells between them. No infinite list of clauses is needed. The datum is a property of p.

*A detail for use.* The arrow ℓ lies over f only up to the cells o and c. So a factorisation through f is moved along o and c before the condition is applied (sheet §7, `move`).

*Examples.* 1_X and X × F → X are fibrations. The free fibration on a point a of C is a ↓ C → C, whose points are the arrows out of a. Every map to a groupoid is a fibration (`notes/fibrations-by-lifts.md` §4).

**What follows from the data,** without any rule:
- *Transport.* An arrow c : c₀ → c₁ between maps B → X gives a map tr_c from the restriction c₀*E to c₁*E, and a lift from e to tr_c(e).
- *Base change* along any map, and *composites*.
- *Directed path induction.* A map of fibrations from a ↓ C to E is the same as a point of E over a. One gives a function on all arrows out of a by its value on the identity. The same holds for the free fibration on any map q : Y → C, whose points are pairs of a point y and an arrow out of q(y): maps of fibrations out of it are maps Y → E over q. It is false for maps that need not preserve lifts.

**A map of fibrations** is a map over the base that sends the arrows ℓ to cocartesian arrows. It then sends every cocartesian arrow to one.

**Two variances.** In a *cartesian* fibration arrows are lifted at their target. It is obtained by reversing the cells above the maps (chapter 2, §2.7). Fib^+ and Fib^− denote the two.

**Two sides.** A transformation between maps T → E is a multimap out of T and ⟦D¹⟧, with ⟦D¹⟧ after T or before it. The definition above uses the first kind throughout. With the second kind one gets the *mirror* definition. The two agree over a base whose 2-cells are all invertible. Over a base with directed 2-cells, a 2-cell f ⇒ g acts from the action of f to that of g on one side, and the other way on the other side. So there are four kinds of families over a 2-category: covariant or contravariant in arrows, and covariant or contravariant in 2-cells (`notes/descent-four-variances.md`).

### Descent

**The rule** (sheet §§6, 7). *Families over the pieces of a glued base, with a map between them over the overlap, glue to a family over the base whose restrictions are the given ones.* This follows from first structures over ⋆ (§9.3). A glued base is a first structure μΔ. Declare the same entries again for a carrier X over ⋆, each over the given family. The result U′ has a family El, and it has the structure of Δ, so there is a map μΔ → U′. The glued family is El pulled back along it. Every case comes from two.
- **≡.** The base is a pushout B ⊔_A C. Given are fibrations E_B over B and E_C over C, and an equivalence h over A between their restrictions.
- **→.** The base is the cylinder A ⊗ ⟦D¹⟧. Given are fibrations E₀ and E₁ over A, and any map h : E₀ → E₁ over A.

The rule gives a fibration over the base, equivalences between its restrictions and the given families, and the statement that its transport along the gluing cell is h.

The rule holds for both sides. For the mirror kind of family the cylinder is ⟦D¹⟧ ⊗ A.

*Example, →.* Let A be a point. A map of ω-categories h : E₀ → E₁ gives a fibration over the arrow ⟦D¹⟧, with fibres E₀ and E₁ and with transport h.

*Example, ≡.* The circle S¹ is a point with a loop, and it is a pushout of points. So an automorphism of an object F gives a family over S¹ with fibre F, and transport around the loop is the automorphism. For F = ℤ and the successor, one gets that the loops of the circle are the integers.

*Why it is assumed.* It does not follow from first and last structures on objects. These also exist in the category of sets, where the circle is a point and has no loops but the identity. There the family above has no place.

*Why there are two cases.* Neither follows from the other. With ≡ one can glue only along equivalences, and a family over ⟦D¹⟧ is given by any map.

**What is derived.**
- **(universal).** Every fibration over a glued base is glued from its restrictions.
- **(effective).** The total object of the glued family is glued from the given ones. For ≡ it is the pushout of E_B and E_C along h. For → it is (A ⊗ ⟦D¹⟧) ×_A E₀, which is E₀ pulled back to the cylinder, with E₁ attached at the end 1 along h. This and the rule are equivalent (`notes/structures-over-a-base.md` §7). (effective) and (universal) together say that families over the glued base *are* gluing data.
- **(effective⁻).** The same for cartesian fibrations.
- **(DESC)** and **(DESC-maps).** These are the forms used in practice. The base is glued from B and C along a cell of type → or ≡ between two maps from A. Fibrations over it correspond to fibrations over B and C with a map over A, and maps of fibrations correspond to compatible pairs of maps.
- **Other bases.** A finite colimit is reached by attaching one cell at a time, so a family over it is given by families over the pieces, and maps for the cells of the index.

## 9.3 First and last structures

This section explains the rule of sheet §6.

### Signatures

A **signature** Δ over a context Γ is a context that extends Γ by three kinds of entries.
- A **carrier** X : ⋆. There may be several.
- An **operation** d : (S₁, …, Sₙ ▸ T), where the sources Sᵢ and the target T are built from the carriers.
- A **cell** r : u → v or r : u ≡ v between two terms over the earlier entries.

*Examples.*
```
ℕ            (X;  z : ⊤ → X;  s : X → X)                       first
List(B)      (X;  n : ⊤ → X;  c : B × X → X)                   first
A ⊔_C B      (X;  a : A → X;  b : B → X;  r : f ; a ≡ g ; b)    first
circle       (X;  b : ⊤ → X;  l : b ≡ b)                       first
A × B        (X;  a : X → A;  b : X → B)                       last
streams      (X;  hd : X → A;  tl : X → X)                     last
```

**Sources and targets.** They are *covariant expressions*: an object over Γ, a carrier, or a first or last structure of a smaller signature in which the carriers of Δ occur in an open place, as defined next. So products, powers [K, X], homs, coproducts and tensors of carriers are allowed. X\K is not, because it reverses maps of X.

**First and last.** One idea gives both conditions: a first structure is known by the maps *out of* it, so it is built by entries that end in it. A last structure is known by the maps *into* it, so it is given by entries that start from it.

| | the end with the carrier | the other places |
|---|---|---|
| **first** | the target is a carrier | the sources are open: any covariant expression |
| **last** | one source is a carrier | the target is open; the other sources are fixed: objects over Γ |

- *What goes wrong with a first entry that does not end in a carrier:* (X; t : ⊤ → X ⊔ X) would divide all structures into two kinds, and no structure has a map to both.
- *What goes wrong with two carriers among the sources of a last entry:* let A = {a, b} and m : (X, X ▸ A). There is exactly one map from the one-point structure with m(x, x) = a to a last structure. So all points x with m(x, x) = a go to one point p, and m(p, p) = a. But there is a structure with two such points x, y and m(x, y) = b, and a map from it would give m(p, p) = b.

*Why these conditions are right.* For a first structure to exist, one has to be able to form limits of structures, and for a last structure, colimits. An entry e : S(X) → X on each X_i gives one on lim X_i, by restricting along S. An entry e : (K, X ▸ F(X)) on each X_i gives one on colim X_i, since ⊗ with a fixed K preserves colimits.

**Extending a carrier.** A last entry may also start from X.N. Here N → P is any map over Γ, and X → P is an earlier entry, or is made from one. A point of X.N is a point x of X, a point of N, and an arrow of P between their images. The arrow may go from N to X, written N ↓ X, or from X to N, written X ↓ N. As a cell between maps out of the carrier it may stand in either gap.
- *Examples.* For P a point this is A × X. For P a groupoid it is the pullback N ×_P X, since every arrow of P is invertible.
- *Families.* Let N → P be a fibration. A map out of N ×_P X is the same as a map out of N ↓ X that inverts the lifts of N. So entries with source N ×_P X may be used as well (sheet §11, (ext)). They give functions between the members of a family.
- *Over ⋆.* P may be ⋆ (see "Carriers over a base"). For a covariant family El over X, a point of ⊤ ↓ X is a point x of X with a point of El_x. For a contravariant one it is a point of X ↓ ⊤.
- *Other maps.* For a map N → P that is not a fibration, a source N ×_P X is refused. *Why:* the arrow 0 → 2 of [2] is a composite, and pulling back along {0 < 2} → [2] destroys the point 1 at which it is composed. So this pullback does not preserve colimits, and the last structure does not exist. In N ↓ X nothing is destroyed, because the arrow of P is part of the point.

**Sources that are tensors.** In a last signature, a map or cell out of K ⊗ X ⊗ K′, with K and K′ over Γ, is notation for the entry from the list (K, X, K′), and the condition is applied to that entry. *Example:* the last cell of Core(Y), between maps X ⊗ I → X ⊗ I.

**Targets that are limits.** In a first signature one may write an entry into a limit, such as d : S → X × X or d : S → [K, X]. It stands for the entries that such a map consists of: two maps S → X, or one map (S, K ▸ X).

**The core.** "X is a groupoid" is a condition on the arrows of X, that is, on maps *into* X. It can be written in a first signature: every arrow is a cell of type ≡, which ends in X. In a last signature it has to be said by maps out of X: the canonical map X ⊗ ⟦D¹⟧ → X × ⟦D¹⟧ is invertible (chapter 6, §6.9). For the (∞,k)-core with k ≥ 2 no such form is known. It is constructed in another way, from the core and full images (chapter 6, §6.9).

*Why there is no last "n-truncated" object.* Every property that a last signature states is preserved by colimits, and "n-truncated" is not: the circle is a colimit of points. If there were a last n-truncated object X with a map to Y, every point ⊤ → Y would factor through X, essentially uniquely, and so would the cells of type ≡ between points. For n = −2 this would join any two points of Y. For Y the circle and n = 0, the points of X would form a circle, and X would not be a set.

The conditions are checked by reading the syntax. *Why there is no exact condition:* whether an arbitrary context has a first structure is undecidable. For example, for a finitely presented group G with classifying object BG, the context with one entry ⊤ → BG has a first structure iff G is trivial, and that is undecidable (Adian–Rabin).

**Carriers over a base.** Consider (X; z : ⊤ → X; p : X → A), with A of two elements. A map of structures preserves p(z), so there is no first structure. The entry p does not end in a carrier. The remedy is to say in advance what p(z) is. So a carrier may be declared *over* an object B, which gives p : X → B, and then each entry that ends in X says what it lies over. In the example one writes X over A, and z over a chosen element a. This stands for the entry z with a cell z ; p ≡ a, and maps of structures preserve it like any other entry.

*Example.* Families that are defined by recursion are of this form: the vectors over B are X over ℕ, with an operation over 0 and one over the successor.

*Over ⋆.* The base may also be ⋆. Then X comes with a family El over it, and each entry that ends in X says which object, or family, it stands for. So the points of X are names of objects.

*Example.* (X over ⋆; b : ⊤ → X over ℕ; s : Core(X) → X over a ↦ (El_a → El_a)) names the objects ℕ, ℕ → ℕ, and so on. The source of s is the core, since El_a → El_a is not covariant in a.

*What may be named.* The value over which an entry is declared has one of two forms: a family that is given or is El, at a term; or a first or last structure that depends on points of a core, built from objects over Γ and from values of these two forms, and formed point by point: every map and cell in it lies over the core (sheet §8). *Why not X itself:* a map of structures h : X → X′ preserves El, so it preserves everything built from El. It does not preserve X, so an entry over "constantly X" could not be preserved.

**Universes.** An object X over ⋆ is full if every map El_a → El_b is given by an arrow a → b of X, essentially uniquely (chapter 6, §6.8, with ⋆ in place of L). A *universe* is the first full X over ⋆ with a chosen list of entries, for example one that names ℕ, one that names function objects and one that names sums of families. Its points stand for objects, and its arrows are the maps between them. No rule is about universes, and there are no levels: a universe that contains U is declared by a longer list, with an entry over U. The proofs are in `notes/structures-over-the-sort.md`.

**What is not an entry.** There is no entry S ≡ T between objects: with X ≡ A and X ≡ B it would give A ≡ B.

**Abbreviations.** "d is invertible", "X is a groupoid" and "X is n-truncated" may be written in a signature, the last one in a first signature only. They stand for entries: an inverse of d on each side with a cell for each, the two entries of Inv(ev_k), and the entries s_X, ε_X of §9.1. For a carrier over B these are read over B.

### Structures and their maps

A **structure** of Δ on A, or **model**, gives a value to each entry, with A for the carriers. A **morphism** h : σ → τ has a map h_X for each carrier, and for each other entry e, an operation or a cell, a cell h_e of type ≡, which says that h preserves e.

*Example.* For (X; z; s), a morphism is a map h with z ; h ≡ z′ and s ; h ≡ h ; s′. For a cone, it is a map that commutes with the legs.

*The type of h_e.* For an entry e, an operation or a cell, h_e is one cell of type ≡ between two descriptions of the entry τ_e, seen from σ. One is τ_e itself, after the action of h on the sources of e. The other is σ_e, carried along h by the rule (nat) below, which at this point is needed only for the entries before e. So a morphism preserves e if the two agree. This works in the same way for operations and for cells of any dimension.

*Why preservation up to ≡, and not up to a directed cell.* With directed cells the first structure would have too many maps out of it. In good cases a lax statement is derived: for a structure N and a lax map h : μΔ → N there is a cell from the map that the rule gives to h, and it is unique (sheet §11, "The directed universal property of μΔ"; `notes/marked-init.md`, Theorem L). Strict initiality among lax morphisms would be the wrong statement: it fails for every nonempty μΔ.

### The rule

- **(form)** gives the object and its structure υ. For a first signature it is written μΔ, with structure η, and it is called the **initial model**. For a last one it is ∀Δ, with structure π.
- **(lift)** gives, for a structure σ on A, a morphism [σ]: from υ to σ, or from σ to υ. It is written rec_σ and Λσ in the two cases. If all sources of a first signature are over Γ, there is also a [σ] for a structure σ on ⋆, that is, a family for each operation and a map of families for each cell. It is a family over μΔ, and it is derived (§9.2, descent).
- **(unit)** is the case (lift) of (con) (chapter 3, §3.2). It says: *to give a cell for every morphism between a structure τ and υ, give it for the lift.* So let C be a type that depends on a morphism h, from υ to τ or from τ to υ. From p : C[[τ]] one gets p⦃h⦄ : C, for all h.
- **(unit-β)** says that p⦃[τ]⦄ ≡ p.
- **(nat)** is the case (mor) of (con). It says: *to give a cell for every morphism h out of σ, give it for the identity of σ.* So let C be a type that depends on a structure τ and a morphism h : σ → τ. From p : C[σ, 1_σ] one gets p⟨h⟩ : C, for all τ and h.
- **(nat-β)** says that p⟨1_σ⟩ ≡ p.

*The idea of (nat)* is that of contraction in chapter 3. There a pair (y, c : u ≡ y) is contracted to (u, refl). Here a pair (τ, h : σ → τ) is contracted to (σ, 1_σ). The reason is the same: σ with its identity is the first among the structures with a morphism from σ.

*(unit)* is contraction as well: h is contracted to [τ], with τ fixed. *Why it is not stated as* [υ] ≡ 1_υ: this would be a cell between two morphisms. At a carrier it is a cell between two maps. At another entry e, the cells [υ]_e and (1_υ)_e have different ends, so one would first have to say how to move one of them. With (unit) in the form above nothing has to be defined. It gives [υ]_e⦃1_υ⦄ ≡ (1_υ)_e, and this is the wanted statement.

*The condition on C in (nat).* An invertible cell can be contracted in any type. A morphism has a direction, so C has to be covariant in τ: the sources of C are objects over Γ, and its target is a covariant expression in the carriers of τ, in the sense of "Sources and targets" above. C may also be a type w → w′ or w ≡ w′ between two values that an entry over ⋆ may have, each possibly after a map, with sources over Γ, or a type of cells ≡ between such cells. A morphism preserves these values up to ≡. *What goes wrong otherwise:* for the type of maps B → A, where h : A → B, the identity of A would give a map back for every h. The condition is checked on the syntax of C, which is written in the term.

*What the two rules are for.*
- *Every term is natural.* Let c : S → T be a term over the entries of Δ. Then c[σ] ; T(h) ≡ S(h) ; c[τ] for every morphism h, since this holds at the identity. Here c may contain opaque definitions (chapter 1, §1.6). So a library can hide the body of a definition, and its users can still use that it is natural.
- *Lifts are unique.* This is (unit): at the type [τ] ≡ h it is enough to give refl at h = [τ]. (nat) adds that lifts change with the structure in the expected way. For h : σ → τ one gets [σ] ; h ≡ [τ] for first structures, and h ; [τ] ≡ [σ] for last ones.

*Why (nat-β) and (unit-β) are needed.* Without them nothing says which cells p⟨h⟩ and p⦃h⦄ are. For example, refl⦃h⦄ could be a loop that no rule decides. They are (con-β) at these two cases.

**Inputs beside the carrier.** A multimap has several inputs, and the rule has to say what it means that a first or last structure is one of them. It says so in two cases.
- *The free arrow,* (arrow): for I := ⟦D¹⟧, a j-cell between multimaps (X, I, Y ▸ A), in the gap before I, is the same as a j-cell at each end of I and a (j+1)-cell between them (chapter 8, §8.0). It follows that a k-cell between multimaps (X, Y ▸ A) is the same as a multimap with one more input, (X, ⟦Dᵏ⟧, Y ▸ A). This is (shape). So everything that the rule says about maps holds for cells of every dimension.
- *Function objects:* a multimap (A, W₁, …, Wₙ ▸ C) gives a multimap (W₁, …, Wₙ ▸ A\C), and the same for C/A.

The other cases follow, by passing the other inputs into the target (sheet §11, "Structures in multimaps"). *Example:* two multimaps (V, W ▸ A) and (V, W ▸ B) give one multimap (V, W ▸ A × B), because they are maps V ⊗ W → A and V ⊗ W → B.

### Examples of first structures

- **ℕ** := μ(X; z : ⊤ → X; s : X → X). (lift) is recursion: from a point a and a map f of A one gets rec : ℕ → A, with rec(0) ≡ a and rec(n + 1) ≡ f(rec n).
- *Addition.* A map ℕ × ℕ → ℕ is a map ℕ → ℕ\ᵐℕ, and it is given by recursion on the first argument.
- **Lists and trees.** A tree type with finitely many constructors c_i and finite arities n_i is μ(X; c_i : B_i × X^{n_i} → X).
- **Truncation.** ‖A‖_n := μ(X; g : A → X; X n-truncated). A map out of it into an n-truncated object is a map out of A.
- **Free object on a graph** with vertices V and an object B_e of edges for each e : v → w: μ(X; x_v : ⊤ → X; e : B_e → Hom_X(x_v, x_w)).
- **Cells.** (X; b : ⊤ → X; l : b → b) is the directed circle, whose arrows from b to b are the natural numbers. With l : b ≡ b it is the circle. (X; n, s : ⊤ → X; m : A → Hom_X(n, s)) is the suspension of A. In general a signature whose sources do not mention X is a cell complex: μΔ attaches one cell for each entry, and it has a dependent eliminator (`notes/higher-inductive.md`, Theorems A and D).
- **Image.** For v : A → B, the image is the first X over B with a map A → X over v, in which any two points over the same point of B are joined.

*Signatures without a first structure, refused by the conditions:* (X; t : ⊤ → X ⊔ X), and (X; ((X → 2) → 2) → X), by Cantor's argument.

**Sources with colimits** can be avoided. A map out of a coproduct is two maps, and for a nested structure one adds its entries: trees with a list of branches are μ(X, L; n : ⊤ → L; c : X × L → L; node : A × L → X).

### Examples of last structures

- **Limits** (chapter 6), **function objects** (chapter 8), the **core** (chapter 6, §6.9).
- **Streams.** Str(A) := ∀(X; hd : X → A; tl : X → X). (lift) is corecursion: from h : C → A and t : C → C one gets C → Str(A). For C = ℕ, h(n) = n and t the successor, it sends n to n, n + 1, n + 2, … Uniqueness of lifts is coinduction: two maps into streams are joined if both are morphisms from one structure.
- **Conatural numbers.** ∀(X; p : X → ⊤ ⊔ X).
- **Infinite towers of inverses** form a last structure, and a point of it does not give a cell of type ≡. No rule may say so, since it is false in the model (chapter 3, §3.2).

### What follows

- **Uniqueness** of lifts, in every dimension.
- **Change of structure.** rec_σ ; h ≡ rec_τ for a morphism h : σ → τ.
- **Terms over a variable structure.** Maps W → μΔ are the same as families of maps W → A, one for each structure on A, that are natural for morphisms. This is the encoding ∀X. (ΦX → X) → X of System F, with the naturality that it needs: without it the encoding lacks η (Awodey–Frey–Speight, arXiv:1802.02820).
- **Higher cells.** Cells between maps into a last structure, and between maps out of a first one, are given by structures again. For directed cells between maps out of a first structure this needs a condition, (PW): for each operation, a cell's worth of structures in A has to form a structure in the cotensor A/⟦Dᵏ⟧. It holds when the operations of Δ have sources X, X × X and the like, and for truncations. It fails for sources such as X ⊗ X (`notes/spec-chapter-9-details.md`, "Initial models").

**Meaning.** In 𝒦, the structures of a first signature over its base have all limits, those of a last signature have all colimits, and both categories are accessible. So there is a first, or a last, structure (Adámek–Rosický; Kerodon 9.4.9, 9.5.1–9.5.2). The condition on targets is the widest uniform one: if initial models exist for every constant source, the target is a right adjoint and preserves limits. *Why the rule is assumed.* It does not follow from finite limits, finite colimits and descent: there is a model with all of these in which (X; a : A → X; l : X ×_{X×X} X → X) has no initial model (`notes/conjectures/answered/universe-free-initial-models-r2-2026-11-22.md`). (nat) holds because σ with its identity is the first structure under σ, and a covariant type is a functor on the structures under σ.

## 9.4 Families and induction

**A family** over B is a map p : E → B, and a **section** is a map s : B → E with s ; p ≡ 1. A dependent function is a section. For fibrations the family also has transport (§9.2).

**Induction is derived.** To prove a property of all natural numbers, or to define a section of a family over ℕ, let p : E → ℕ have a point e₀ over 0 and a map t : E → E over the successor. Then E is a structure of the signature of ℕ, and p is a morphism from it to ℕ. rec : ℕ → E followed by p is a morphism ℕ → ℕ. By uniqueness it is the identity, so rec is a section. The same argument works for every first structure (Awodey–Gambino–Sojakova).

**Directed path induction** is the corresponding statement for arrows out of a point (§9.2).

**Families over a graph.** Let C be the free object on a graph with a groupoid V of vertices, for example a set, and an object P → V × V of edges. By descent, a fibration over C is a family F over V with a map F_v → F_w for each edge v → w. If an edge is declared invertible, its map is an equivalence. The total object is the lax colimit of the diagram F. This is the Grothendieck construction, for diagrams on a graph.

**Homs of a free object.** Let s be a vertex. The family c ↦ Hom_C(s, c) is a fibration over C, so it is given by a family over V with maps for the edges. It is the first such family with a point over s. So Hom_C(s, c) consists of the paths of edges from s to c. This is called *encode–decode*. With one vertex and one edge it gives ℕ, and with an invertible edge ℤ.

## 9.5 Quotients and the integers

**The integers.** ℤ := μ(X; z : ⊤ → X; s : X → X invertible). "s invertible" stands for an inverse on each side. By encode–decode ℤ is the object of loops of the circle.

**Quotients.** For a relation r₀, r₁ : R → X on a set X, the quotient set is ‖coeq(r₀, r₁)‖₀. It is a first structure: a set Q with a map q : X → Q and a cell r₀ ; q ≡ r₁ ; q. ℚ is a quotient of ℤ × ℕ.

**Effectiveness (EX).** If R is an equivalence relation on X, two elements of X have the same image in Q iff they are related: R → X ×_Q X is an equivalence. This is derived by descent.

## 9.6 Function sets

The function object A\ᵐB of chapter 8 has as points the functors A → B, and as arrows the transformations with invertible naturality squares. With [A, B] := A\ᵐB, maps W × A → B are the same as maps W → [A, B], for all objects. So [A, B] is the exponential for the product. If A and B are sets, it is the set of functions.

*How this follows.* The evaluation A × A\ᵐB → B is given by the signature, and uniqueness is that of lifts. The two orders W × A and A × W agree, since the product is a limit.

*Its relation to A\B.* If all squares of maps from A, W to B are invertible, then A\ᵐB ≃ A\B. This holds if A is a groupoid. *Example.* The object ℕ\B of sequences in B is the power B^ℕ, for every B.

*What the tensor needs.* Two facts of chapter 8 relate × and ⊗ and are used here. By the row *unit* an input can be discarded, which gives the projections out of A ⊗ W and the map A ⊗ W → A × W. By the row *product* a map out of A × W is a multimap (A, W ▸ Z) whose mixed cells are invertible.

*Example.* For g : ℕ → [ℕ, ℕ], the diagonal n ↦ g(n)(n) + 1 is the pairing (1, g) : ℕ → ℕ × [ℕ, ℕ], then evaluation, then the successor.

## 9.7 Colimits of families, and families by recursion

**Colimits indexed by an object.** A diagram of ω-categories indexed by an object I is a fibration E → I.
- Its lax colimit is E.
- Its pseudo colimit is E with all lifts made invertible, in every dimension.
- For f : I → J, the left Kan extension has over a point b of J the object E ×_I (f ↓ b), with the lifts over arrows of f ↓ b made invertible.
- A sequence E₀ → E₁ → … is a fibration over the free object on the graph 0 → 1 → 2 → …, and its colimit is computed in this way. Homs and fibres of sequential colimits are computed step by step.

**Families by recursion (R-U).** There is no object of all objects, so "define an object U_t for each tree t by recursion on t" is not a map into an object of objects. It is a first structure over the object Θ₀ of trees: U := μ(X over Θ₀; a : Φ(X) → X over Θ₀), where Φ(X) has over the tree node(t₁, …, tₙ) the object that is to be built from X_{t₁}, …, X_{tₙ}. Its fibres are then as wanted, because a : Φ(U) → U and node are equivalences. *Example.* The family of all pasting shapes ⟦Θ⟧, over the set of pasting contexts, is defined like this.

*What cannot be done.* The object that is built at a node has to be given by one covariant expression in the earlier ones (§9.3). A recursion such as T_{n+1} = T_n → T_n is not of this form (chapter 0, §0.2).

**Function objects over a base (R-cot⁺).** For a fibration U → I and an object B, there is an object over I whose maps from W over I are the maps U ×_I W → B. It is ∀(X over I; e : U ×_I X → B), and its fibre at i is [U_i, B]. If I is a groupoid, U → I can be any map.

## 9.8 Lax functors

A lax functor A ⇝ B preserves composition only up to a directed cell. It is not a map A → B. No rule is needed for it. Let A be a finite category in which there are only finitely many chains of non-identity arrows. **A^lax** is a finite context that is computed from A. It has one variable of dimension n for each chain of n arrows:
- an object for each object of A;
- an arrow for each arrow f of A that is not an identity;
- a 2-cell between f ; g and the arrow for the composite fg, for each composable pair, and so on, with the boundaries of Street's orientals.

A normalised oplax functor A ⇝ B is a substitution of A^lax in B, or equivalently a map ⟦A^lax⟧ → B. "Oplax" is the name in Gagna's convention, in which maps out of the oriental realisation of the nerve are the normalised oplax functors. For strict B this agrees with the classical notion through dimension 3 (Gagna).

**Which cells exist over A^lax.** Two parallel terms u and v can be joined in several different ways. *Example.* For three composable arrows there are two 2-cells from f ; g ; h to fgh, one through fg and one through gh, and a 3-cell between them. So a cell u → v is given with the set S of simplices that it uses. The condition on S is a finite linear equation, that the sum of the boundaries of the simplices in S is v − u. For each S that satisfies it there is a term **dcoh_S(u, v)**, made with relative coherence (chapter 5, §5.1).

For an arbitrary category A one has to say what its objects are, by a map K → A from a groupoid, since lax functors do not respect equivalences of A. For 2-categories as targets the classifier is then a first structure, with one entry for each kind of datum in Bénabou's definition, over the groupoids of chains in A with objects in K (`notes/literature-rows-written-out.md` §3, unread). For K a set these are Bénabou's lax functors. With A the point it gives monads for K the point, and enriched categories with objects S for K a set S. The same object serves for targets of any dimension if associativity is to hold up to ≡, coherently. With directed associativity cells, as in A^lax above, there is a finite signature for each dimension n of the target. There is also one object for all n, made from the orientals as one family (`notes/joined-cells-and-orientals.md`, unread).

## 9.9 Filling cells automatically

Three programs find cells between parallel terms. They write coherences, and the kernel checks them.
- **Graphs.** Two composites of the same path of arrows are joined by one coherence over a chain.
- **Pasting diagrams.** Two terms over a globular context are brought to the same strict normal form, a labelled pasting tree. If the normal forms agree, one coherence over the shape of the tree joins them. This always succeeds when the normal forms agree.
- **Graphs with inverses.** Two words with the same reduced form are joined, by the first program and the cancellation cells.
