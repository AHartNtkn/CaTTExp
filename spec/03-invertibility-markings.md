# Chapter 3. Invertible cells

The core makes every interchanger across objects directed (chapter 2). But limits, free objects and equivalences are stated with invertible cells, and so are pseudo transformations and groupoids. So beside the type t → u of arrows there is a type **t ≡ u** of invertible cells.

There are two rules that use such a cell. The first is the coherence rule. In CaTT the context of a coherence is a pasting context. Here it may also contain invertible cells. A cell c : u ≡ y says that y is another name for u. So put u for y and an identity for c. If the coherence rule accepts what is left, it accepts the original.
- With no invertible cells in the context, this is CaTT's rule.
- With nothing but invertible cells, it is Brunerie's rule for weak ω-groupoids.

The second rule, (con), moves a cell of any type along one invertible cell. One more operation, (eqv), turns an arrow with an inverse into an invertible cell. Everything else is defined or derived.

## 3.1 Notation

- **hd(t)** := dim t − 1, for a cell t between maps a → b. It is the dimension of t in the hom 𝒦(a, b).
- Let Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ be a pasting context, and xᵢ a cell of Θᵢ of dimension dᵢ. The tuple g = x₁ ⊗ … ⊗ xₙ is a generator of 𝔉(Γ) (chapter 2, §2.1). It is **mixed** if at least two of the dᵢ are ≥ 1.
- The **Gray cell** g[γ], for a substitution γ out of Γ, is the coherence that this generator names, applied to x₁[γ], …, xₙ[γ]. If one dᵢ is positive it is a whiskering of xᵢ, and if g is mixed it is an interchanger.
- **t is invertible**, or `inv`, means that an element of Inv(t) is given (§3.2). **t ≅ u** is written for a cell of type t ≡ u, or for its arrow, whichever the place asks for.

## 3.2 The type of invertible cells

t ≡ u is formed for t and u of the same type of cells, and for parallel maps, also with several inputs.

### Contraction

Let c : u ≡ y or c : y ≡ u be an entry of a context Θ, where y is a variable that does not occur in u. **Contracting** c removes y and c, and puts u for y and refl_u for c in the later entries. If both ends of c are variables, the later one is removed.

**Θ ⊢ct Θ₀** says that Θ contracts in this way until no cell of type ≡ is left, and that the variables that remain, in some order, are the pasting context Θ₀. There is then a substitution κ : Θ₀ → Θ. It is a judgment on Θ, as ⊢ps is. Θ₀ is determined by Θ, because a pasting context has no symmetries. It is decided without search: contract any cell of the highest dimension, and repeat.

*The order of the steps does not matter.* Contracting solves the equations u = y and c = refl_u, and κ is their most general solution.

*Example.* Take x, y, z, arrows f, f′ : x → y, c : f ≡ f′ and g : y → z. Contracting c leaves x, y, f, z, g. κ sends f′ to f and c to refl_f.

A loop c : x ≡ x cannot be contracted, since both ends are the same variable.

### The rule

The rules are (coh), (con) and (con-β) of sheet §4.

**(coh)** is CaTT's rule with ⊢ct in place of ⊢ps. Let Θ ⊢ct Θ₀, and let A be a type of cells over Θ. Θ and A are built from variables and coherences. If A, after contraction, satisfies the side condition of chapter 2 over Θ₀, there is a coherence coh_{Θ, A}[σ] : A[σ]. For a type t ≡ u the side condition says that both sides have the same value.

*Example.* In the context above, f ; g ≡ f′ ; g is accepted. After contraction it is f ; g ≡ f ; g. So whiskering takes invertible cells to invertible cells.

**(con)** is for types that contain other formers, which the type of a coherence may not (chapter 1, §1.4). Let C be a type of cells that depends on a variable y and a cell c : u ≡ y. From p : C[u, refl_u] one gets con(p)[y, c] : C, for every y and c. In words: *to give a cell for everything joined to u, give it for u.* The same holds with c : y ≡ u.

*Example.* Let L(y) be an object built from y by any formers, and c : x ≡ y. The type L(x) ≡ L(y) is L(x) ≡ L(x) at the point (x, refl). So p := refl gives a term of it.

This is the first of three cases of one rule. The others are about morphisms of structures: a morphism to or from a first or last structure, and a morphism out of any structure (chapter 9, §9.3). In each there is a short context E with a point δ, such that E contracts to δ.

**(con-β)** says that at the point con(p) is joined to p. *Why it is there.* Take a loop w : x ≡ x and a cell c : x ≡ y. The type x ≡ y has a term, by contracting c. It could be c or w · c, and without (con-β) no rule would say which. Then a circle would have loops that are joined to no power of its generator.

*Why there are two rules.* (coh) treats a whole diagram at once, so associativity is one coherence. With (con) alone it would be three inductions, one inside the other (`notes/one-contraction-rule.md` §7). (coh) alone does not reach types with other formers.

### Definitions
```
refl_a   :=  the coherence x ≡ x over one generic cell x : B, at a : B
|c|      :=  the coherence x → y over (x, y, c : x ≡ y)
Inv(t)   :=  (c : a ≡ b,  d : |c| ≡ t)                                    for t : a → b
```
|c| is the arrow under c. An element of **Inv(t)** says that t is invertible: it is an invertible cell whose arrow is t.

### The operation (eqv)

(eqv) of sheet §4 takes t : a → b with a left inverse s and a right inverse s′, and gives an invertible cell eqv(t) : a ≡ b whose arrow is joined to t.

*Why.* A user who has proved that t is an equivalence should be able to use it wherever an invertible cell is asked for. It is an assumption: contraction starts from a cell of type ≡, never from an arrow, so the coherence rule cannot give it. The two cells s ; t ≡ 1 and t ; s′ ≡ 1 have type ≡. With arrows in their place, every adjunction would be an equivalence.

### Conditions

- **Values.** In the side condition, a term of type t ≡ u has the value of the identity on t, and so has its arrow.
- **Several inputs.** Over planar contexts (chapter 8, §8.1) contraction works in the same way, and it may also contract an equivalence c : x ≡ y between objects. For cells in a gap between the inputs, one more kind of Θ₀ is accepted: the cells of a single map, all in one gap. This gives identities, and |c|, in every gap.
- **Signatures** (chapter 9, §9.3) may have entries of type ≡ between parallel maps or cells. They have no entry S ≡ T between objects, since that would make any two objects equivalent.
- **No infinite towers.** No rule concludes a cell of type ≡ from infinitely many cells. So the rules hold both in the coinductive and in the inductive (∞,ω)-categories.

**Decision.** For (coh), the checker contracts Θ and decides the side condition. For (con), the term shows C and p, and the checker compares the type of p with C[u, refl_u].

**What is refused.**

| Type | Reason |
|---|---|
| y → x, or x ≡ y, from an arrow f : x → y | the side condition fails |
| c ≡ refl for a loop c : x ≡ x | nothing can be contracted |
| c ≡ d for c, d : x ≡ y | after contracting c, d is a loop |
| the reverse interchanger of two directed cells | its sides have different values |

**Duality.** Where a duality D reverses t → u, D(t ≡ u) := (Du ≡ Dt), and otherwise D(t ≡ u) := (Dt ≡ Du). So D(|c|) = |Dc|. D(eqv(t; …)) is eqv(Dt; …) with the images of the inverse data, inverted where D has reversed them. So D is an involution up to a cell of type ≡.

### Objects with data

Two properties of objects are used all the time. Each is stated by data, that is, by entries of a context or a signature.
- **`grpd_k`**, for k ≥ 1: every cell into C of hom-dimension ≥ k is invertible. The data are Inv(ev_k), for the universal k-cell ev_k of C, a cell between maps out of the object C_kC := [⟦Dᵏ⟧, C], whose points are the k-cells of C (chapter 6, §6.5). So `grpd_1` says that C is a groupoid.
- **`trunc n`**, for n ≥ −2: in addition, every parallel pair of cells above level n has a filler (chapter 9, §9.1).

*Why these are data on one cell.* Every k-cell into C is a restriction of the universal one, so one entry covers them all. Both are properties: any two elements are joined.

*An equivalent form of* `grpd_k` is a section s : C_kC → C_{k−1}C of the map d that sends a cell to its degenerate cell, with one cell d ∘ s ≡ 1. At k = 1 it is a map s : [⟦D¹⟧, C] → C. From c, take s to be the source of ev_k. From s, ev_k is degenerate, so it is |c| for some c.

Constructed objects get their data from library terms, one for each former: limits, homs, function objects, ⊤, and initial models whose signature has the data. So do the passages from `grpd_k` to `grpd_{k+1}`, from `trunc n` to `trunc (n + 1)`, and from `trunc n` to `grpd_{max(n+1,1)}`.

## 3.3 What is derived

**From (coh).** Each line is one coherence.

| Statement | Context | After contraction | Name |
|---|---|---|---|
| the inverse c⁻¹ : y ≡ x | x, y, c : x ≡ y | x ≡ x | (DES-inv) |
| the composite c · d : x ≡ z | x, y, c, z, d : y ≡ z | x ≡ x | |
| c⁻¹ · c ≡ refl and c · c⁻¹ ≡ refl | x, y, c | both sides are cells over a point | λ, ρ |
| \|c · d\| ≡ \|c\| ; \|d\| | x, y, c, z, d | 1 ≡ 1 ; 1 | (OP-inv) |
| f ; g ≡ f′ ; g | f, f′, c : f ≡ f′, g | f ; g ≡ f ; g | (OP-inv) |
| the interchanger of c with a directed β, as a cell of type ≡ | c : f ≡ f′, β : g → g′ | f ◃ β on both sides, up to units | (INV-fac) |
| a coherence of the coherence case, as a cell of type ≡ | a pasting context | itself | (COH-inv) |
| t ≡ t′ and Inv(t) give Inv(t′) | x, y, c, t, d : \|c\| ≡ t, t′, q : t ≡ t′ | x ≡ x, and 1 ≡ 1 | (S-conj) |

So a composite of invertible cells is invertible, and a Gray cell with an invertible factor is invertible.

**Induction.**

> **Proposition 3.3.1.** Let Γ, y : B, c : a ≡_B y ⊢ A be a type of cells, with any formers in it, and d : A[a, refl_a]. There are terms ind(A; d) : A over Γ, y, c, and comp(A; d) : ind(A; d)[a, refl_a] ≡ d.

*Proof.* These are con(d) and (con-β). ∎

So whatever holds of a holds of b when a ≡ b, and induction is a case of (con). The case where A is a list of types, or where later variables depend on y and c, follows by using the proposition for one entry after another. If later entries Φ depend on y and c, first move them back to the point. Moving a term along invertible cells between all its parameters is the case used most, and later chapters call it **(CYL-ind)**.

**From (eqv).**
- Inv(t) has an element iff t has an inverse on each side. The left and the right inverse are joined.
- |c| ≡ |c′| gives c ≡ c′. So an invertible cell is determined by its arrow, up to ≡. This is called **Lemma E**.
- Inv(t) is a property: any two elements are joined.

For an element e of Inv(t) we write t⁻¹ for the arrow of its inverse. It depends on e. At two elements the inverses are joined, and they are not the same term.

**How to say in a signature that t is invertible.** It matters what is written, because the first structure of a signature, its *initial model* (chapter 9, §9.3), contains exactly the cells that are declared.
- *Good:* the two entries of Inv(t), or the data of (eqv), two one-sided inverses with one cell each. Both are properties.
- *Good if t has a retraction:* one section s with one cell t ∘ s ≡ 1. The map d in the second form of `grpd_k` is of this kind.
- *Not a property:* one map s with both cells t ∘ s ≡ 1 and s ∘ t ≡ 1. The initial model then gets an extra cell.

**use_k.** If C has the `grpd_k` datum, every cell θ into C of hom-dimension k is invertible. *Reason:* θ is the restriction of ev_k along the map that names θ. It also holds in a gap of a map with several inputs when the inputs after the gap are free shapes, and at k = 1. For other gaps at k ≥ 2 it is open (sheet §11, "Not derived"). *Example.* Let R be an object with + and ·. With the `grpd_1` datum on R, every witness of an equation between maps R³ → R is invertible, and nothing has to be declared for each one.

**A segment into a groupoid.** If some consecutive factors of a Gray cell form a cell of dimension ≥ k into an object with the `grpd_k` datum, the Gray cell is invertible: group these factors into one cell, which is invertible by use_k, and use (INV-fac).

**Lifts.** The lift of an invertible cell into a limit is invertible (sheet §11, (higher); chapter 7, §7.1 for the scheme). A cell between cones is invertible iff its components are, naturality components included.

## 3.4 Pseudo

A lax transformation is pseudo when its naturality cells are invertible. This can be said by one cell. Let t be a cell between maps B → C with hd(t) ≥ 1, and ev_B the universal arrow of B, over [⟦D¹⟧, B]. Let **□_t := ev_B ⊗ t** be their interchanger.

**Definition.** t is **pseudo**, or `ps`, if an element of Inv(□_t) is given.

> **Proposition 3.4.1.** If □_t is invertible, so is y ⊗ t for every cell y with hd(y) ≥ 1 composed before t.

*Proof.* A cell y of dimension d into B, over W, is an arrow between maps W ⊗ Dᵈ⁻¹ → B, through the collapse Dᵈ⁻¹ ⊗ D¹ → Dᵈ. So it is ev_B restricted along a map, and y ⊗ t is a restriction of □_t, up to a coherence. ∎

The lemmas that are used:
```
(PS-fac)    a Gray cell g[γ] with a pseudo factor xⱼ of dimension ≥ 1, and a factor before it of dimension ≥ 1,  is invertible
(OP-ps)     an operation-case coherence is pseudo if each of its top generators is invertible or has a pseudo factor of dimension ≥ 1
(INV⇒PS)    an invertible t with hd(t) ≥ 1 is pseudo
```
- *Naturality.* Let α : F → G be a transformation between maps B → C, and f : x → y an arrow of B. The naturality cell f ⊗ α goes from α_x ; Gf to Ff ; α_y. It is directed. If α is pseudo it is invertible by (PS-fac), and if f is invertible it is invertible for every α by (INV-fac).
- *One side only.* (PS-fac) needs the *later* factor to be pseudo. If α : F → G : B → C is pseudo and β : H → K : C → D is not, the interchanger of α with β need not be invertible.
- *Composites* and whiskerings of pseudo transformations are pseudo, by (OP-ps).

**Pseudo is a hypothesis.** For t alone, without a hypothesis about naturality, a proof that t is pseudo is a proof that it is invertible.

**Pseudo at every boundary.** □_t concerns the top cell only. A modification can be pseudo between transformations that are not. When both are meant, both are assumed.

## 3.5 Pseudo = L + invertible mixed cells

Plain CaTT, P, is not needed as a second kernel.

**Theorem 3.5.1.** The oriented (∞,ω)-categories whose composition maps invert all mixed cells are the categories enriched in (∞,ω)-categories with ×.

*Reason.* A map A₁ × … × Aₙ → Z is a map A₁ ⊗ … ⊗ Aₙ → Z that inverts the mixed cells.

**Theorem 3.5.2.** Let L⁺ be L with every variable of hom-dimension ≥ 1 assumed pseudo. CaTT translates into L⁺, preserving types, and compatibly with substitution up to an invertible cell. Up to invertible cells, every term of L⁺ is reached.

Composites go to the layering with the later factor first, and CaTT's reverse interchanger to the inverse that (PS-fac) gives. The proof uses relative coherence, RC (chapter 5, §5.1): in plain CaTT, two parallel terms over a finite strong Steiner context with the same strict image are joined.

## 3.6 Interchange inside an object

This needs no data: it is a coherence of the coherence case (chapter 2, §2.3 (c)).

## 3.7 Why this form

The alternatives are compared in `notes/kernel-without-marks.md` §5.
- *A judgment "t is invertible".* It needs a list of closure rules that grows with every former. It cannot be decidable, sound, and closed under giving an inverse all at once.
- *A free-standing invertible arrow, built from the other formers.* This is circular, because the universal properties of those formers are stated with invertible cells.
- *A type ≡ with its own rules* for reflexivity, induction and each source of invertible cells. That is a longer list, and all of it follows from (coh), (con) and (eqv).

For statements that do not mention invertibility, these forms prove the same (`notes/kernel-without-marks-rules.md`, Theorem 5.1). One condition remains: a fibration structure that is assumed in a context has to be one on a variable map, and not on a composite term.

## 3.8 Limits of the rules

- **Nothing collapses.** Over a context of directed cells, no interchanger is invertible. So the core is strictly more general than plain CaTT.
- **Not every invertible cell can be proved so.** Which cells of a free model are invertible is not recursively enumerable. A development that needs such a cell to be invertible assumes it.
- **Tests at points are not available.** That a cell θ between maps W → C is invertible cannot be concluded from its values at a generic point of W. In some models of the rules it fails, and no wanted result needs it. The test over the core of W, the groupoid of its points, is a theorem (chapter 6, §6.8).

## 3.9 Data tested at a generic cell

To show that C is a groupoid it is enough to show that one generic arrow into C is invertible. The rules (GRPD-intro) and (GRPD-intro-rel) of sheet §11 say this, and (TRUNC-intro) says the same for `trunc n`. Each is a substitution: a proof about a generic α : 𝒦(X, C) is applied to X := C_kC and α := ev_k.

In the relative form, for p : S → T, only cells whose image in T is invertible are tested. Its condition is S, T not mentioning X, α; in the same way, C in (GRPD-intro) is an object over Γ. Otherwise X could not be replaced by a cotensor of C or S. *Example.* The collapse D² → D¹ has no relative datum at k = 1, since the 2-cell is sent to an identity and is not invertible.

## 3.10 Soundness and canonicity

**Soundness.** t ≡ u is read as the space of paths from t to u in the space of cells. Then a context with c : u ≡ y is equivalent to its contraction, because a based path space is contractible. (eqv) holds because the models are complete: a path in them is the same thing as an invertible cell.

**Canonicity.** Every closed cell of a free object ⟦Θ⟧ between CaTT terms is joined by a cell of type ≡ to a CaTT term. In particular every closed natural number is joined to a numeral. The proof glues the syntax to a model (`notes/canonicity-new-kernel-assembled.md` §0). It is on paper; what is machine-checked is listed in `notes/spec-status.md`.
