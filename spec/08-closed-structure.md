# Chapter 8. Maps with several inputs, the tensor and function objects

For ω-categories A and C there are two function objects. In both, the objects are the functors A → C. In one the arrows are the lax transformations, and in the other the oplax ones. This chapter explains how they are obtained. The kernel needs three things for it: maps with several inputs, a coherence rule for them, and two assumptions, about products and about tensors of shapes. The rules are in sheet §8.

**Notation.** ⊗ is the Gray tensor. A\C is the lax function object, and C/A the oplax one. The names follow the position of the argument in the list of inputs (§8.2). A\ᵐC is the function object whose arrows are the pseudo transformations.

## 8.0 Why there are maps with several inputs

**What is wanted.** A map W → A\C should be a map out of "W and A together". Together in which sense? For the product W × A one gets the pseudo function object, because a map out of a product makes all naturality squares invertible. To get lax transformations one needs the Gray tensor. For example, ⟦D¹⟧ ⊗ ⟦D¹⟧ is a square that commutes up to a directed cell, and ⟦D¹⟧ × ⟦D¹⟧ is a square that commutes up to an invertible one.

**Why a new judgment.** The Gray tensor is not a limit, so the maps into it cannot be described by cones. Nor can A\C be defined by a cone whose entries are maps with one input: without the notions of this chapter, no object has its universal property (`notes/chapter8-brep.md`, Theorem N). So the kernel has the judgment
```
Γ ⊢ t : (X₁, …, Xₙ ▸ Z)          n ≥ 0
```
"t is a map from X₁, …, Xₙ to Z". It is read as a map X₁ ⊗ … ⊗ Xₙ → Z. Such a t is called a **multimap**. The list is not bracketed, and its order matters. A map X → Z is the case n = 1.

**The objects.** With multimaps, the rule for signatures (chapter 9, §9.3) defines
```
U ⊗ V  :=  μ(X;  m : (U, V ▸ X))                  the first object with a multimap from U, V
A\C    :=  ∀(W;  e : (A, W ▸ C))                  the last object with a multimap from A and itself to C
C/A    :=  ∀(W;  e : (W, A ▸ C))
A\ᵐC   :=  ∀(W;  e : A × W → C)
```
So no rule is added for ⊗ or for function objects.

**The assumption about products.** (prod) of sheet §6 says how ⊗ and × are related: *a product is the tensor with its mixed cells inverted*. It has two cases. Each says that the canonical map from a first object X with a multimap that inverts all mixed cells (§8.1, "Pseudo gaps") to the product is invertible:
- **(A1)**, no factors: the unit of the tensor, the first object with a multimap ( ▸ X), is ⊤. *Why it is needed:* an input can then be discarded, and there are projections (A, B ▸ A) and A ⊗ B → A.
- **(C1′)**, two factors: a map out of A × B is the same as a multimap (A, B ▸ Z) that inverts the mixed cells. *Why it is needed:* it gives that the arrows of A\ᵐB are natural transformations with invertible naturality squares, given by components, and that functors into a groupoid form a groupoid.

Neither case follows from the other rules. For one factor the statement is formal, and for three or more it follows from two.

**Cells and the tensor.** The coherence rule says how a cell and an arrow in neighbouring gaps combine, and ⊗ is a first structure. The kernel has to say that the two agree. It does so for one object, the free arrow I := ⟦D¹⟧, in (arrow) of sheet §6: *a j-cell between multimaps (L, I, R ▸ Z), in the gap before I, is the same as a cylinder*, two j-cells between multimaps (L, R ▸ Z), one for each end of I, and a (j+1)-cell between them.
- For j = 0: a multimap (L, I, R ▸ Z) is two multimaps (L, R ▸ Z) and an arrow between them.
- For j = 1: an arrow s → t between multimaps (L, I, R ▸ Z) is an arrow at each end and a directed cell that fills the square.

*Why it is needed:* an arrow between maps into a limit is then given by its components and the cells that fill their squares, and a lax transformation is given by its components. No case j ≥ 1 follows from the other rules.

Two statements follow for all shapes (§8.4). A k-cell between multimaps is a multimap with one more input ⟦Dᵏ⟧, (shape). And *the tensor of free objects is free on the tuples of their cells*, (tensor): ⟦D¹⟧ ⊗ ⟦D¹⟧ is the free object on a square with one directed cell in it.

## 8.1 Multimaps and their cells

**Shape inputs.** An input may be a free object ⟦Θ⟧ on a pasting context Θ (chapter 7). It is then called a **shape input**.
- (⟦Θ⟧ ▸ C) is a Θ-diagram in C. ( ▸ C) is a point of C.
- (B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C. For k = 1 it is a lax transformation.
- (⟦Dᵏ⟧, B ▸ C) is an oplax k-cell.

So cells between multimaps are multimaps, with one more input.

**Gaps.** An arrow between multimaps (X₁, …, Xₙ ▸ Z) is a cell at an input ⟦D¹⟧. This input can stand before X₁, between two inputs, or after Xₙ. Its place is called its **gap**, and gap g is the place after the first g inputs. The type of arrows in gap g is written a →_g b. With one input, gap 1 gives lax and gap 0 gives oplax transformations. A higher cell has the gap of its boundary.

**Invertible cells have no gap.** The type a ≡ b between parallel multimaps does not mention one. For c : a ≡ b there is an arrow |c|_g : a →_g b in every gap, by the coherence rule: after contracting c, it is the identity of a. So an invertible cell can be moved to another gap. A directed cell cannot, since a lax transformation is not an oplax one.

*Which type a cell of type ≡ has.* Let α, β : a →_g b. "α ≡ β" can be formed over the type a →_g b, with the ends fixed. It can also be formed for α and β as multimaps with an input ⟦D¹⟧, and then the ends may move. These differ: a loop and an identity can be joined in the second sense and not in the first. Unless something else is said, the ends are fixed.

**Contraction, |–|, Inv and (eqv)** are as in chapter 3, for multimaps and in every gap.

### Composition is a coherence

Multimaps compose like the nodes of a tree. For f : (L, X, R ▸ Z) and g : (Φ ▸ X) there is a composite (L, Φ, R ▸ Z), and it is associative up to coherent invertible cells. No rule is added for this. The coherence rule stays as it is, and there are more pasting contexts.

A **planar pasting context** is a planar tree T.
- Its edges are object variables. Every vertex and every edge is used once.
- A vertex with inputs X₁, …, Xₙ and output Y is a pasting context Θ_v of cells, whose lowest cells are multimaps (X₁, …, Xₙ ▸ Y). All its other cells stand in one gap g_v. If Θ_v is a point, the vertex is one multimap.

A context is read as a tree from its entries, and any order of the entries is allowed in which each one follows the variables that its type mentions.

*Example.* f : (x, y ▸ z) and g : (w ▸ y) form a tree. Its composite is a multimap (x, w ▸ z).

**What a tree pastes to.** Go through the inputs of the tree from left to right, and put the shape ⟦Θ_v⟧ of each vertex that has cells into its gap. This list is the **input word** of T. If there are no shapes, the tree pastes to one multimap. If the shapes stand next to each other, after g objects, their tensor is one shape, and the tree pastes to a **cell in gap g**. Its boundary is that of the total cell of Θ₁ ⊗ … ⊗ Θₘ, in the order of the word. If the shapes do not stand together, there is no composite.

*Example.* Take f, f′ : (x, y ▸ z) with β : f → f′ in the last gap, and g, g′ : (w ▸ y) with α : g → g′ in the last gap. The word is x, w, ⟦D¹⟧, ⟦D¹⟧, with α before β. So the tree pastes to the interchanger of α and β, a cell in gap 2.

**The side condition** is that of chapter 2, with this total cell: a type is accepted if there is exactly one cell, or one map, from the value of its first side to that of the second. The total cell is one case, and equal values are the other named one. It is decided in the same way. Over a tree the value of a map is the tree that one gets by grafting. A vertex without cells counts as a vertex whose shape is a point.

*With one input,* a tree is a chain. If its cells stand in the last gap, this is the rule of chapter 2. If they stand in the first gap, the word lists the shapes in the opposite order, so the interchanger of α and β points the other way: from "α first" to "β first". The mirror (§8.7) exchanges the two (`notes/reviews/coherence-rule-mirror-check-2026-12-23.md`).

**What it gives.** f ∘ ⟪L, g, R⟫ is notation for the composite of f and g. Its associativity, its units, the interchange of g and g′ in different inputs of f, and all higher coherences between these, are coherences over trees.

**What is refused.** Exchanging inputs, leaving out a variable, the reverse interchanger, and composites of cells whose shapes do not stand together, such as an oplax cell followed by a lax one.

**No strength is added for directed cells.** By passing inputs into the target, Z to X\Z or Z/X, a tree with cells becomes a chain of maps with one input. So the instances with directed cells follow from the rule with one input, and from the instances over trees without cells (`notes/one-pasting-rule.md` §3).

### Pseudo gaps

A multimap t : (A, W ▸ Z) has a square for each arrow of A and each arrow of W. The square commutes up to a directed cell. We want to say that these cells are invertible. As in chapter 3, §3.4, it is enough to say it for one square, the one of the two universal arrows
```
ev_A : (A/⟦D¹⟧, ⟦D¹⟧ ▸ A)            ev_W : (⟦D¹⟧, ⟦D¹⟧\W ▸ W)
```
Composing gives t ∘ (ev_A, ev_W), with two adjacent inputs ⟦D¹⟧. Such a multimap gives a square, in this way. Pass the second ⟦D¹⟧, and what stands after it, into the target. What is left is a map with an arrow in its last gap, and evaluation at the passed ⟦D¹⟧ is another arrow. The interchanger of the two is the cell of the square. For t ∘ (a, b) it is written sq(t; a, b), and **□_t** := sq(t; ev_A, ev_W).

**Definition.** **t mix(A|W)** means that an element of Inv(□_t) is given.

If there are more inputs, t : (L, P, Q, R ▸ Z) with blocks P and Q that are not empty, then t mix(P|Q) is defined in the same way: pass L and R into the target, and replace P and Q by their tensors.

**Lemmas.** Each is a substitution or one coherence.
- *(MIX-intro).* If sq(t; a, b) is invertible for generic a and b, then t mix(A|W). Take the universal arrows for a and b.
- *All squares.* If t mix(A|W), then sq(t; a, b) is invertible for all a and b, and so are the mixed cells in higher dimensions.
- *Composites.* mix is preserved by putting multimaps into the inputs of t, as long as no block becomes empty.
- *Change along ≡.* t ≡ t′ and t mix(P|Q) give t′ mix(P|Q).
- *Groupoids.* If every input of P is a groupoid, or every input of Q is, then t mix(P|Q). The first case is immediate, since the arrows of P are invertible. The second is a theorem (`notes/groupoid-on-the-right.md`). It is not enough that one input of a block is a groupoid.

For a transformation, that is t : (B, ⟦D¹⟧ ▸ C), t mix(B|⟦D¹⟧) says that t is pseudo.

For a cell between multimaps, mix(P|Q) is asked of the cell itself, read as a multimap with one more input. It is not enough that its two ends have it: a transformation between functors on A × W that is given on (A, W) can have directed mixed cells of its own.

## 8.2 The universal multimaps

The objects of this chapter come with the multimaps of their signatures:
```
m    : (U, V ▸ U ⊗ V)              pairing
e^ℓ  : (A, A\C ▸ C)                evaluation, with the argument first
e^r  : (C/A, A ▸ C)                evaluation, with the argument last
e^m  : A × A\ᵐC → C                evaluation for pseudo transformations
tt   : ( ▸ ⊤)                      the point of the unit
p    : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧)        for pasting contexts Δ and Θ
```
The slash is read off the list of inputs: in A\C the argument A stands on the left.

**Which one is lax.** An arrow in A\C, at the last gap of a map W → A\C, is a multimap (A, W, ⟦D¹⟧ ▸ C). At W = ⊤ it is (A, ⟦D¹⟧ ▸ C), a lax transformation. So the arrows of A\C are the lax transformations, and those of C/A the oplax ones.

**A\ᵐC.** By (C1′) a map W → A\ᵐC is a multimap (A, W ▸ C) with mix(A|W). Its objects are all functors A → C, and its arrows are the pseudo transformations. It is a part of A\C, but not a full one.

## 8.3 The universal properties as rows

Each line says that composing with a fixed multimap is an equivalence between two types of multimaps. L and R are any lists of inputs.

| Name | Multimaps | correspond to | by composing with |
|---|---|---|---|
| pair | (L, U ⊗ V, R ▸ Z) | (L, U, V, R ▸ Z) | m |
| unit | (L, ⊤, R ▸ Z) | (L, R ▸ Z) | tt |
| left | (Φ ▸ A\C) | (A, Φ ▸ C) | e^ℓ |
| right | (Φ ▸ C/A) | (Φ, A ▸ C) | e^r |
| product (×-out) | (L, A × W, R ▸ Z) | (L, A, W, R ▸ Z) with mix(A\|W) | κ : (A, W ▸ A × W) |
| marked | (Φ ▸ A\ᵐC) | (A, Φ ▸ C) with mix(A\|Φ) | e^m |
| shape pair | (L, ⟦Δ ⊗ Θ⟧, R ▸ Z) | (L, ⟦Δ⟧, ⟦Θ⟧, R ▸ Z) | p |

"Correspond" means up to ≡ and in every dimension: there is a multimap on the left for each one on the right, and cells between two on the left are the same as cells between their images. In the rows with mix, these cells have mix too (§8.1). κ is the multimap with the two projections as components.

**Where they come from.** *Left*, *right*, *pair* and *marked* are the rule for signatures at the definitions of §8.0. For *pair* with nonempty L and R, first pass L and R into the target, by *left* and *right*. *Unit* is (A1), *product* is (C1′), and *shape pair* is (tensor), which is derived (§8.4).

**Shape inputs keep their gap.** In the row *left*, a cell in the last gap of a map B → C\D is a multimap (B, ⟦D¹⟧ ▸ C\D). It corresponds to (C, B, ⟦D¹⟧ ▸ D), and C is put before all inputs.

*Example.* It is tempting to say that a transformation between maps B ⊗ C → D is the same as one between maps B → C\D. The first is (B, C, ⟦D¹⟧ ▸ D) and the second (C, B, ⟦D¹⟧ ▸ D). The order of B and C differs, so there is no such rule. With C/ in place of C\ one has (B, ⟦D¹⟧ ▸ D/C), which is (B, ⟦D¹⟧, C ▸ D), and there the shape stands in another gap. For B = C = ⟦D¹⟧ the statement is false in the model.

## 8.4 What is derived

- **Function objects of free objects.** [⟦Θ⟧, C], the object of Θ-diagrams of chapter 6, §6.5, and C/⟦Θ⟧ represent the same maps, so there is a canonical κ_Θ : C/⟦Θ⟧ → [⟦Θ⟧, C]. It is invertible. For Θ = Dⁿ one writes an inverse on each side, using the rows *left* and *right*, and applies (eqv).
- **Tensors of shapes.** ⟦Δ ⊗ Θ⟧ → ⟦Δ⟧ ⊗ ⟦Θ⟧ is invertible. So a multimap out of (⟦D¹⟧, ⟦D¹⟧) is a lax square. This is (tensor) for two pasting contexts, and it holds for any number. It is derived together with (shape) from (arrow), by induction on the dimension. If multimaps with an input ⟦Dʲ⟧ are j-cells, those with the inputs ⟦Dʲ⟧, I are cylinders, by (arrow). ⟦Dʲ⁺¹⟧ is ⟦Dʲ⟧ ⊗ I with its two ends collapsed, so multimaps with an input ⟦Dʲ⁺¹⟧ are (j+1)-cells. The cylinders give the pairs (Dʲ, D¹), from these one reaches all pairs of disks, and by gluing all pasting contexts (`notes/reviews/free-arrow-check-2026-12-23.md`).
- **Associativity.** (A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C), and (A\C)/B ≃ A\(C/B), since both sides represent the same multimaps.
- **Functoriality.** A ⊗ – acts on lax cells and – ⊗ B on oplax cells.
- **Tensors with groupoids.** If one of A, W is a groupoid, A ⊗ W ≃ A × W, by the lemma on groupoids and (C1′).

## 8.5 Conservativity

**The question.** Do the rules of this chapter give new operations on cells of an ω-category?

A *pure* multimap is one from shapes ⟦Δ₁⟧, …, ⟦Δₖ⟧ to a shape ⟦Θ⟧, with no hypotheses. The answer is that pure multimaps are exactly the Δ₁ ⊗ … ⊗ Δₖ-diagrams in the free ω-category on Θ, up to invertible cells. So one gets what CaTT gives in one hom, and nothing else. It is proved from canonicity, that every cell of ⟦Θ⟧ comes from CaTT (chapter 3, §3.10).

*A point to note.* These diagrams are more than the substitutions of the kernel's contexts. In ⟦D² ∨ D²⟧, with the two 2-cells composed along an object of this ω-category, interchange holds in both directions, since we are inside one object (chapter 2, §2.3 (c)).

With hypotheses the answer can change, as one expects: a hypothesis x : ( ▸ ⟦D¹⟧ ⊗ A) gives a new point of ⟦D¹⟧. There is an exact and decidable criterion for which hypotheses do this (`notes/one-sort-closed-structure.md` §7.5).

## 8.6 What does not change

The side condition of chapter 2 and the type ≡ of chapter 3 are the same as before. A multimap with one input is a map, and all that earlier chapters say about maps still holds.

## 8.7 Dualities

A duality D_J reverses the cells whose dimension is in J (chapter 2, §2.7).
- **Reversing maps** has no meaning for multimaps, since a map with several inputs becomes one with several outputs. So 1 ∉ J, and only the ω-categories themselves are dualised. Let X^K be X with the cells of dimension in K reversed.
- **The mirror.** For K the odd or the even dimensions, (X ⊗ Y)^K ≅ Y^K ⊗ X^K. The mirror sends (X₁, …, Xₙ ▸ Z) to (Xₙ^K, …, X₁^K ▸ Z^K). It exchanges A\C with C^K/A^K, and lax with oplax. For odd K it is a symmetry of the rules. This K is the usual op of the ω-category X. A k-cell of X is a (k+1)-cell of 𝒦, so in the numbering of chapter 2 it is J = {2, 4, 6, …}, and not the usual op {1, 3, 5, …} of 𝒦.
- **The total dual** reverses all cells and keeps the order: (X ⊗ Y)° ≅ X° ⊗ Y°. It sends A\C to A°\C° and keeps lax cells lax. It is a symmetry of the rules, and it exchanges the two kinds of fibration (chapter 9, §9.2).

A derivation can be transported along a symmetry. These are statements about derivations and not rules.

## 8.8 One sort of objects

Shapes, free objects and all other objects are of one sort, and any object may stand in any place of a multimap. So the following hold with no further rule: a point ( ▸ C) is a map ⊤ → C, by (A1); a map out of ⟦Θ⟧ is a Θ-diagram; and an input can be discarded, by the row *unit*.

*Why.* With a separate sort for shapes, one would need a second terminal object, a rule for every shape that connects the two sorts, and a condition on contexts.
