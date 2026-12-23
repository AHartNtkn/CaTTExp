# Chapter 7. Free objects

A context Γ can be made into an object: **⟦Γ⟧** is the free ω-category on Γ. Maps ⟦Γ⟧ → C are the same as Γ-shaped diagrams in C. The free arrow ⟦D¹⟧ and the disks ⟦Dᵏ⟧ are examples, and so is ⟦x, s : x → x⟧, whose homs give the natural numbers.

⟦Γ⟧ is not a former of its own. It is the first structure of a signature (sheet §6, "Diagrams as inputs"). This chapter spells out what the rule says in this case, and the uses that later chapters make of it.

## 7.1 What a universal property says

Let R : X → Y be a restriction between ω-categories. Typically X consists of the maps out of a free object, and Y of diagrams. R is an equivalence if it can be lifted in every dimension:
```
(LIFT₀)       y an object of Y
              ⟹  an object x of X and a cell R x ≡ y
(LIFT_{k+1})  u, u′ parallel k-cells of X,   θ : R u → R u′ in Y
              ⟹  a cell v : u → u′ of X and a cell R v ≡ θ
(LIFT≡_{k+1}) u, u′ parallel k-cells of X,   θ : R u ≡ R u′ in Y
              ⟹  a cell v : u ≡ u′ of X and a cell R v ≡ θ
```
This is the coinductive definition of an equivalence. The first two lines say that R is surjective in every dimension, up to ≡. The third says that R reflects invertible cells, so *the lift of an invertible cell is invertible*.

This is a scheme for reading universal properties, and not a rule. For limits, R sends a map to its cone, and the lifts are the terms of chapter 6, §6.2. For first structures, R sends a map to the structure that it induces.

## 7.2 The free object on a context

Let Γ be a closed context of objects and cells. The rules, in the form in which one uses them:
```
(FREE)    ⟦Γ⟧ : ⋆
(GEN)     η_Γ : Γ over ⟦Γ⟧                    the generic diagram
(LIFT₀)   σ : a diagram Γ in C        ⟹   ⟨σ⟩ : ⟦Γ⟧ → C,    β_σ : η_Γ ; ⟨σ⟩ ≡ σ
(LIFT₁)   F, G : ⟦Γ⟧ → C,   θ : a lax transformation from η_Γ ; F to η_Γ ; G
                                      ⟹   ⟨θ⟩ : F → G,       with η_Γ ; ⟨θ⟩ ≡ θ
```
and the same for higher transfors.

- η_Γ sends an object x of Γ to a point ⊤ → ⟦Γ⟧, an arrow of Γ to an arrow between points, and so on.
- The transformation θ is a diagram of shape Γ ⊗ D¹, the cylinder of chapter 5, §5.3. A k-transfor has shape Γ ⊗ Dᵏ.

*Examples.*
- ⟦Dᵏ⟧ is the k-disk. A map ⟦Dᵏ⟧ → C is a k-cell of C.
- A substitution τ from Γ into Δ is a Γ-diagram in ⟦Δ⟧. So it gives a map ⟦τ⟧ : ⟦Γ⟧ → ⟦Δ⟧. The two face maps ⟦Dᵏ⁻¹⟧ → ⟦Dᵏ⟧ are of this kind. ⟦–⟧ respects composition up to a cell of type ≡.
- An operation of CaTT over a pasting context Θ is a cell of ⟦Θ⟧. Its value on a diagram σ in C is the image of that cell under ⟨σ⟩.

**Why it is an instance.** The signature has a carrier X, a point x : ⊤ → X for each object x of Γ, and a cell for each cell of Γ. Its first structure is ⟦Γ⟧ with η_Γ. (LIFT₀) is (lift). (LIFT₁) is (lift) for the target [⟦D¹⟧, C].

**In a list of inputs.** The same holds for maps with several inputs (chapter 8): a map (L, ⟦Γ⟧, R ▸ C) is a Γ-diagram of maps (L, R ▸ C). So a k-cell between maps of any kind is a map with one more input ⟦Dᵏ⟧.

**Weakness.** ⟦Γ⟧ is the free *weak* ω-category on Γ (chapter 4). There is no condition on Γ, since the rule only names the object.

**Conservativity.** Every cell of ⟦Γ⟧ between CaTT terms is joined to a CaTT term. This is the canonicity statement of chapter 3, §3.10, and it holds under the conditions given there.

## 7.3 Attaching a cell

One can also build objects by attaching one cell after another. Let a and b be parallel cells of dimension n − 1 of C, that is, a map ⟦∂Dⁿ⟧ → C from the boundary of the n-disk. Then
```
C[x : a → b]  :=  the pushout of   C ← ⟦∂Dⁿ⟧ → ⟦Dⁿ⟧
```
with a map ι : C → C[x : a → b] and a cell x : ι a → ι b. A map out of it is a map F out of C with a cell F a → F b.

*Example.* ⟦Γ⟧ is obtained from the empty object ⟦ε⟧ by attaching the cells of Γ in order.

So a free object can be made from the empty object and pushouts, and the attachment of a cell from free objects and pushouts. The kernel has both, as first structures.

*Example.* The integers are the homs of the object that one gets from ⟦x, s : x → x⟧ by making s invertible. That is a finite pushout, or one signature with s of type ≡ (chapter 9).

## 7.4 A free object as a colimit

⟦Γ⟧ is also the lax colimit of the Γ-shaped diagram that is constant at ⊤: a cocone under this diagram with vertex C has a point of C for each object of Γ, an arrow for each arrow, and so on. Nothing in the kernel depends on this.

## 7.5 One sort of objects

Free objects are objects like all others. Chapter 8 uses them as shapes: a map with an input ⟦Θ⟧ is a Θ-diagram of maps. In particular a point of C, a map ⊤ → C, is the same as a map ( ▸ C) with no inputs.

*Why this is worth saying.* One could have one sort for ω-categories and another for shapes. Then nothing would relate the two notions of a point, and there is a model in which they differ.
