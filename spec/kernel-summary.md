# Kernel summary

The whole kernel on one page: its syntax, its judgments and its rules, with the notation they need (§§1–10). The list just below says in words what is assumed. §11 lists derived rules, which are not part of the kernel. Each section names the chapter that states it in full. That chapter has the decision procedures, examples, semantics and status, and it is authoritative. Open items are in `notes/open-issues.md`.

## The assumptions

The kernel makes nine assumptions, on top of contexts, substitution and operation symbols (§1). Everything else in the notes and chapters is a definition or is derived from them.

1. **(coh), coherence** (§§2, 4, 5). A type of cells over a pasting diagram has a term if the free structure on the diagram has exactly one cell of that type. So every diagram has a composite, two ways to write the same cell are joined by an invertible cell, and interchange of cells across an object is a directed cell. Cells of type ≡ in the context are contracted to identities first.
2. **(con), contraction** (§§4, 6). To give a cell over something contractible, it is enough to give it at the point. There are three cases: a cell of type ≡ with one end free, a morphism to or from a first or last structure, and a morphism out of a structure, if the type is covariant. By the last one every term is natural.
3. **(con-β)** (§§4, 6). At the point, the cell that (con) gives is the one that was put in.
4. **(eqv)** (§4). An arrow, cell or map between objects that has an inverse on each side comes from a cell of type ≡.
5. **First structures** (§6). For a signature whose entries all end in the object to be made there is an object with that structure, and it has a morphism to every other one, which is unique by (con). Examples are ℕ, coproducts, pushouts, ⊗ and free objects. The object may lie over another object, or over ⋆. Over ⋆ each of its points stands for an object. Universes are examples, and so is *descent:* families on the pieces of a glued object glue to a family on the whole.
6. **Last structures** (§6). Dually, for a signature whose entries all start from the object there is an object with the structure and a morphism from every other one, unique by (con). Examples are limits, function objects, streams and the core.
7. **(prod)** (§6). The product is the tensor with its mixed cells inverted.
8. **(img)** (§8). A full image has no objects besides those it was made from.
9. **(fill)** (§8). A map is an equivalence if, for every cube in the target, every sphere of lifts of it merely has a filling.

*How they are counted.* One assumption is one statement made for one reason, even if it has several rules or cases. Other ways to count give other numbers, so these are the places where it matters:
- 1 states two halves in one condition: composites, and equations t ≡ u between two ways to write a cell. All of them follow from the composites, identities and unit laws with the other assumptions (`notes/associativity-from-connection.md` §0, by hand and read). They are part of the rule because leaving them out makes it longer, and because each is then one term and is decided by comparing values.
- 5 and 6 each stand for the rules (form) and (lift), for every signature of their kind. The forms with inputs beside the carrier belong to them: (arrow), which says what a cell between multimaps with the free arrow ⟦D¹⟧ as an input is, to 5, and lists of inputs for function objects to 6. (arrow) could be counted by itself, which would make ten. It is a family of cases, one for each dimension j ≥ 0 of the cell. No case with j ≥ 1 follows from the other rules and cases (`notes/reviews/free-arrow-check-2026-12-23.md` §4).
- 6 includes a clause about what an entry may start from: X.N, a point of the object together with an arrow to or from a point of a fixed object.
- 2 and 3 have three cases, for one reason. Counted by themselves the three cases of each would make thirteen.
- 4 covers objects and cells in one rule. It gives the cell of type ≡ and the cell that relates it to the arrow.
- 7 has two independent cases, no factors and two factors. More factors follow.
- Descent is derived from the case of 5 with an object over ⋆ (§7), and does not follow without that case. It has two independent parts, gluing along an equivalence (≡) and along any map (→). It is stated for both sides of ⊗, with the gluing cell after the object or before it. Whether one side follows from the other is not known, at either type: no derivation and no separating model is known (`notes/descent-four-variances.md` §4).

Fibrations (§7), invertibility (§4), `grpd_k` (§6), and `trunc n` (§9) are definitions, and opaque definitions (§10) only hide terms. None of them is an assumption.

## 1. Syntax and judgments (ch. 1)

```
Γ, Δ ::= ε | Γ, x : A
A, B ::= ⋆ | t →_A u | t ≡_B u
t, u ::= x | coh_{Δ,A}[σ] | h[σ]             variable, coherence (§2), operation (§10)
       | con_{E,C}(p)[e] | conβ_{E,C}(p)            contraction (§§4, 6)
       | eqv(t; s, s′; l, r) | eqv°(t; s, s′; l, r)     invertible cells (§4)
       | U_X(Φ) | υ_e(Φ) | [σ]_e(Φ)               first and last structures (§6)
σ, τ ::= ⟨⟩ | ⟨σ, x ↦ t⟩
Φ    ::= μ(Δ) | ∀(Δ)                         a signature Δ with its direction, first or last (§6)
```
X is a carrier of Δ, and e a carrier or another entry of Δ. The formers of §6 bind the entries of Δ, and con and conβ bind those of E, a telescope of one of the three forms of §§4 and 6, in C. A constant is an operation symbol of empty arity.

**Displayed boundaries.** In raw syntax an expression names the rule that builds it and records every premise as a complete judgment. A part is left out only if it can be computed from the rest without typing. So every term argument of a former is written with its type, unless the arguments beside it fix that type. In coh_{Δ,A}[σ] and h[σ], σ passes every face as an entry. con_{E,C}(p)[e] carries E with its point δ, the type C, p and every entry of e. At (mor), if C is a type of cells between families, it also carries the two families with all their data: the components of such a cell show only total objects, and the lifts cannot be computed from these. [σ]_e(Φ) carries the carriers and every entry of σ, [p, q, r] (§6, (arrow)) carries its lists of inputs, its ends s and t and the type of r, eqv carries its arrow with the inverse data, and a projection names its clause. This sheet omits the types that the context gives. The choice concerns the syntax only: types are unique, so terms with and without displayed types correspond one to one (ch. 1, §1.1).

| Judgment | Reading |
|---|---|
| Γ ⊢, Γ ⊢ A, Γ ⊢ t : A, Δ ⊢ σ : Γ | contexts, types, terms, substitutions |
| Γ ⊢ps | Γ is a pasting context: globular (ch. 1), or a planar tree (§5) |
| Θ ⊢ct Θ₀ | Θ contracts to the pasting context Θ₀ (§4) |
| Γ ⊢ E ▷ δ | the telescope E over Γ contracts to its point δ (§§4, 6) |
| Γ ⊢ t : (X₁, …, Xₙ ▸ Z) | t is a multimap (§5). X → Z between objects is the type (X ▸ Z); t → u between cells is the cell type |

Every judgment is decidable. Two terms are equal only if they are syntactically identical after substitution. No former has a β, η or other definitional equality: every universal property is stated by cells.

**Reading.** An object is an ω-category, a map is a functor, and higher cells are lax transformations. 𝒦(X, C) is the hom of maps X → C, and a level-k cell into C is a k-cell between maps into C. f ; g means f first, and g ∘ f is the same composite. For cells, β · α is also the composite with α first. Whiskering is written in the order of f ; g: t ◃ α is the cell α with the map t before it, and α ▹ p is α with the map p after it. ⊤ is the last object, ⟦Θ⟧ is the free object on a diagram Θ, so ⟦Dᵏ⟧ is the free k-cell, and [⟦Θ⟧, X] is the object of Θ-diagrams in X. These three are cases of §6. In (X₁, …, Xₙ ▸ Z) a **gap** is a place between two neighbouring inputs, or before the first or after the last one (§5). t ≡ u is the type of invertible cells from t to u. "θ is invertible" means that an element of Inv(θ) is given (§4), and θ : a ≅ b is an arrow a → b given with one.

**Structural rules.** (ε), (ext), (⋆), (→), (var), (⟨⟩), (ext-sub), and for a valid operation symbol h with arity Γ_h and type A_h:
```
(op)    Δ ⊢ σ : Γ_h   ⟹   Δ ⊢ h[σ] : A_h[σ]
```
Globular pasting contexts are generated by (pss), (pse), (psd) and (ps). Planar ones are trees of multimaps (§5); the globular ones are the trees with one input.

## 2. The coherence rule (ch. 1 §1.4, ch. 2)

```
Δ ⊢ps     Δ ⊢ t →_A u     Δ, t →_A u operation-free     SC(Δ, t →_A u)     Γ ⊢ σ : Δ
────────────────────────────────────────────────────────────────────────────────────── (coh)
                 Γ ⊢ coh_{Δ, t →_A u}[σ] : (t →_A u)[σ]
```
- **Operation-free.** Δ and t →_A u are built from variables and coherences only, at every depth: no operation symbol, no binding former, and none of (con), (con-β) and (eqv). If Δ has cells of type ≡, they are contracted first (§4), and Δ ⊢ps is asked of what is left. Anything may occur in σ.
- **Over a planar tree** (§5) the condition is the same and is read through the tree's input word. With one input it is this one, literally.
- **Decision device.** 𝔉(Δ) is the free Gray-enriched category on Δ. For Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ, its homs are 𝔉(Δ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ). This is for cells in the last gap, after the object (§5). For cells in the first gap the factors stand in the opposite order. ⟦t⟧ is the cell of 𝔉(Δ) that t names, and τ_Δ is the total cell.
- **SC**(Δ, t →_A u) holds if 𝔉(Δ) has exactly one cell from ⟦t⟧ to ⟦u⟧. This cell is the value of the coherence. SC(Δ, t ≡_A u) holds if ⟦t⟧ = ⟦u⟧. *In words:* a type has a coherence if the free structure on the diagram has exactly one cell of it.
- **How it is decided.** A cell from ⟦t⟧ to ⟦u⟧ is a finite set of generators of the next dimension whose boundary is ⟦u⟧ − ⟦t⟧ in the top dimension. If ⟦t⟧ = ⟦u⟧, the empty set is the only one.
- **Two cases have names.** A coherence is *of the coherence case* if ⟦t⟧ = ⟦u⟧, and *of the operation case* if ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ. In both there is exactly one cell, the identity and τ_Δ.

So interchange is a directed cell across objects and an equation inside a hom. Two whiskerable 2-cells α, β across an object have the interchanger (f ◃ β) ; (α ▹ g′) → (α ▹ g) ; (f′ ◃ β) if they stand in the last gap, and the one from right to left if they stand in the first. In neither gap does a term have the reverse type. The one cell need not use the whole diagram: over the same diagram f → f′ has a coherence, with the value α. The type f ; g → f′ ; g′ has none, since it has two cells, and one writes one of the two composites.

## 3. Contexts as bases (ch. 4)

Only `coh` requires Δ ⊢ps. A diagram over any other well-formed Γ is a substitution out of Γ, read as a functor out of the free weak ω-category on Γ. Nothing beyond Γ ⊢ is checked.

## 4. Invertible cells (ch. 3)

t ≡ u is the type of invertible cells from t to u. Two rules use them: the coherence rule, with cells of type ≡ allowed in its context, and contraction along one such cell.

**Θ ⊢ct Θ₀**, by κ : Θ₀ → Θ. For an entry c : u ≡_B y or c : y ≡_B u, with y a variable that u does not mention, remove y and c, and put u for y and refl_u for c. If both ends are variables, the one declared later is removed. Do this with a cell of the highest dimension that is left, until no entry of type ≡ is left. If the variables that remain, in some order, are a pasting context Θ₀, then Θ ⊢ct Θ₀. The choices do not change Θ₀ or κ. So this is a property of Θ, like ⊢ps, and for Θ without entries of type ≡ it is ⊢ps.
```
(coh)     Θ ⊢ct Θ₀ by κ,   Θ and A operation-free,   A a type of cells,   SC(Θ₀, A[κ]),   Γ ⊢ σ : Θ     ⟹   coh_{Θ,A}[σ] : A[σ]
(con)     Γ ⊢ E ▷ δ,   C a type of cells over Γ, E,   p : C[δ],   e : E                                  ⟹   con_{E,C}(p)[e] : C[e]
(con-β)   the same C and p                                                                              ⟹   con_{E,C}(p)[δ] ≡ p

Γ ⊢ E ▷ δ :     (≡)   (y : B, c : u ≡ y)   or   (y : B, c : y ≡ u)      ▷   (u, refl_u)           u a term over Γ
                and the cases (lift) and (mor) of §6

(eqv)     t : a → b,   s, s′ : b → a,   l : s ; t ≡ 1_b,   r : t ; s′ ≡ 1_a
                                                ⟹  eqv(t; s, s′; l, r) : a ≡ b,    eqv°(t; s, s′; l, r) : |eqv(t; s, s′; l, r)| ≡ t

refl_a := coh at x ≡ x, over one generic cell x : B, at a : B
|c|    := coh at x → y, over (x, y, c : x ≡ y)
Inv(t) := (c : a ≡ b, d : |c| ≡ t)             for t : a → b, with d over the arrow type a → b (ends fixed)
```
- In t →_A u, no level of A is of type ≡: between invertible cells there are only cells of type ≡.
- A *type of cells* is any type but ⋆. The types X → Z and (X₁, …, Xₙ ▸ Z) of maps are included.
- (coh) is CaTT's rule with ⊢ct in place of ⊢ps, and if Θ has no cells of type ≡, it is the rule of §2. Coherences in Θ and A may again be over contexts with cells of type ≡.
- (con) says: *to give a cell over something contractible, give it at the point.* E ▷ δ is read "E contracts to δ". C may contain any former, and at (≡) there is no condition on it. *Example:* for an object L(y) built from y by any formers and c : x ≡ y, the type L(x) ≡ L(y) is L(x) ≡ L(x) at the point, so p := refl gives a term of it. (con) moves along one cell at a time, and (coh) contracts a whole context at once.
- **In SC,** a term of type ≡ and its arrow |c| have the value of an identity in 𝔉(Θ₀). A coherence over a context with cells of type ≡ has the value of its contraction.
- **(eqv)** a and b are objects, arrows, or parallel multimaps, with t in any gap. l and r have type ≡. If a and b are maps out of an object P, then s and s′ are cells between maps out of P too. So Inv(t) says that t is invertible as a lax cell, with its naturality cells of every dimension. Invertible components of t are not enough: there is a lax endo-transformation with identity components that is not invertible (γ on ΣM, `notes/kernel-combination-attack.md` §9).
- (con) does not occur in Θ or A of a coherence. In a signature (§6) it may occur, and may mention a sort: (con) at (mor) carries it along a morphism.
- No rule concludes a ≡ b from infinitely many cells.

Induction along c with later entries, contraction along several cells, inverses, composites, and closure of invertibility under every operation are derived (§11).

## 5. Multimaps and planar trees (ch. 8)

A multimap t : (X₁, …, Xₙ ▸ Z) is a map out of a list of objects, read as X₁ ⊗ … ⊗ Xₙ → Z. There is one sort of objects, and the unit is ⊤. An input ⟦Dᵏ⟧ is a **shape input**: (B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C, and (⟦Dᵏ⟧, B ▸ C) is an oplax one.

**Planar pasting contexts.** Multimaps have no coherence rule of their own. A pasting context of §2 may also be a **planar tree** T:
- its edges are object variables; a vertex with inputs X₁, …, Xₙ and output Y is a globular pasting context Θ_v whose lowest cells are multimaps (X₁, …, Xₙ ▸ Y) and whose other cells all stand in one gap g_v; each vertex and edge is used once. The entries may be listed in any order in which each follows the variables of its type;
- the **input word** w(T) lists the inputs from left to right, with each vertex's shape ⟦Θ_v⟧ in its gap;
- τ_T composes the vertices. When the shapes stand together after g objects in w(T), τ_T is a cell in gap g, with the boundary of the total cell of Θ₁ ⊗ … ⊗ Θ_m in the order of the word; with no shape it is a multimap (X⃗ ▸ Z);
- SC is as in §2: there is exactly one cell, or one map (X⃗ ▸ Z) if there is no shape, between the values of the ends. The *operation* case is the one whose cell is τ_T. Values are planar trees for maps and cells of the Gray tensor of the shapes for cells. Cells of type ≡ are contracted first (§4), so they and |c| have identity values. Cells of type ≡ between objects are allowed.

With one input, T is a chain and this is §2, in either gap. **f ∘ ⟪L, g, R⟫** is notation for the operation-case coherence of the tree with the two vertices f and g. The identity, associativity, units, interchange of disjoint slots and all their higher coherences are coherences over trees. The instances with directed cells add no strength: they follow from the one-input rule by currying (`notes/one-pasting-rule.md` §3).

**Gaps.** An arrow a → b between multimaps is a cell at a shape input ⟦D¹⟧, which stands in a gap between the inputs. A tree gives a cell in every gap in which its shapes stand together, so 1_a, |c|, and composites of arrows exist in every gap.

## 6. Objects with a universal property (ch. 9 §9.3, ch. 6)

A signature has a first or a last structure, and (con) says that its morphisms are unique and that every term over a signature is natural.

### Signatures

A **signature** Δ over Γ is a context that extends Γ by entries
```
X : ⋆                                          a carrier, or sort
d : (S₁, …, Sₙ ▸ T)      n ≥ 0                 an operation
r : u → v,   r : u ≡ v                         a cell, u and v parallel terms over the earlier entries, between multimaps (S₁, …, Sₙ ▸ T)
```
where the Sᵢ and T are expressions F of this grammar, called **covariant**:
```
F ::= K | X | μΔ′ | ∀Δ′                        K an object over Γ,  X a carrier of Δ,  Δ′ first or last, with F's in its open places

entry        (F₁, …, Fₙ ▸ F)                   every place is open
first entry  (F₁, …, Fₙ ▸ X)                   it ends in a carrier
last entry   (K⃗, X, K⃗′ ▸ F)  or  (K⃗, X.N, K⃗′ ▸ F)      it starts from a carrier, and the objects beside it are fixed
```
**The condition.** Δ is **first** if all its entries are first, and **last** if all are last. A cell entry r : u → v or u ≡ v counts by the type (S₁, …, Sₙ ▸ T) of its ends. A place marked K is *fixed*: it holds an object over Γ, with no carrier of Δ and none of a signature around it. A place marked F is *open*. So a carrier of Δ may stand in Δ′ only in the sources of the entries of a first Δ′, or in the targets of a last one. The condition is about the types of the entries. The terms u and v are any terms. Δ′ is first or last by itself. So it may be a signature over Core(Z′) (§8) with Z′ over Γ, whether Δ is over the same Core, over another one or over none. This holds for the sources and targets of entries and for the target of C in (nat). Inside a term U(Ψ), and in a signature over Core(Z) and ⋆, a source also needs its projection to Core(Z) (§8). *Reason:* an entry that ends in a carrier can be restricted to limits of structures, and one that starts from a carrier, with fixed objects beside it, can be glued over colimits (`notes/reviews/first-and-last-comparison-check-2026-12-23.md`). There is no entry S ≡ T between objects.

⊤, limits, homs at points and the cotensors A\F, F/A, A\ᵐF by an object A over Γ are cases of ∀Δ′. Tensors, products with K, coproducts and pushouts are cases of μΔ′.

**X.N** is the carrier *extended* by a fixed object: for a base P (below), any map n : N → P over Γ and any term x : X → P over the earlier entries it is one of the lax pullbacks
```
N ↓ X  :=  ∀(W ; a : W → N,  b : W → X,  r : a ; n → b ; x)              X ↓ N  :=  ∀(W ; b : W → X,  a : W → N,  r : b ; x → a ; n)
```
where r is a cell between maps W → P in either gap, after W or before it. So an entry may start from a point of X, a point of N, and an arrow of P between their images. That x may be any term is no addition: with an entry x′ : X → P and a cell x′ ≡ x the signature is allowed for an entry x′, and (con) contracts the two. There is no condition on n, because that arrow is part of the point and nothing has to be lifted (`notes/extension-by-comma.md`). For P = ⊤ this is A × X, and for P a groupoid it is N ×_P X. An entry with source N ×_P X, for a fibration N → P of either variance and side (§7), is derived (§11, (ext)). For other maps N → P such an entry is refused: pulling back along them need not preserve colimits.

**Bases.** A **base** B is an object over Γ, or ⋆^v for a variance v ∈ {+, −}, with ⋆ := ⋆⁺. A map S⃗ → ⋆^v is a *family*, written F : (S⃗ ▸ ⋆^v). This is notation for F : Fib^v(S₁ ⊗ … ⊗ Sₙ) (§7), and f ; F is the pullback. **A family over S⃗ is an object over S⃗, and every cell between families lies over S⃗, in every dimension.** So a cell F → G is a map of the total objects over S⃗, from F to G at ⋆⁺ and from G to F at ⋆⁻, which need not preserve lifts: a map m with a cell o : m ; p_G ≡ p_F (at ⋆⁺). A cell ≡ between two such maps m and m′ is a cell θ : m ≡ m′ with a cell (θ ▹ p_G) · o′ ≡ o (at ⋆⁻, with p_F for p_G). A cell θ that does not lie over S⃗ is none: the loop at every point of the circle, θ : 1 ≡ 1 on the family 1_{S¹}, would make the loop trivial. A cell F → G stands in the gap after S⃗. This is ⋆ read with families at the side ◁. ⋆ may also be read with families at ▷ (§7, *Side*), and then a cell F → G stands before S⃗. F ≡ G is an equivalence over S⃗. The carriers of one signature may lie over ⋆⁺ and ⋆⁻, and every other place that takes ⋆ takes ⋆⁻ as well. The total dual of `notes/kernel-soundness.md` S.3 exchanges ⋆⁺ and ⋆⁻ (`notes/duality-over-the-sort.md`). *Terms of ⋆* over the entries of a signature are restricted to two forms (§8). A base may stand under a carrier (next paragraph), for P in X.N, and as the object in which the cells of a cone lie, with the condition on their ends that entries over ⋆ have (next paragraph). For example, for x := a ; El into ⋆⁺ and n := ⊤, a point of ⊤ ↓ W is a point w of W with a point of El_{a(w)}. Here x is an earlier entry a followed by a fixed family, and not an entry. The same holds for r ▹ El, for an earlier cell r of X. ⋆ itself is not a source, and no entry of a last signature ends in ⋆. The total object E of the family El of a carrier X is ⊤ ↓ X at ⋆⁺ and X ↓ ⊤ at ⋆⁻, up to ≡, and may be written for it in a source. So E and the pullback S ×_X E along a map S → X are covariant, and may be the target of C in (nat). (At ⋆⁻ a cell El_x → ⊤ is a map ⊤ → El_x.) No entry of Δ itself ends in E.

**Carriers over a base.** In a first signature a carrier may be declared as X : ⋆ over B. This gives a map p : X → B, written El if B is ⋆, and an entry that ends in X is then declared *over* a term of B:
```
d : S⃗ → X  over w                w : (S⃗ ▸ B) a term over the earlier entries          stands for  d  and  o_d : d ; p ≡ w
r : u → v  over ω                ω : u ; p → v ; p a term over the earlier entries     stands for  r  and  o_r : r ▹ p ≡ ω
```
and the same with ≡. So neither w nor ω, nor the inverse data in it, mentions the entry itself: over its own value an entry has no condition, and a first structure would then make any two values equal. *Over ⋆* an entry → goes between multimaps, and an entry ≡ between multimaps, arrows, or cells ≡. A k-cell →, k ≥ 2, is written as an arrow with the further input ⟦Dᵏ⁻¹⟧, and entries ≡ for its boundary. The disk stands after S⃗ (before S⃗ at ▷, with the two ends of the cell exchanged). So its value is a map over S ⊗ ⟦Dᵏ⁻¹⟧, and is pseudo at the arrows of the fibre. A cell of X in another gap than that of the side is not declared over a cell between families. It is written as an operation: with the sources (S₁, S₂) and the middle gap, for example, as d : (S₁, ⟦D¹⟧, S₂) → X over a family over S₁ ⊗ ⟦D¹⟧ ⊗ S₂, with entries ≡ for its two ends. If any cell between maps of total objects could be its value, the kernel would be inconsistent (`notes/directed-cells-over-the-sort.md`). The ends of ω are u ; p and v ; p. If u and v are entries d and d′ over w and w′, a cell w → w′ gives such an ω, moved along the cells o_d and o_d′. So "r over ω₀ : w_u → w_v", where w_u is u ; p moved along the cells o of the operations in u, is notation. The type of o_r does not use w_u, because w_u is found by recursion on the body of u, and then unfolding an opaque definition (§10) in u would change the type. The map p and the cells o are the only parts of a first signature that end in a base. A carrier that is not over a base is called unbased. A carrier has at most one base. (In a signature over Core(Z), §8, Core(Z) is not counted, since it stands for ⊤ there. For X over an object and over ⋆ at once there is a derived form, §11, *Over ⋆*.) *An entry p : X → A of another kind is refused:* (X, z : ⊤ → X, p : X → A) has no first structure if A has two points, since a morphism preserves p(z).

**Targets that are limits.** An expression is **`lim`** if no carrier of Δ occurs in it inside a μΔ′. In a first signature an entry S → T with T `lim` is notation for the entries that a map into T consists of: a map into [K, X] is an entry (S, K ▸ X), and a map into a limit is an entry for each leg and each cell. A leg into an object over Γ is given by the map to B. For a directed cell between maps S → [K, X] the free arrow stands in the gap of the cell: it is an entry (S, ⟦D¹⟧, K ▸ X) for a cell after S, and (⟦D¹⟧, S, K ▸ X) for a cell before S, with two cells of type ≡ for its ends. A coinductive T, such as the streams in X, does not unfold in this way and is not allowed as a target of a first entry.

**Sources that are tensors.** Dually, in a last signature a map or cell out of K⃗ ⊗ Y ⊗ K⃗′, with Y a carrier or an extension X.N and the K's fixed, is notation for the same map or cell after the universal multimap, an entry from the list (K⃗, Y, K⃗′). The condition is applied to that entry, so this allows no new signature, and X ⊗ X is still refused. The last cell of Core(Y) (§8) and the cell c′ of Fib(G, G′) (§11) are last entries in this way (`notes/decidability-new-kernel.md` §4.10, A-1).

### Structures and morphisms

A **structure** of Δ on A, also called a **model**, is a substitution σ : Δ[A/X].

A **morphism** h : σ → τ has a map h_X : A → B for each carrier, and for each other entry e, operation or cell, with sources S⃗ and target T, one cell
```
h_e : (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e
```
Both sides say how τ_e looks from σ. On the right it is τ_e itself after S⃗(h), for a cell S⃗(h) ◃ τ_e. On the left σ_e is carried along h by (nat) below, the case (mor) of (con), over the entries before e. So a map preserves e if the two agree. S(h) : S(A) → S(B) is h_X at a carrier X, 1_{S(A)}⟨h⟩ at any other covariant expression, and is left out if S is recorded as over Γ. Here ⟨h⟩ is (nat) at C := (S(A) ▸ S(B)), over the initial part of Δ that is recorded with S. A signature records with each source the initial part over which it is typed, or that it is over Γ. The elaborator takes the shortest one. S(1) is S(h) at h = 1_σ, literally. The morphism 1_σ has 1_A at the carriers and the cell of (nat-β) at the other entries.

*Typing.* At an operation both sides are multimaps (S⃗(A) ▸ T(B)). At a cell r : u → v both are cells S⃗(h) ; u[τ] → S⃗(h) ; v[τ], whatever the terms u and v are, and the same with ≡. The type of h_e uses only h at the entries before e, so it is given by recursion on the length of Δ.

For a carrier over B, a morphism preserves p and every cell o, since they are entries. *Over ⋆,* El with its lifts is one entry, and so is each cell o with its inverse data: an initial part of Δ has all of it or none. There is one exception, at (mor): the signature there may end with the first part alone of a cell o over ⋆ or of a cell between families, which is a map or a cell of total objects, since the types of the later components use it. At El a morphism has an equivalence El_σ ≡ h_X ; El_τ over σ_X. The cells o are entries between total objects, with components as above. Lifts and inverse data are properties and get no component. For lifts this is an abbreviation: a component for them would lie in a contractible type (`notes/which-rule-carries-associativity.md` §3), so leaving it out assumes nothing. A cell r : u → v between families is a map m of total objects and a cell q, and both have a component as above, (W_u(1) ; m_σ)⟨h⟩ ≡ W_u(h) ; m_τ and (W_u(1) ◃ q_σ)⟨h⟩ ≡ W_u(h) ◃ q_τ, where W_u is the total object that m starts from. The same holds for the two parts of a cell ≡ between such cells (`notes/rules-typed-at-every-signature.md` §4.6). As every target of an entry, the total object where m ends is a covariant expression. In a last signature it always is. If d is declared over w = U(Ψ) (§8), the total object W of w is the source of such an entry, and W(h) is w[σ] ≡ S(h) ; w[τ], given by (nat), followed by the projection. "X over B" means that X is declared over B, and p may be used in the types of entries.

### The rule

```
(form)     Δ first or last                     ⟹  U : ⋆ for each carrier,   υ : Δ[U]
(lift)     σ : Δ[A]                            ⟹  [σ] : υ → σ  if Δ is first,      [σ] : σ → υ  if Δ is last

Γ ⊢ E ▷ δ, continued from §4:
(lift)     (h : υ → τ) if Δ is first,   (h : τ → υ) if Δ is last        ▷   [τ]             τ : Δ[B] over Γ
(mor)      (B : ⋆ for each carrier,   τ : Δ[B],   h : σ → τ)            ▷   (A, σ, 1_σ)     Δ any signature,  σ : Δ[A] over Γ,
                                                                                            with a condition on C, below
```
(con) and (con-β) at (lift) are called **(unit)** and **(unit-β)**, and con is written p⦃h⦄. At (mor) they are called **(nat)** and **(nat-β)**, and con is written p⟨h⟩. So p⦃[τ]⦄ ≡ p and p⟨1_σ⟩ ≡ p. In both, C is a type of multimaps, or of cells → or ≡ of any dimension between multimaps. It is displayed in the term, like the type of a coherence.

(unit) says: *to give a cell for every morphism between τ and υ, give it for the lift.* There is no condition on C. At C := ([τ]_X ≡ h_X) and p := refl it gives [τ]_X ≡ h_X for every h, and at an entry e it gives [τ]_e⦃h⦄ ≡ h_e. So any two morphisms are joined at every entry (§11, *Uniqueness*), and no definition of a cell between morphisms is needed. In particular [υ] and 1_υ are joined.

In (nat), C has a condition, which is that of a last entry without its carrier. **All its sources are over Γ, and its target is a covariant expression in the carriers B**, that is, an F of the grammar above. C may also be a type w ≡ w′, or a type of cells ≡ between such cells, with sources over Γ, where w and w′ are terms of ⋆ (§8), or such terms after a map. A morphism preserves w and w′ up to ≡. The same for a type w → w′ is derived from this (`notes/rules-typed-at-every-signature.md` §4.6, Lemma 2). Everything else is refused, B\A for example, where B stands in a fixed place: with it, every h : A → B would have a retraction. The terms in the target may mention τ and h, and the ends of C are any terms. In words: *to give a cell for every morphism out of σ, give it for the identity.*

A cell of type ≡ can be contracted in any C. A map can be contracted only if C is covariant, and only because the cells h_e are of type ≡. That every term c over Γ, Δ is natural, c[σ] ; T(h) ≡ S⃗(h) ; c[τ], is the case where C is this type (§11). Two consequences are used at once. If the target of C is over Γ, then p⟨h⟩ ≡ p. If p is a multimap with target T(A), then p⟨h⟩ ≡ p ; T(h). Both are (nat) at the type of the cell to be found, which at h = 1_σ is given by (nat-β). So for the product the cell of (lift) at a reads f ≡ ⟨f, g⟩ ; a.

*Why (nat) is a rule.* For terms whose bodies are visible it adds no strength: each instance of (nat) and (nat-β) can be proved from the other rules, by recursion on the terms (`notes/naturality-from-bodies.md`, argument level, read). But then the types of (lift) and (unit) would be written by a program that reads the bodies of the terms in Δ, and the checker would have to trust it. With the rule, the type of a morphism is a short expression that does not look inside them.

A conclusion that is a structure or a morphism stands for one term for each carrier and each entry. Everything is stable under substitution in Γ.

**Notation.** The first structure is μΔ, with υ written η and [σ] written rec_σ. It is the **initial model**. The last structure is ∀Δ. If all targets of Δ are over Γ, Δ is called a **cone**. Its carrier is written W and is called the apex, ∀Δ is its **limit**, υ is written π and [c] is written Λc. For f : V → W, c ∘ f is the cone c with f put before it. A last structure with the carrier in a target is a **coinductive object**. A cell written ≅ is of type ≡.

**Inputs beside the carrier.** Multimaps have several inputs, and (lift) and (unit) have to say what they mean when the first or last structure is one of them. Two cases are enough, the free arrow and the residuals. Let I := ⟦D¹⟧ be the free arrow, the first structure of two points and an arrow i : 0 → 1.
```
(lift)     j = 0:  p, q : (X⃗, Y⃗ ▸ A),  r : p → q in the gap after X⃗
                                               ⟹  [p, q, r] : (X⃗, I, Y⃗ ▸ A)
           j ≥ 1:  s, t parallel (j−1)-cells between multimaps (X⃗, I, Y⃗ ▸ A), in the gap after X⃗,
                   p : s[0] → t[0],  q : s[1] → t[1],  r : ∂ᵢ(s, t; p, q)
                                               ⟹  [p, q, r] : s → t
                   in both,  e₀ : [p, q, r][0] ≡ p,  e₁ : [p, q, r][1] ≡ q,  eᵢ : mv([p, q, r][i]; e₀, e₁) ≡ r
           σ : (A, W₁, …, Wₙ ▸ C),  n ≥ 0      ⟹  [σ] : (W₁, …, Wₙ ▸ A\C),    [σ] ; υ ≡ σ,    and the same for C/A
(con) at (lift)    the same, where h is
           c : (X⃗, I, Y⃗ ▸ A)  or  c : s → t  with cells  κ₀ : c[0] ≡ p,  κ₁ : c[1] ≡ q,  κᵢ : mv(c[i]; κ₀, κ₁) ≡ r,
                                                             (c, κ₀, κ₁, κᵢ) contracted to [p, q, r] with the cells of (lift)
           a multimap f : (W₁, …, Wₙ ▸ A\C)  with a cell  κ : f ; υ ≡ σ,        (f, κ) contracted to [σ] with the cell of (lift)
```
The first case is called (arrow). c[0], c[1] and c[i] are c with the cells of I put into the slot of I. For a j-cell c the first two are j-cells, and c[i] is a (j+1)-cell, the total cell of c and i, which stand in neighbouring gaps. ∂ᵢ is a displayed type over s, t, p, q such that c[i] : ∂ᵢ(s, t; c[0], c[1]) for the generic c is an operation, which SC checks. Its faces are the ends p and q and the cells s[i] and t[i], as a coherence carries its type (A-2 of the same §4.10). Nothing in it is moved. The cells s[i] and t[i] in it have their own displayed types, one dimension lower. At j = 1 it is s[i] ; q → p ; t[i], a square with a directed filler (formulas: ch. 5 §5.3.1). **mv** moves c[i], which goes between c[0] and c[1] or has them in its boundary, to the type of r. At j = 0 it is the coherence of type a′ → b′ over (S⃗, T, a, a′, k : a ≡ a′, b, b′, l : b ≡ b′, m : a → b), where a, a′, b, b′ : (S⃗ ▸ T) and the arrows are in the gap of i. At j ≥ 1 it is likewise one coherence: of type ∂ᵢ(s, t; a′, b′) over (S⃗, T, the sphere s, t, c, a, b, e : a → b, a′, k : c[a] ≡ a′, b′, l : c[b] ≡ b′), with c[e] for m. It contracts along k and l to c[e], the coherence that c[i] is at e (S178). The mv of *Cells of cones* (§8) and of (lift→), which also moves the lower ends, is another coherence of the same kind. At c := [p, q, r] with p := c[0], q := c[1], r := c[i] and κ := refl this gives [c[0], c[1], c[i]] ≡ c, after the cell mv(m; refl, refl) ≡ m, a coherence at every j, since contraction puts mv(c[i]; refl, refl) for r. In words: *a j-cell between multimaps with one more input I is a cylinder: its two ends and the cell between them.* What is contracted is c with all three cells, so r is part of the data and nothing says that it is unique.

The second case says that A\C is the residual for lists of inputs too. Here υ : (A, A\C ▸ C) is the evaluation, and f ; υ is υ with f in its slot. At κ := refl this gives [f ; υ] ≡ f. Everything else is derived (§11): that a k-cell between multimaps is a multimap with one more input ⟦Dᵏ⟧, (shape), so that what the rule says about maps holds for cells of every dimension; that the tensor of free objects is free on the tuples of their cells, (tensor); and, by currying the other inputs away, the input ⟦D⁰⟧, other first structures, and all other limits on a list.

**Tensors of shapes.** Nothing is assumed about them. That ⟦D¹⟧ ⊗ ⟦D¹⟧ is a square with a directed cell in it, and what an arrow into a limit is, follow from (arrow): (tensor), (lift→) (§11).

**Diagrams as inputs.** Let Θ be a finite list of points and cells, of type → or ≡, whose boundaries are parallel terms over the earlier ones. The free object ⟦Θ⟧ is the first structure of Θ, with the points placed as x : ( ▸ X). A Θ-diagram in the multimaps (L, –, R ▸ A) is the same as a multimap (L, ⟦Θ⟧, R ▸ A) (§11).

**Instances.**
```
A × B      ∀(a : W → A, b : W → B)                        Hom_C(x, y)   ∀(r : ! ; x → ! ; y)
f ×_C g    ∀(a, b, r : a ; f ≡ b ; g)                     f ↓ g         ∀(a, b, r : a ; f → b ; g)
A\C        ∀(e : (A, W ▸ C))                              C/A           ∀(e : (W, A ▸ C))
A\ᵐC       ∀(e : A × W → C)                               U ⊗ V         μ(X, m : (U, V ▸ X))
A ⊔ B      μ(X, a : A → X, b : B → X)                     A ⊔_C B       μ(X, a, b, r : f ; a ≡ g ; b)
⟦Θ⟧        μ(X, Θ placed in the multimaps ( ▸ X))         ℕ             μ(X, z : ⊤ → X, s : X → X)
streams    ∀(hd : X → A, tl : X → X)                      Core(Y)       §8
circle     μ(X, x : ⊤ → X, ℓ : x ≡ x)
```
In Hom_C(x, y), ! is the map W → ⊤. The circle is also the pushout ⊤ ⊔_{⊤ ⊔ ⊤} ⊤, the form in which descent (§7) applies to it.

lim_Θ[θ] and colim_Θ[θ], for a finite context Θ, are the limit of the cone and the colimit of the cocone that the elaborator writes from Θ (ch. 5 §5.4).

### Notation for data

Nothing here is a rule. The residuals /, \ and the evaluation ev_B are the last structures above, and [⟦Dʲ⟧, C] is a limit.
- *Pseudo.* For a cell t between maps B → C with hd(t) := dim t − 1 ≥ 1, let □_t := ev_B ⊗ t be its Gray cell with the universal arrow ev_B of B, over [⟦D¹⟧, B]. t is **pseudo** if □_t is invertible.
- *Gap.* For t : (L, P, Q, R ▸ Z) with P, Q nonempty blocks, let □^{P|Q}_t be the square of t ∘ (ev_{⊗P}, ev_{⊗Q}) at the universal arrows, over ⊗P/⟦D¹⟧ and ⟦D¹⟧\⊗Q, with L and R curried into Z. The square of m : (X, ⟦D¹⟧, ⟦D¹⟧, Y ▸ Z) is the Gray cell α ⊗ λ of the arrow α : X → (Z/Y)/⟦D¹⟧ that m curries to and the universal arrow λ of (Z/Y)/⟦D¹⟧ (ch. 8 §8.1). **mix(P|Q)** for t is Inv(□^{P|Q}_t): every mixed cell of ⊗P against ⊗Q is sent to an invertible cell. For a cell at a shape input it is read on the cell itself.
- *Shape inputs.* A cell at a shape input is invertible if its full currying, a k-cell of the curried hom, is.
- *Object data.* With C_jC := [⟦Dʲ⟧, C] and ev_k : u_k → v_k the universal k-cell of C, a cell between maps out of C_kC (k = 1: ev_1 : src → tgt, over [⟦D¹⟧, C]):

| Name | Meaning | Datum |
|---|---|---|
| C `grpd_k` (k ≥ 1) | every cell into C of hom-dimension ≥ k is invertible | Inv(ev_k), that is c : u_k ≡ v_k and \|c\| ≡ ev_k |
| C `trunc n` (n ≥ −2), also `C : ⋆^{≤n}` | every cell into C of level > n is invertible and has a filler | §9 |

**Labels** are abbreviations for entries of a signature or a cone, used in the text only. `inv` on a cell r : u → v stands for r : u ≡ v. `ps` and `mix(P|Q)` stand for the two entries of Inv(□_r) and of Inv(□^{P|Q}_m), and `inv` on an operation for its inverse data (s, s′, l, r) of (eqv). In lim^μ and colim^μ the cone has an entry of type ≡ at each variable in μ.

*Abbreviations in a signature.*
- d invertible, for one input: the further entries s, s′ : T → S, l : s ; d ≡ 1, r : d ; s′ ≡ 1. So S has to be a carrier or `lim` in a first signature, and T has to start from the carrier in a last one.
- `grpd_k` on a sort X over B, in a first Δ: the two entries of Inv(ev_k), for the universal **vertical** k-cell of X, that is ev_k restricted to C_kX ×_{C_kB} C_{k−1}B. They say that a cell u of X of level ≥ k is invertible as soon as its image in B is an identity, and so as soon as that image is invertible. For X unbased this is the datum above. A map p : S → T has the relative datum if this holds for S over T. It holds for the structure map of a sort that carries it, for invertible maps, for maps with a `grpd_k` source, and for composites. A term that uses it displays it.

A sort X, and μΔ, have an absolute datum m only when X is unbased or the object it is over carries m.

### Products (ch. 8)

Two operations give an element of Inv of a canonical map.
```
(prod)     Inv( μ(X, x : ( ▸ X)) → ⊤ )                  A, B : ⋆   ⟹   Inv( μ(X, m : (A, B ▸ X), m has mix(A|B)) → A × B )
```
So a product is the tensor with its mixed cells inverted. The first case is called (A1). The second is called (C1′): its map is the lift of the two projections (A, B ▸ A) and (A, B ▸ B), which discard an input by (A1). Neither follows from the other rules (`notes/what-could-still-go.md` §3a, the models 𝒢 and 𝒬). For more factors, the tensor with the mixed cells inverted at every cut of the list into two parts is the product too. This follows from two factors (the same section, read).

## 7. Fibrations and descent (ch. 9 §9.2)

**Fibrations are data, not types.** A family over X is a map p : E → X with, for every arrow f out of p(e), a cocartesian arrow out of e over f.

*Cocartesian.* Let p : E → X, and let a : u → v be a cell between maps T → E, for any T. **a is cocartesian** for p := Inv(χ(a)), where χ(a) : L(v) → R(a) is a map between two last structures:
```
L(v)  :=  ∀(W ; t : W → T,  e : W → E,  w : v ∘ t → e)
R(a)  :=  ∀(W ; t : W → T,  e : W → E,  m : u ∘ t → e,  k : p ∘ v ∘ t → p ∘ e,  r : m ▹ p ≡ k · (t ◃ (a ▹ p)))
χ(a)  :   w  ↦  ( w · (t ◃ a),   w ▹ p,   a coherence )
```
So an arrow out of v is an arrow m out of u with a factorisation of its image through the image of a. The apex W is an entry, so this is said of whole objects: of arrows, and of all cells between them. Read at single points the condition would be weaker (`notes/fib-by-a-cocartesian-arrow.md` §2).

*Families.* The lax comma is T E := E ×_X [⟦D¹⟧, X], with pr : T E → E, cod : T E → X and uni : p ∘ pr → cod, the cell of the cotensor. These are limit terms (§6). A point of T E is an object e of E with an arrow f out of p(e). **Fib(X)** is notation for the context
```
E : ⋆,  p : E → X,  α : T E → E,  o : p ∘ α ≡ cod,
ℓ : pr → α,                    the chosen arrow out of e
c : |o| · (ℓ ▹ p) ≡ uni,       it lies over f
j : ℓ is cocartesian
```
The entries α, o, ℓ and c choose an arrow out of e over f, and j is a property of that arrow. A **lift** of a cell φ : p ∘ g → f, for g : B → E and f : B → X, is α, o, ℓ, c, j with B, g, f, φ in place of T E, pr, cod, uni. Fib(X) is a property of (E, p): any two elements are joined (`notes/fib-by-a-cocartesian-arrow.md` §3, with `notes/fibrations-by-lifts.md` §2). A **map of fibrations** F → F′ over b : X → X′ is h : E → E′, s : p′ ∘ h ≡ b ∘ p, and the datum that ℓ ▹ h is cocartesian for p′. Equivalently, the comparison c_h : α′ ∘ T_b h → h ∘ α that j′ gives is invertible. Nothing in this paragraph is a rule.

*Factorisations through f.* In R(ℓ), k starts at p ∘ α and r speaks of ℓ ▹ p. In practice one has a factorisation through f, that is k : cod ∘ t → p ∘ e and r : m ▹ p ≡ k · (t ◃ uni). The two are the same data, moved along o and c. The invertible map between them is called `move`, and (tr-lift), c_h and the naturality of ℓ use it. Transport along a lax cell, base change, composites, the free fibration T Y and directed path induction are terms built from the definition (§11, "Transport and fibrations").

Tests of the definition, such as that 1_X is a fibration, are in `notes/fibrations-by-lifts.md` §3.

**Variance.** The definition above is the *cocartesian* one, Fib = Fib^+. The *cartesian* one, Fib^−, has T E := X ↓ p, with dom in place of cod, ℓ : α → pr, L and R with their cells reversed (ℓ is cartesian), and the comparison of a map of fibrations in the other direction. Descent is derived from (lift) into ⋆^v, for each variance v.

**Side.** A cell between maps W → C stands in the gap after W or before it (§5). In the definitions above all of them stand after: maps into [⟦D¹⟧, X] are multimaps (W, ⟦D¹⟧ ▸ X), and w, m, k and ℓ are such cells. This is the side ◁. With all of them before, and multimaps (⟦D¹⟧, W ▸ X) for [⟦D¹⟧, X], one gets the definitions at the side ▷. Fib means Fib at ◁ if no side is written. The two sides differ only over a base with directed 2-cells: for f ⇒ g, families at ◁ are covariant in this 2-cell and families at ▷ contravariant. So variance and side together give the four variances of fibrations over a 2-category (`notes/descent-four-variances.md` §1). *The mirror* reverses the order of all inputs and, inside every object, the direction of the cells of even dimension. It exchanges the sides, and it sends every rule of this sheet to a rule of this sheet or to a derived one: (arrow) (§11); (cubes), which has no side, and (img), since a map is fully faithful at one side iff it is at the other (`notes/cubes-in-place-of-disks.md` §§2, 5, read in `notes/reviews/cubes-in-place-of-disks-check-2026-12-23.md`); the coherence rule instance by instance (`notes/reviews/coherence-rule-mirror-check-2026-12-23.md`, read). Core goes to the mirror definition of the same object. So what is derived for one side holds for the other, by the mirrored derivation.

**Descent** is derived from carriers over ⋆ (§6): *families on the pieces of a glued base, with a map between them over the overlap, glue to a family over the base, and its restrictions to the pieces are the given ones.* It gives ΩS¹ ≃ ℤ, disjoint and stable coproducts, effective quotients, gluing of families and the Grothendieck construction over graphs (`notes/descent-and-what-it-gives.md`), through the operations of §11. Let Δ be a first signature with all sources over Γ, whose cells are of the kinds allowed over ⋆ (§6), such as that of a pushout, and let σ be a family σ_d over the source of each operation d and a cell σ_r between families for each cell r. Then
```
Δ′ := ( X over ⋆;  d over σ_d;  r over σ_r )  is a signature over ⋆, with first structure U′ and El′.
Without El′, U′ has a structure of Δ. So (lift) gives  u : μΔ → U′,   and   [σ] := u ; El′ : (μΔ ▸ ⋆)   has   υ_d ; [σ] ≡ σ_d   and the transport σ_r along υ_r.
```
[σ] is unique up to ≡ (`notes/structures-over-a-base.md` §7a, read). This is called **(lift) into ⋆.** Every case comes from two. For the pseudo pushout B ⊔_A C of j and k, and for the Gray cylinder A ⊗ I, I := ⟦D¹⟧, it reads
```
F_B : Fib(B),  F_C : Fib(C),  h : j ; F_B ≡ k ; F_C        ⟹   F : Fib(B ⊔_A C),    ι_B ; F ≡ F_B,   ι_C ; F ≡ F_C,   and h is the transport along the cell
F₀, F₁ : Fib(A),  h : F₀ → F₁ any map over A               ⟹   F : Fib(A ⊗ I),      ι₀ ; F ≡ F₀,     ι₁ ; F ≡ F₁,     and h is the transport along the cell
```
So h may be any map at →, and is an equivalence at ≡. The statement at ▷ has fibrations at ▷ and I ⊗ A for A ⊗ I. Neither case follows from the other (`notes/descent-is-effectivity.md` §8). Whether one side follows from the other is not known: no derivation and no separating model is known (`notes/descent-four-variances.md` §4). Which object the total object of F is, is derived: it is glued from the total objects of the pieces. That is (effective) (§11), and the two statements are equivalent (`notes/structures-over-a-base.md` §7, read). The other half of descent, that every family over a glued base is glued from its restrictions, is derived too, and so is the rule for cartesian families (§11, (universal), (effective⁻)).

*Status:* argument level, read. Reasons, soundness and the list of readings are in `notes/descent-is-effectivity.md` §10. `notes/README.md`, "Fibrations and descent", gives a reading order.

## 8. The core and the full image (ch. 6 §§6.8–6.9)

This section comes after descent because its rules need that Core(Y) and ℕ are groupoids, and that rests on descent at → (§11, *What rests on what*).

### The core (ch. 6 §6.9)

G is a groupoid if it has the `grpd_1` datum Inv(ev_1): every arrow of G is |c| for a cell c of type ≡. The core of Y is the last groupoid with a map to Y, and the free groupoid on W is the first one with a map from W. For the last one the condition has to be written on maps out of X. Let I := ⟦D¹⟧ and let can : X ⊗ I → X × I be the canonical map. For the first one, src, tgt : [I, X] → X, and ev : src → tgt is the universal arrow of X.
```
Core(Y) := ∀(X;  ι : X → Y;  k, k′ : X × I → X ⊗ I,  k ; can ≡ 1,  can ; k′ ≡ 1)
|W|     := μ(X;  η : W → X;  c : src ≡ tgt,  |c| ≡ ev)
```
Core(Y) says that the squares of X ⊗ I are invertible. *Derived* from (effective) at → (§11, (core-grpd)): can is invertible iff X is a groupoid. So Core(Y) is a groupoid, and every map from a groupoid to Y factors through ι, uniquely up to ≡. *Derived:* ι is monic (from: Y → [⟦D¹⟧, Y] is monic, by (eqv)). The k-core for k ≥ 2, the last object over Y with the `grpd_k` datum, is a construction, §11 (k-core).

### The full image (ch. 6 §6.8)

A carrier X over a base B is **full over B** if it has two entries, a cell → and a cell ≡:
```
d : a → b  over g        for a, b : X  and  g : a ; p → b ; p
                         source   H := X ↓ X := ∀(W;  a, b : W → X;  g : a ; p → b ; p)
e : d ≡ r  over κ        for a, b, g  as in d,  r : a → b  and  κ : g ≡ r ▹ p
                         source   ∀(W;  h : W → H;  r : h ; a → h ; b;  κ : h ◃ g ≡ r ▹ p)
```
In words: *every arrow g of B between two images has a chosen arrow over it, and every arrow over g is the chosen one.* In e, the cell d is h ◃ d. It lies over h ◃ g and r lies over r ▹ p, so κ, a variable of the source, is the cell that e lies over. The cell o_e : e ▹ p ≡ κ is moved along h ◃ o_d. For an object B this uses only (h ◃ d) ▹ p ≡ h ◃ (d ▹ p), a coherence. For B = ⋆ the same cell says that transport commutes with base change along h. That is derived, by (unit) for the last structure T E of §7, and is no rule. So the arrows of X over g are one object with one point, up to ≡, and the map [⟦D¹⟧, X] → H that sends r to its image is invertible. The data d, e with their cells are a property (`notes/structures-over-a-base.md` §2, read).

The full sub-object is an initial model. (img) says what its objects are, and (fill) says when a map is an equivalence. Both are operation symbols (§10).
```
Img(g) := μ( X full over L;  j : G → X over g )          for g : G → L                                            so Img(g) → L is fully faithful
Q        := μ(X;  p : X → ℕ;  a : ⊤ → X;  m : (X, ⟦D¹⟧ ▸ X)),   X over ℕ, with a over 0, and m over suc after p of its first input          all cubes
[Q, X]   := ∀(q : W → ℕ,  e : Q ↓ W → X),       Cube(X) := Core([Q, X])                                        the cubes of X of all dimensions
S        := μ(X;  p : X → ℕ;  n, s : ℕ → X;  c : p ; n ≡ p ; s),   X over ℕ, with n and s over suc, c over 1             all spheres
Lifts(g) := ∀(y : W → H;  j : W → ℕ;  l : S ↓ W → G;  h : l ; g ≡ pr ; y)      for g : G → H                          a point of H with a sphere of lifts
Im(a)    := μ(M over H;  η : G → M over a;  t : pr₁ ≡ pr₂ : M ×_H M → M over H)      for a : G → H                    the points merely in the image
(img)     L, G : ⋆,  g₀ : G → Core(L),  i : Inv(G → G ×_{Core L} G)                                    ⟹   Inv(Core(j) : Core(G) → Core(Img(ι ∘ g₀)))
(fill)    X, Y : ⋆,  f : X → Y,  i : Inv(Im(gap(Cube(f))) → Lifts(Cube(f)))                            ⟹   Inv(f)
          where gap(g) : G × ℕ → Lifts(g) sends (x, j) to g x with the constant sphere at x
```
The premise i says that g₀ is monic. So G is a groupoid, since Core(L) is one, ι : Core(G) → G is invertible, and *derived* Inv(G → Core(Img(ι ∘ g₀))). The rule is stated at Core(j), for the map j : G → Img(ι ∘ g₀), because this map is formed without knowing that G is a groupoid (ch. 6 §6.8). In words: a full image has no objects besides the given ones, and a map f : X → Y is an equivalence if every cube of Y, given with a sphere of lifts to X, merely has a lift that fills the sphere. The spheres are S₀ = ∅ and S_{j+1}, the suspension of S_j by cells of type ≡, so S_j is the sphere of dimension j − 1. At j = 0 the premise says that every cube merely has a lift. At j = 1 it says that any two lifts, with a cell of type ≡ between their images, are merely joined by a cell over that one. No lift is chosen. *Notation:* an entry over suc raises the index in ℕ by one, and an entry over 1 keeps it. S ↓ W is the pullback S ×_ℕ W along j, and pr : S ↓ W → W is its projection. So h says that the sphere l lies over the point y. The cubes of all dimensions are one groupoid: Cube(X) is the sum over k of the groupoids of maps Q_k → X, since every arrow of [Q, X] lies over an identification in ℕ. From (fill) one has at once **(cubes)**, that f is an equivalence if it is one on cubes, and Whitehead's theorem for groupoids. Together these two give back (fill) (§11). The cubes are Q₀ = ⊤ and Q_{k+1} = Q_k ⊗ ⟦D¹⟧. ℕ is a groupoid, so Q ↓ W is the pullback Q ×_ℕ W. *Why cubes:* they have no side, since Q_k ⊗ ⟦D¹⟧ ≃ ⟦D¹⟧ ⊗ Q_k for all k at once, by associativity. The same statement about disks, (cells), is equivalent to (cubes) and derived at either side (§11). *Derived:* (cubes) (§11), (E′) from (cubes), by induction on the dimension of the cubes, and from it (gen), Inv(Img(ι_B) → B). (full), for X → L fully faithful and G monic, a map k : G → Core(X) over Core(L) is invertible iff h : Img(g) → X is. So Img and Core are inverse equivalences between monic families of objects and fully faithful maps. A property of objects is given by its **locus**, a monic family: for a cell c, G := Core(L) ×_{C_k Z} C_{k−1}Z; for a map m between objects that depend on the point, the universal X over Core(L) with inverse data on both sides (ch. 6 §6.8).

Derived (ch. 6 §6.8): (E′), f fully faithful with s : Core(B) → P and f s ≡ ι gives Inv(f); (FULL-uni), maps into Img(g) from maps whose restriction to the core factors through G, from (E′); (FULL-lift), from d; (FULL-pr) over Core(W), from (CORE-uni) and (img); (INV-pt) over the core, a pseudo cell α with α ∘ ι_W invertible is invertible, from (E′). Wanted results: for (img), an object of a full sub-object has the property (an arrow mapped into Inv(Y) gets inverse data over the core); for (gen), (FULL-uni) and (CORE-uni) for a general W.

### Terms of ⋆, and universes

Over the entries of a signature a term of ⋆ has one of two forms:
```
t ; G : (S⃗ ▸ ⋆^v)            t : (S⃗ ▸ N) a term,  N and G : Fib^v(N) over Γ, or G := El of a carrier over ⋆^v
U(Ψ) : (Core(Z) ▸ ⋆)          Ψ a first or last signature in the objects over Core(Z), as below
```
An object over Γ is the first form at N := ⊤. In the second form **Ψ is a signature in the objects over Core(Z):** the grammar of §6, read with objects over Core(Z) for objects, and with Core(Z) for ⊤.
- *Places.* A place holds an object with its map to Core(Z): K × Core(Z) for K over Γ, the total object of a term of ⋆ over Core(Z), or a carrier of Ψ.
- *Sources.* A source is a fibre product of these over Core(Z), possibly followed by a disk, or an expression of §6 formed over Core(Z) in this sense. An object S over Γ with a map w : S → Core(Z) over Γ (so Z is over Γ) is the fixed object (S, w) over Core(Z) and is a place too (S177). "Full" is read in the same way, with X ×_{Core(Z)} X for X × X.
- *Entries.* Every operation is a map over Core(Z): it is declared over the projection of its source, or over a map w : S → Core(Z) over Γ from its source S (then Z is over Γ). Every map into the groupoid Core(Z) is a projection up to ≡, so this is the projection of S read as the object (S, w) over Core(Z), with fibre over z the w-fibre of z. It is fixed, since no morphism moves w (S177). Every cell lies over the identity of that projection, or over a cell w between maps into Core(Z) that the entries before it give, like the κ of "full". It is written with the cell o that says that the lower end lies over the projection, or over a map into Core(Z) over Γ as above: the cell lies over w moved along o. Core(Z) is a groupoid, so this is a cell of Ψ_z too.

Core(Z) does not occur in Ψ in any other way than as this base and as the source of the terms t in its leaves. So Ψ is a signature Ψ_z at each point z, and U(Ψ) is the family z ↦ U(Ψ_z). In particular *no entry compares the projection W → Core(Z) with another map.* This is for a Z that mentions a carrier. (If Z is over Γ, Core(Z) is also a fixed object K, which no morphism moves, and a cell between maps W → K is an entry like any other.) With an earlier c : ⊤ → Core(X) for a carrier X, the last structure (W over Core(X) by p; r : p ≡ ! ; c) would be the point c of Core(X). A morphism h does not preserve this family, since h can identify c with other points, and allowing it would give ⊤ ≡ Core(2) (`notes/structures-over-a-base.md` §4a). A map into a groupoid is a fibration without further data, so U(Ψ) → Core(Z) is a family. The carrier of a first Ψ may lie over ⋆ too. A universe for each point of Core(Z) is of this kind. *Reason for the condition:* a morphism preserves El, and so everything built from it, but not X. If "constantly X" were allowed as a value, a first structure need not exist. Core is there because El may stand in a contravariant place of Ψ. Two terms in the second form are the Hom of §6 at C := ⋆ and the total object, for F and G terms of ⋆ over Core(Z), with W a carrier over Core(Z):
```
Hom_⋆(F, G) := ∀(W;  r : F → G)                      ∫_F G := ∀(W;  a : W → F over Core(Z);  b : ⊤ → a ; G)
```
This is for F and G at ⋆⁺. At ⋆⁻ the cells r and b are written in the other direction, r : G → F and b : a ; G → ⊤.
In examples, a value written (a, b) ↦ E at a point is notation for the term of the second form that the elaborator writes. The checker reads only that term.
A **universe** is a first full part of ⋆ with chosen entries, for example
```
U := μ( X full over ⋆;   nat : ⊤ → X  over ℕ;
                         fun : Core(X × X) → X  over (a, b) ↦ Hom_⋆(El_a, El_b);
                         sum : Core{a : X, c : El_a → X} → X  over (a, c) ↦ ∫(c ; El) )
```
Its points stand for objects and its arrows are the maps between them. No rule speaks about universes, and there are no levels: a universe that contains U has the same list with the entries u : ⊤ → X over U and up : U → X over El. That U has no other objects than its entries give is (unit).

*Status:* argument level, read. The proofs are in `notes/structures-over-the-sort.md`, soundness over a varying Γ and canonicity (relative to S107) in `notes/structures-over-the-sort-canonicity.md`, and the present form of the rules in `notes/structures-over-a-base.md`.

## 9. h-levels (ch. 9 §9.1)

P_m(C) := lim_{(∂Dᵐ)°}(const C) carries the universal parallel pair of level-(m−1) cells into C, with P₁(C) = C × C and P₀(C) := ⊤. With C_jC := [⟦Dʲ⟧, C] and m := max(n, 0), let
```
δ_n : C_mC → P_{n+2}(C),     x ↦ (1_x, 1_x)  (n ≥ 0),     x ↦ (x, x)  (n = −1),     the map to ⊤  (n = −2)
```
**C is `trunc n`** when δ_n is invertible: every parallel pair of cells of level n + 1 is a pair of equal identities. Its datum, which is also what `X : ⋆^{≤n}` adds to a first signature, is
```
s_C : P_{n+2}(C) → C_mC,     ε_C : δ_n ∘ s_C ≡ 1          and at n = −2, where C_mC = C, instead of ε_C:   s_C ∘ ! ≡ 1_C
```
For n ≥ −1 one equation is enough, since δ_n has a retraction, and a map with a retraction is invertible as soon as it has a section. Any two sections of it are joined, so the datum is a property. No rule concludes `trunc n`: to show it is to give the datum. The usual cases are derived (§11).

*In a signature* (§6):
- `⋆^{≤n}` on a sort, in a first Δ only: the entries s_X, ε_X above. For a sort X : `grpd_1` over a groupoid B, *n-truncated over B* is the datum that the (n+2)-fold iterated diagonal of X → B is invertible: a section of it, and at n = −2 an inverse. Its source is a limit of X (`notes/wanted-rows-second-batch.md` §3).

## 10. Operation symbols, opaque definitions and the trusted base (ch. 1 §1.6)

An operation symbol h has an arity context Γ_h, a type A_h and a decidable validity test. Its rule is (op). These are all of them: (prod) (§6), (img) and (fill) (§8), and the opaque definitions below.

A user cannot add an assumption to the signature. Assumptions are context variables. A user can add an **opaque definition**: a constant, possibly with parameters, whose type is checked once and whose body no rule can see. It is an operation symbol o. All that a rule can read about it is its arity Δ_o and its type B_o, which may mention earlier opaque definitions. A new body of the same type leaves every use of o valid. The body may not be a single variable: contraction (§4) looks at whether an end of a cell is a variable, so with such a body a use of o could contract differently after o is replaced by its body. Data about o, such as its invertibility or an object datum, are exported as further opaque definitions.

**The kernel chooses no cells.** A cone is given as a context, so its boundaries are terms that the user or the elaborator writes, and the kernel checks their types. For a diagram given by a finite context Θ, the elaborator writes the cone by the algorithm of ch. 5 §5.4. The choices in it are its own convention. The surface relies on that convention, and no rule of the kernel does.

**The trusted base** is a checker for the rules of §§1–9 and for opaque definitions. No rule calls a further program. The type of a morphism (§6) is written by recursion on the length of the signature, and it does not look inside the terms there.

Coherence insertion, tactics and every other producer of kernel terms are untrusted, and the checker checks what they output.

**What is implemented.** *Rocq* is `rocq/Kernel/`. It has every rule of §§1–10 in one table, in the form given here, since 2026-12-28. For this table it is proved that substitution, presupposition and unfolding of opaque definitions hold, that types are unique, that every rule gives a type, and that checking is decidable. No theorem about models is proved. `notes/rocq-kernel-against-sheet.md` says where each rule is, what differs from the wording, and what was checked at examples. *Native* is `checker/`, which is not proved. It has the coherence rule and (con) at (≡) as here. For the other rules it has slices or earlier forms (ledger S94):

| Rules | Native |
|---|---|
| §§1–2: syntax, (coh) | yes |
| §4: (coh) over ⊢ct, (con) at (≡), (eqv) | yes |
| §5: multimaps, coherences over planar trees | cells in every gap |
| §6: signatures, (form), (lift), (con) at (lift) and (mor) | first slices |
| §6: (prod) | at no factors and at two |
| §6: coinductive objects, inputs beside the carrier | no |
| §6: object data `grpd_k` | for an object that is a variable, by an entry `Grpd(C, k)`: the datum Inv(ev_k) as terms, at every k ≥ 1. Use at k ≥ 2 is derived for cells of level k between maps with one input, at the last gap (`notes/checker-grpd-k.md`) |
| §7: Fib(X), and descent | yes, as (lift) into a carrier over ⋆ |
| §8: carriers over ⋆, terms U(Ψ) of ⋆, Core, universes | yes |
| §8: "full" as two entries | yes, over an object and over ⋆ |
| §8: Img; (img) and (fill) | yes |
| §9: `trunc n` | n ≤ 1: the datum (s, ε), a declared one or one it builds (T-cum, T-lim) or finds among registered terms |
| §10: opaque definitions | yes |

The native checker accepts nothing beyond the kernel: its formers are notation for kernel terms, and what it does not build yet is refused (`checker/README.md`, open issue S94).

## 11. Derived rules and definitions (not part of the kernel)

Nothing in this section is a rule that the checker implements. Each rule stands for a term built from the rules above, which the elaborator writes out and the checker checks like any other. They are listed because users and other derivations refer to them by name.

### Invertible cells

**Closure.** From the rules of §4:
```
(ind)       c : a ≡_B b,   A a type of cells or a multimap type over y : B, c : a ≡ y,   d : A[a, refl_a]
            ⟹  ind(A; d; b, c) : A[b, c],   comp(A; d) : ind(A; d; a, refl_a) ≡ d.   These are (con) and (con-β) at (≡)
(ind-Φ)     (ind) with later entries Φ that mention y and c, by moving Φ to the point first.  Its value at the point is ≡ to d, by a cell that moves Φ
(coh′)      Δ contracts along a set C of cells to Γ₀ by κ,   p : A[κ] over Γ₀   ⟹   a term of A over Δ that is ≡ p at κ.   (con) once for each cell of C
(DES)       Inv(t) holds iff t has inverse data (s, s′, l, r).  Inverse data, and Inv(t), are properties
(DES-inv)   c : a ≡ b  ⟹  c⁻¹ : b ≡ a,   |c⁻¹| ; |c| ≡ 1,   |c| ; |c⁻¹| ≡ 1.   An inverse that was given is ≡ to the derived one
(COMP)      t, u invertible  ⟹  t ; u invertible
(INV-fac)   g = x₁ ⊗ … ⊗ xₙ a Gray generator, some xᵢ of hom-dimension ≥ 1 invertible        ⟹  g invertible
(INV-obj)   g = x₁ ⊗ … ⊗ xₙ a Gray generator, all xᵢ of hom-dimension 0 and all invertible    ⟹  g invertible
(OP-inv)    a coherence of the operation case is invertible if its top generators are
(S-conj)    t ≡ t′, t invertible  ⟹  t′ invertible
(CYL-ind)   (ind) for a cylinder over a telescope in place of one entry
```
**Pseudo cells.** t is pseudo iff y ⊗ t is invertible for every y of positive hom-dimension composed before t. This uses (tensor) (§11). An invertible t with hd(t) ≥ 1 is pseudo. A coherence of the operation case is pseudo if each of its top generators is invertible or has a pseudo factor of hom-dimension ≥ 1.

**Gaps.** For t : (A, W ▸ Z), let sq(t; a, b) be the square t ∘ (a, b), for a : (X, ⟦D¹⟧ ▸ A) and b : (⟦D¹⟧, Y ▸ W). In (cut), t has mix(P|Q).
```
(cut)       every cut into L, P, Q or R has the gap condition for the enlarged blocks
(MIX-intro) sq(t; a, b) invertible for generic X, Y, a, b                     ⟹  mix(A|W) for t : (A, W ▸ Z)
(source)    a grpd_1 datum for every input of P                               ⟹  mix(P|Q)
```
In (MIX-intro) X, Y, a and b are fresh variables, so t, A, W and Z do not mention them.

**Groupoid data.** Let C have the `grpd_k` datum. Then every cell into C of level ≥ k is invertible, at a shape input in any gap. This is use_k. The datum is introduced by a substitution at the universal level-k cell of C:
```
(GRPD-intro)     Γ, X : ⋆, α a generic level-k cell of 𝒦(X, C) ⊢ α invertible   ⟹   the grpd_k datum of C, at α := ev_k
(GRPD-intro-rel) Γ, X : ⋆, α a generic level-k cell of 𝒦(X, S), β : fp ≅ gp, γ : α ▹ p ≅ β ⊢ inverse data for α
                 ⟹  the relative grpd_k datum of p : S → T     (S, T, p not mentioning X, α, β, γ)
```
If p : S → T has a relative `grpd_k` datum, a cell t into S of level ≥ k is invertible as soon as t ▹ p is.

### The groupoid core (ch. 6 §6.9)

Core(Y) is the last structure of §8, exported as an opaque definition (§10). It satisfies:
```
(CORE-uni)    h : W → Y,   Γ, X : ⋆, α a generic 1-cell of 𝒦(X, W) ⊢ (h ∘ α) invertible   ⟹  ⟨h⟩ : W → Core(Y),   ε_h : ι ∘ ⟨h⟩ ≅ h
(CORE-cons)   f, g : V → Core(Y),   e : ι ∘ f ≅ ι ∘ g                              ⟹  ē : f ≅ g,   ē ▹ ι ≅ e
(CORE-η)      f : V → Core(Y)                                                      ⟹  η_f : ⟨ι ∘ f⟩ ≅ f
```
So every map W → Y that sends the arrows of W to invertible cells factors through Core(Y), essentially uniquely. For W a groupoid this is the definition. For a general W it uses (gen).

### Transport and fibrations (from the telescope of §7)

Derived as terms from the entries of Fib(X), limits and (coh), at argument level. (DJ-cocart_L) also uses (lift→). The proofs are read (`notes/descent-from-algebras.md` §2, with `notes/fib-two-forms-agree.md` for the present form of Fib(X); `notes/reviews/descent-from-algebras-check-2026-12-23.md`, `…-second-reading-2026-12-23.md`). In (tr), ĉ : B → [⟦D¹⟧, X] is the map that names the cell c. In (tr-lift), s : W → c₀*E and s′ : W → c₁*E are maps, for any W, and h is a cell between their maps to B.
```
(tr)            c : c₀ ⇒ c₁ : B → X,  F : Fib(X)   ⟹   tr_c := α ∘ ⟨pr_E, ĉ ∘ pr_B⟩ : c₀*E → c₁*E over B, and its lift λ_c := ⟨pr_E, ĉ ∘ pr_B⟩ ◃ ℓ
(tr-lift)       a cell u from s to s′ over h ∘ c   ⟹   v : tr_c ∘ s ⇒ s′ over h with v ∘ λ_c ≅ u, unique at every level
(tr-cc)         two lifts of one cell are joined by an invertible cell
(base-change)   f : Y → X,  F : Fib(X)   ⟹   f*F : Fib(Y), with α_f := ⟨cod, α ∘ T_f⟩ and ℓ_f := ⟨the arrow of Y, T_f ◃ ℓ, from c⟩, and f*E → E a map of fibrations over f
(DJ-cocart_L)   q : Y → X   ⟹   cod : T Y → X is a fibration (the free one); at q := a : ⊤ → C it is a ↓ C → C
(DJ-sec_L)      q : Y → X,  F : Fib(X),  g : Y → E over q   ⟹   α ∘ T(g) : T Y → E, a map of fibrations over X with α ∘ T(g) ∘ η ≅ g
(DJ-uni_L)      every map of fibrations h : T Y → E over X is joined to α ∘ T(h ∘ η) by an invertible cell over X
```
- **Cocartesian arrows** (`notes/reviews/fib-by-a-cocartesian-arrow-check-2026-12-23.md` §3). They restrict along maps U → T. Invertible cells are cocartesian. If a is cocartesian, a′ is iff the composite a ; a′ is. An arrow of f*E is cocartesian over Y if its part in E is over X. If a is cocartesian for p and a ▹ p is for q, then a is for q ∘ p. The condition j for base change and for composites follows from these at once.

In (DJ-sec_L), η : Y → T Y sends y to (y, 1), and α ∘ T(g) sends (y, f) to α(g y, f). The two (DJ) rules together say that restriction along η is an equivalence from the object Fib(T Y, E) of maps of fibrations to the object of maps Y → E over q, also with a parameter W on the left. At q := a : ⊤ → X the latter are the points of E over a. It is false for maps over X that need not preserve lifts. The cartesian form is the same with X ↓ q. The proof is in `notes/fibrations-from-cells.md` §5 (read), and that of composites of fibrations in §3 there.

### Descent as operations (from §7)

**(effective)** says which object descent (§7) gives. *Derived* from (lift) into ⋆ and (universal): the canonical map from the glued object G_∼(t) to the total object of [σ] is invertible, and t is h up to the cells at the pieces (`notes/structures-over-a-base.md` §7, read). It is read at the type ∼ ∈ {→, ≡} of the gluing cell, and at either side w. The text below is for the side ◁. For ▷, read I ⊗ A for A ⊗ I and fibrations at ▷ throughout. The two bases are these. At ∼ = ≡, S := B ⊔_A C is the pseudo pushout (§6) of j : A → B and k : A → C. At ∼ = →, S := A ⊗ I is the Gray cylinder, I := ⟦D¹⟧, with ends ι₀, ι₁ : A → S, defined as its universal multimap at the points 0 and 1 of I, and generating cell c : ι₀ ⇒ ι₁. The general lax pushout B ⊔^→_A C is the pseudo pushout of B ⊔ C ← A ⊔ A → A ⊗ I, so the cylinder is the only base needed at →.

The input is a fibration over each piece and a map h over A between their restrictions to the overlap. A map over A comes with its cell h ; p₁ ≡ p₀. The glued object G_∼(h) → S is a pseudo pushout of the total objects:

| ∼ | S | given | G_∼(h) |
|---|---|---|---|
| ≡ | B ⊔_A C | F_B : Fib(B), F_C : Fib(C), h : j*E_B → k*E_C over A **with Inv(h)** | E_B ⊔_{j*E_B} E_C, along h |
| → | A ⊗ I | F₀, F₁ : Fib(A), **any** h : E₀ → E₁ over A | (A ⊗ I) ×_A E₀ ⊔_{E₀} E₁, along h at the end 1 |
```
(effective)   arity:  ∼ ∈ {→, ≡},  w ∈ {◁, ▷},  S, the fibrations at the side w, and h as in the row ∼
              type:   a fibration structure on G_∼(h) → S;
                      Inv of the maps from the given total objects into the restrictions of G_∼(h)  (E_B → ι_B*G_∼(h), and so on), written below
```
**The maps in the type, as terms** (`notes/descent-comparison-form.md` §1a; `notes/decidability-new-kernel.md` §4.5, P12). The type is a definite expression. f ; g is f first here. For F : Fib(S) and ι : A → S, ι*E := ∀(e : W → E, x : W → A, i : e ; p ≡ x ; ι), with projections e_ι, x_ι, i_ι; at the ends write e_k, x_k, i_k and E_k.
- *The ends.* With q : G_∼(h) → S the structure map, and at → m₀ : E₀ → G_→(h) the leg (A ⊗ I) ×_A E₀ → G_→(h) at the end 0 and i₁ : E₁ → G_→(h) the other leg, the maps are ⟨m₀, p₀, β₀⟩ : E₀ → ι₀*G_→(h) and ⟨i₁, p₁, β₁⟩ : E₁ → ι₁*G_→(h), with β_k the cells of q at m₀ and i₁. At → they are written out as
```
r    : A ⊗ I → A                                   the projection, with u_k : ι_k ; r ≡ 1_A
D    := ∀(z : W → A ⊗ I,  e : W → E₀,  i : z ; r ≡ e ; p₀)                  the object (A ⊗ I) ×_A E₀
s_k  := ⟨p₀ ; ι_k,  1,  p₀ ◃ u_k⟩ : E₀ → D          k = 0, 1, the last cell moved by a coherence
G_→(h) := μ(X;  d : D → X,  i₁ : E₁ → X,  g : s₁ ; d ≡ h ; i₁)
q    := [z,  p₁ ; ι₁,  g_q] : G_→(h) → S,           g_q : s₁ ; z ≡ p₀ ; ι₁ ≡ h ; p₁ ; ι₁, by the cell of h over A
m₀   := s₀ ; d
β₀   : m₀ ; q ≡ s₀ ; z ≡ p₀ ; ι₀                    the cell of q at d, then the cell of s₀ at z
β₁   : i₁ ; q ≡ p₁ ; ι₁                             the cell of q at i₁
```
  At ≡, q is the lift of p_B ; ι_B and p_C ; ι_C with the cell of S and that of h, and the maps are the same with the two legs of the pushout, with β the cell of q at each leg.

The cylinder is on the side of the fibrations: A ⊗ ⟦D¹⟧ at ◁, as for the lax naturality cells of §2, and ⟦D¹⟧ ⊗ A at ▷.

```
(universal)    ∼ ∈ {→, ≡},  v ∈ {+, −},  F : Fib^v(S) for a base S of type ∼,  t the transport along its cell   ⟹   Inv( G_∼(t) → E )
(C2)           h : E₀ → E₁ over A, fibrations of one variance     ⟹   Inv( L(h) → G_→(h) ),     so Inv( L(t) → E )
(glue-tr)      E₀, E₁, h as in the row →   ⟹   the arrows e → h(e) of G_→(h) are lifts, so h ≅ tr_c
(effective⁻)   (effective) for cartesian families: the same arity with Fib^− and h in the other direction          ⟹   the same type
```
**(universal)** says that a family is glued from its restrictions. At ≡ it follows from last structures with an entry of source N ×_P X, for a fibration N → P, which is (ext) below (`notes/universality-from-last-structures.md`, read). The map is rec(e_B, e_C, the lift cell of the pullback), with t := ⟨the point of E, the point of A, i ; (x ◃ c)⟩, over S by i_B and i_C. At → it follows from the same source and (lift→) below. Neither uses (effective) (`notes/descent-is-effectivity.md` §2, read). **(glue-tr)** follows by comparing the two descriptions of maps out of G_→(h), as a pushout and by (universal) (`notes/descent-one-rule.md` §2, read). The arrows are the cell m₀ → h ; i₁ given by E₀ ⊗ I → (A ⊗ I) ×_A E₀ followed by the leg, and "lift" is that of §7. At ≡ the cell of the pushout says it. **(C2)** describes maps out of a glued object by arrows e → h(e). Here
```
L(h) := μ( X;  i₁ : E₁ → X,  m : (E₀, I ▸ X),  m|₁ ≡ h ; i₁,  and Inv of the square of m at the universal vertical arrow of E₀ )
```
is E₀ ⊗ I with its vertical squares inverted, glued to E₁ along h: the arrows are natural in vertical arrows up to ≡ and lax along A. It uses (effective) (§7 there, read). **(effective⁻)** is §5 there. At v = − all cells between maps are reversed, and the pushout is glued at the end 0.

*The canonical map L(t) → E.* Put ĉ := |i₀| ; (x₀ ◃ c), τ := ⟨e₀, x₀ ; ι₁, ĉ⟩ : E₀ → T E, the transport t := ⟨τ ; α, x₀, (τ ◃ o) moved⟩ : E₀ → E₁, and its lift λ := (τ ◃ ℓ) moved : e₀ → t ; e₁, which lies over ĉ by λ_S := (τ ◃ c_F) moved. Let V := [I, E₀] ×_{[I, A]} A be the vertical arrows of E₀, with vert : s → s′ between maps V → E₀, and sq the interchange cell of vert and λ. The map is
  ```
  can  :=  rec( X := E over S by p;  i₁ := e₁;  m := λ read as (E₀, I ▸ E) by (shape), over S by λ_S;
                the cell at the end 1 := the restriction cell of (shape);  the inverse of the square := N_F(sq) )
  ```
  and the type is Inv(can). N_F(sq) is the inverse data of sq written from j by Lemma N (`notes/reviews/descent-proof-with-lifts-check-2026-12-23.md` §2): sq is a naturality cell of ℓ at strong arrows of T E, and the four steps of `descent-comparison-form.md` §1a give s, s′, l and r as the inverse in j applied, after `move`, at fixed points, moved. It is a fixed term of F, written once in that note; no entry Inv(sq) is needed.

Derived at argument level and read: (DESC) is (effective), with ζ from (glue-tr) at →; (DESC-maps) is the Theorem of `notes/what-could-still-go.md` §2 at ∼ = ≡ and of `notes/descent-comparison-form.md` §3 at ∼ = →, with §4 of `notes/descent-is-effectivity.md` in place of the uses of v = − there, and with P(h) read for L(h) throughout (Proposition 9, step 1, of §7 there: P(∅ → ⊤) = ⊤, P(∅ → A) = A, P(t) by (universal), and P(1) = q^*F₀ by definition), with Corollary 1 there for a general span (readings: `notes/reviews/descent-comparison-form-check-2026-12-23.md`, `notes/reviews/descent-comparison-form-directed-check-2026-12-23.md`). At v = − both come from (effective⁻) in the same way, so no cartesian case is assumed. For ∼ ∈ {→, ≡}, S_∼ := B ⊔^∼_A C glues B and C along one cell c : ι_B ∘ j ⇒ ι_C ∘ k of type ∼: the pseudo pushout at ≡ and the lax pushout at →.
```
(DESC)   arity:  ∼ ∈ {→, ≡},  v ∈ {+, −},  A, B, C : ⋆,  j : A → B,  k : A → C,  F_B : Fib^v(B),  F_C : Fib^v(C),
                 v = + :   e : j*E_B → k*E_C,  s_e : k*p_C ∘ e ≡ j*p_B        (e any map over A)
                 v = − :   e : k*E_C → j*E_B,  s_e : j*p_B ∘ e ≡ k*p_C
                 and, if ∼ is ≡, Inv(e)
         type:   glue : Fib^v(S_∼);
                 γ_B : ι_B* glue → F_B,  γ_C : ι_C* glue → F_C,  maps of fibrations, each with Inv;
                 v = + :   ζ : k*γ_C ∘ tr_c ≡ e ∘ j*γ_B,              tr_c the transport of glue along c, restricted to A
                 v = − :   ζ : j*γ_B ∘ tr_c ≡ e ∘ k*γ_C
```
For fibrations G, G′ over Y and an object W, the **map objects** are limits (§6), with the parameter on the left:
```
Map_Y(G, G′)  :=  ∀( m : (W, E ▸ E′),   s : m ; p′ ≡ pr ; p )                                   maps over Y
Fib(G, G′)    :=  ∀( m : (W, E ▸ E′),   s : m ; p′ ≡ pr ; p,   c′ : α′ ∘ Tm ≡ m ∘ (W ⊗ α),   r : |c′| ≡ c_m )
```
with Tm := (m, pr) : W ⊗ T E → T E′ and c_m : α′ ∘ Tm → m ∘ (W ⊗ α), the cell that j′ gives, after `move`, from the point ((W ⊗ ℓ) ▹ m, k, r), as for a map of fibrations (§7). The entries c′, r are Inv(c_m) as ≡-entries, so Fib(G, G′) → Map_Y(G, G′) is monic. A W-point of Fib(G, G′) is a map of fibrations at W = ⊤ and a k-cell between such maps at W = ⟦Dᵏ⟧.
```
(DESC-maps)  arity:  ∼, v, A, B, C, j, k as in (DESC),  F, F′ : Fib^v(S_∼)
             type:   Inv( Fib(F, F′)  →  Fib(F_B, F′_B) ×_P Fib(F_C, F′_C) ),      with F_B := ι_B*F and so on
                     v = + :   P := Map_A(j*E_B, k*E′_C),   legs h_B ↦ tr_c(F′) ∘ j*h_B  and  h_C ↦ k*h_C ∘ tr_c(F)
                     v = − :   P := Map_A(k*E_C, j*E′_B),   legs h_C ↦ tr_c(F′) ∘ k*h_C  and  h_B ↦ j*h_B ∘ tr_c(F)
```
It holds for **any** two fibrations over S_∼, not only glued ones (`notes/reviews/homs-of-glued-objects-check-2026-12-23.md`, H1). P is all maps over A, not Fib: at ∼ = → the transports are arbitrary maps, and at ∼ = ≡ the pullback over the monic Fib ⊂ Map is the same. Inv of a map of objects contains uniqueness in every dimension, so no boundary is prescribed and no index k occurs. It is equivalent to levels k ≥ 1 for maps and k-cells, by W := ⟦Dᵏ⟧ one way and by the vertical cotensor V_W(F′) the other (`notes/reviews/descent-maps-finite-form-check-2026-12-23.md`).

### Derived again with descent (read)

Proved from (DESC), (DESC-maps) (above, so from (effective)), the telescope of §7 and first structures (§6), at argument level, and read (`notes/reviews/lost-results-triage-check-first-half-2026-12-23.md`, `notes/reviews/lost-results-triage-check-2026-12-23.md`; the table is `notes/lost-results-triage.md` §2).
- **Transport:** (tr-comp), (tr-ps), (tr-nat) in the base and along a change of base object, (tr-map) for maps and k-cells, tr on cells between cells, at both variances (`notes/lost-results-triage.md` §5).
- **Gluing over a finite colimit:** a fibration over colim_Γ[γ], for a finite labelled index Γ, is given by its restrictions to the pieces and maps between them, by (DESC) at most twice for each variable of Γ (`notes/descent-finite-colimits.md`).
- **The Grothendieck construction:** families over an object glued from a graph (`notes/descent-and-what-it-gives.md` §3), and the arrows of ⟦D¹⟧, exactly one from 0 to 1.
- **Homs of a suspension:** the transpose Y → Hom_{ΣY}(s, t) of the generating cell is invertible (`notes/descent-and-what-it-gives.md` §4.4). ΩS¹ ≃ ℤ (§4.1 there).
- **Coproducts:** disjoint, and stable under pullback along any X → A ⊔ B, (U-⊔) (§§4.6, 4.11 there).
- **Universality** when every index cell is labelled, in every dimension (§5 there; `notes/universality-new-kernel.md` §1). With unlabelled cells the comparison is a localisation, (U-lax): the total object of a glued family is the lax colimit of the pieces with the mixed cells inverted (`notes/universality-new-kernel.md` §5; its inputs are (C2) (above) and the collage lemma, which is (universal) at → (above)).
- **h-levels:** (T-init) for initial models with operations K × ∏ⱼ [Aⱼ, X], K a `trunc n` groupoid, and for ℤ (§4.7 there); (O-pd) (§4.5 there); (O-init-g) and (O-colim), at every k (`notes/lost-results-still-wanted.md` §1); (T-graph), the free category on a graph of sets is `trunc 1` (`notes/descent-and-what-it-gives.md` §§4.5, 4.8); (T-hom-pt) over the core (`notes/wanted-rows-derivations.md` §4); (EQ-pt) and (INV-pt) over the core (`notes/wanted-results.md` §2).
- **Families:** (DESC-tr), families of n-categories over a groupoid X are the families over ‖X‖_{n+1}: Theorem 4 of `notes/wanted-rows-second-batch.md` §5.1. Gluing keeps families n-truncated (`notes/truncated-families-glue.md`).
- **Colimits of fibrations over one base, fibre by fibre:** Proposition B (finite labelled diagrams), B′ (localisation, (LOC-fib)) and the pointwise Kan extension of families (`notes/lost-results-still-wanted.md` §2; read in `notes/reviews/colimits-fibre-by-fibre-check-2026-12-23.md`, with precisions C-1 to C-6).
- **Gaps:** Lemma A1 at every position and the source clause with the groupoid on the right (`notes/groupoid-on-the-right.md`).

### Not on the sheet, and not needed by a wanted result (S108, closed)

No rule or derivation may use these.
- **Not wanted:** tests at a generic point ⊤ → W ((GLB), (EQ-pt), (INV-pt), Lemma GM, Theorem C); Lemmas D⁺, D⁻. Over the core, (EQ-pt) is (E′), and (INV-pt) follows from it (§8).
- **Not needed by the first list of wanted results:** the graded target clause of `mix`, and use_k at a gap that is not the last for k ≥ 2 (a derivation of the second, unread: `notes/groupoid-on-the-right.md` §9). One result of the literature list uses the second, that C/A is an n-category when C is (`notes/wanted-results-literature-compared.md` §2.2).

### First and last structures (ch. 9 §9.3, `notes/ad-hoc-primitives.md` §2.3)

- **Over ⋆.** Derived: a first structure over a list (k : B; W : ⋆; v : W → D_k), as a named former; Img(F) for a family F; that any two maps U → V over ⋆ from a universe to a full part of ⋆ are joined; and that a family over any S with its fibres in a full X over Core(S) is classified by one map S → X (`notes/structures-over-the-sort.md`, `notes/structures-over-a-base.md` §4).
- **Uniqueness.** Any two morphisms υ → σ (first) or σ → υ (last) are joined by a cell of type ≡, and so on at every level. Both are joined to the lift by (unit), at the carriers by k_X(h) := refl⦃h⦄ : [τ]_X ≡ h_X. At another entry e, [τ]_e⦃h⦄ ≡ h_e, and [τ]_e⦃h⦄ is [τ]_e moved along the k(h) of the earlier entries, since this holds at h = [τ] by (unit-β). Two terms of any type C that are ≡ at h = [τ] are ≡ at every h, by (unit) at the type t ≡ t′. This gives the higher levels (`notes/morphisms-by-contraction.md` §9). So [υ ; f] ≡ f for a map f out of a first structure, and [f ; υ] ≡ f for a map f into a last one, where υ ; f and f ; υ are the structures that make f a morphism.
- **Cells and shapes as inputs** (`notes/conjectures/answered/free-arrow-proof-2026-12-23.md`; read in `notes/reviews/free-arrow-check-2026-12-23.md`). From (arrow), the residuals and ordinary first structures:
```
(shape)    α a k-cell between multimaps (X⃗, Y⃗ ▸ A), in the gap after X⃗,  k ≥ 0
                                               ⟹  [α] : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A),    [α]|_{Dᵏ} ≡ α,    and (unit), (unit-β) for f with κ : f|_{Dᵏ} ≡ α
(tensor)   Θ₁, …, Θₙ globular pasting contexts, n ≥ 1,
           Ξ with one entry e_a⃗ for each a⃗ = (a₁, …, aₙ), aᵢ an entry of Θᵢ
                                               ⟹  Inv( [a₁ ⊗ … ⊗ aₙ] : ⟦Ξ⟧ → ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θₙ⟧ )
```
  f|_{Dᵏ} is the restriction of f to the cells of Dᵏ. Its components at a cell are moved by one coherence along the components at its two ends. Here a₁ ⊗ … ⊗ aₙ is the total cell, of dimension Σ dim aᵢ, of the tree with the vertices a₁, …, aₙ, which have no inputs, under one vertex for the universal multimap (⟦Θ₁⟧, …, ⟦Θₙ⟧ ▸ ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θₙ⟧). It is a coherence of the operation case. Ξ is a finite list of cells as in *Diagrams as inputs* (§6), in an order by dimension, and SC checks that these cells are a structure of it. For Θ₁ = Θ₂ = D¹, Ξ is a square with a lax cell in it. So a multimap (X⃗, ⟦Θ₁⟧, …, ⟦Θₙ⟧, Y⃗ ▸ A) is the same as a Ξ-diagram in the multimaps (X⃗, –, Y⃗ ▸ A) (`notes/tensor-as-lift.md`). This is the form to use in proofs. *Proof idea:* ⟦Dʲ⁺¹⟧ is ⟦Dʲ⟧ ⊗ I with its two ends collapsed, so (shape) at j and (arrow) at j give (shape) at j + 1. The disks and I then give all pasting contexts by gluing.
  *The other side of I.* (arrow) is about a cell in the gap before I. For s, t : (X⃗, I, Y⃗ ▸ A) and c : s → t in the gap after I, (arrow) at j = 0 makes c a multimap M : (X⃗, I, I, Y⃗ ▸ A). Read again at the first I, M is an arrow between multimaps with the input I, in the gap before it, and (arrow) at j = 1 applies. So c is the same as c[0], c[1] and a cell c[i] : c[0] ; t[i] → s[i] ; c[1], the transposed square, and the same for higher cells (`notes/reviews/self-duality-new-rules-check-2026-12-23.md`, A2).
- **Entries from a pullback along a fibration** (`notes/extension-by-comma.md` §2; read in `notes/reviews/extension-by-comma-check-2026-12-23.md`). Let N → P be a cocartesian fibration, x : X → P, and t : N ↓ X → N ×_P X the transport, (a, b, r) ↦ (r_!(a), b). It is left adjoint to η : (a, b) ↦ (a, b, 1), with unit u : 1 → t ; η made of the lifts, and η ; t ≡ 1.
```
(ext)      e : (K⃗, N ↓ X, K⃗′ ▸ T),   Inv(u ▹ e)          ⟹   e₀ : (K⃗, N ×_P X, K⃗′ ▸ T),   t ; e₀ ≡ e,   and e₀ is unique
```
  So a last signature may have entries with the source N ×_P X. An operation e₀ stands for e with the entries of Inv(u ▹ e). A cell r₀ between such multimaps stands for a cell r between the composites with t, with the inverse of the interchange cell of u and r. For cartesian fibrations the same holds with X ↓ N and reversed cells, and for fibrations at the side ▷ with r in the gap before W.
- **Structures in multimaps** (`notes/morphisms-by-contraction.md` §7; with their comparison cells, `notes/reviews/kernel-assumptions-sections-1-2-check-2026-12-23.md` §2). Let Δ be first, unbased, with one carrier, every target X and every source over Γ. A structure σ of Δ in the multimaps (L, –, R ▸ A) gives [σ] : (L, U, R ▸ A), unique up to ≡: curry σ to a structure on L\A/R, lift and evaluate. This covers diagrams as inputs, and ⟦D⁰⟧ is the case of one point. Let Δ be a cone in which no source is an extension X.N. A structure on a list W₁, …, Wₙ gives [σ] : (W₁, …, Wₙ ▸ U), unique up to ≡: it is a structure on the tensor of the list.
- **Naturality of terms.** T(h) is defined as S(h) was in §6. Let c be a term over Γ, Δ and h : σ → τ.
```
(nat-c)       c : (S₁, …, Sₙ ▸ T)                ⟹  nat_c(h) : c[σ] ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; c[τ]
              c : a → b  or  a ≡ b               ⟹  nat_c(h) : (S⃗(1) ; c[σ])⟨h⟩ ≡ S⃗(h) ; c[τ]
```
  Each is p⟨h⟩ for p the unit cell of the type at h = 1_σ, made with T(1) ≡ 1 and S(1) ≡ 1, which are (nat-β).
- **Determination.** Two terms of a type C as in (nat) that are ≡ at h = 1_σ are ≡ at every h: this is (nat) at the type t ≡ t′. So p⟨h⟩ ≡ p ; T(h) for a multimap p, and h_d is up to a move the usual cell σ_d ; T(h) ≡ S⃗(h) ; τ_d. nat_d(h) ≡ h_d at an entry d, nat_c of a composite is the pasting of the parts, nat_c(f ; h) is the composite of nat_c(f) and nat_c(h), and T(h) is the lift [–] of the structure moved along h when T is μΔ′ or ∀Δ′ (`notes/morphisms-by-contraction.md` §3).
- **Composition of morphisms.** For f : σ → τ and g : τ → ρ, f ; g is a morphism, p⟨f ; g⟩ ≡ p⟨f⟩⟨g⟩ up to moves, S(f ; g) ≡ S(f) ; S(g), and f ; 1 ≡ f. These are proved together by induction on the entries of Δ, through determination over Δ^τ, and cell entries with composite ends need no further case (`notes/morphisms-by-contraction.md` §8, argument level, read).
- **Change of structure.** For h : σ → τ: [σ] ; h ≡ [τ] (first), h ; [τ] ≡ [σ] (last).
- **Limits.** π ∘ Λc ≡ c. If θ : π ∘ f ≡ π ∘ g, there is u(θ) : f ≡ g with π ∘ u(θ) ≡ θ. Λ(π ∘ f) ≡ f, and Λ is natural in W.
- **Terms over a variable structure.** Let Δ be first, W an object over Γ, T a `lim` expression, and c : W → T a term over Γ, Δ. Then c[η] ; T(rec_σ) ≡ c[σ] for each σ, and c[η] is the only map with this property. So μΔ is the limit of the carriers of all structures, natural along morphisms.
- **Cells of cones.** Let Δ be a cone, and u, u′ parallel (k−1)-cells of maps W → ∀Δ, k ≥ 1. A cell of type ≡ between two cones is a list of such cells, one for each entry, each moved along the cells at its ends by mv. Here mv(m; k_a, k_b) : a′ → b′ is m : a → b moved along k_a : a ≡ a′ and k_b : b ≡ b′. It is one coherence over the variables (a, a′, b, b′, k_a, k_b, m), which contracts along k_a and k_b, and in higher dimensions also along the cells at all lower ends. The same for m : a ≡ b. A **k-cell of cones** from π ∘ u to π ∘ u′ is a cone θ with apex W ⊗ ⟦Dᵏ⟧, or (W, ⟦Dᵏ⟧) where the carrier may be a list, and one cell θ|_∂ ≡ π ∘ ū of cones with apex W ⊗ ⟦∂Dᵏ⟧, where ū : W ⊗ ⟦∂Dᵏ⟧ → ∀Δ is the pair (u, u′). It is one cell, since for k ≥ 2 the two ends share their boundary. For directed cells θ is not a list of cells, one for each entry: for a source such as W ⊗ A or A × W that would be something else.
```
(higher)      θ a k-cell of cones from π ∘ u to π ∘ u′          ⟹  Λθ : u → u′,   π ∘ Λθ ≡ θ
              the same with ≡ :   θ : π ∘ u ≡ π ∘ u′            ⟹  Λθ : u ≡ u′,   π ∘ Λθ ≡ θ
```
Λθ is the map [θ] of (lift), moved along the cell that joins its boundary to ū (`notes/higher-from-lemma-u.md`). The pair is unique up to ≡. A lift has the direction of θ, so no reverse of a lax cell arises, and the lift of an invertible θ is invertible.
- **The core is a groupoid** (`notes/signature-places.md` §3; read in `notes/reviews/signature-places-check-2026-12-23.md`).
```
(core-grpd)   X : ⋆        ⟹   Inv(can : X ⊗ ⟦D¹⟧ → X × ⟦D¹⟧)  iff  Inv(ev_1)
```
  From right to left this is `notes/groupoid-on-the-left.md`. From left to right it uses (effective) at → for the diagonal X → X × X over X: its transport takes the universal arrow a to (a, a), and if the squares of X ⊗ ⟦D¹⟧ are invertible, that has to be a lift, so a is invertible. It does not follow without (effective) at →: with ⊗ := × in (∞,1)-categories can is always invertible.
- **The k-cores,** k ≥ 2 (`notes/k-core-by-classifier.md`; read in `notes/reviews/k-core-by-classifier-check-2026-12-23.md`).
```
(k-core)      Y : ⋆,  k ≥ 2      ⟹   t : T_k(Y) → Y,   the grpd_k datum of T_k(Y),
                                      and every h : W → Y with W grpd_k factors through t, uniquely up to ≡
```
  T_k(Y) has the objects of Y, and its homs are the (k−1)-cores of the homs of Y. It is made from Core, Img and a classifier of families, by induction on the external number k.
- **Equivalences on cubes, and Whitehead's theorem** (`notes/reviews/whitehead-by-coinduction-reading-2026-12-23.md` §§3, 6, argument level, read).
```
(cubes)   X, Y : ⋆,  f : X → Y,  i : Inv(Cube(f))                                                      ⟹   Inv(f)
```
  (cubes) follows from (fill), as gap(g) is invertible if g is. *Whitehead:* a map of groupoids that is an isomorphism on components, and on all homotopy groups at all base points, is invertible. Over the other rules (fill) is equivalent to these two together, and neither gives the other (`notes/whitehead-and-cells.md` §§1 to 3, read). A third form, which mentions no dimension: p is invertible if Core(p) merely has lifts, and p/⟦D¹⟧ and the diagonal of p are both base changes of p.
- **Equivalences on cells** (`notes/cubes-in-place-of-disks.md`, argument level, unread).
```
D        := μ(X;  p : X → ℕ;  a : ⊤ → X;  s, t : ℕ → X;  c : p ; s → p ; t),   X over ℕ, with a over 0, s and t over suc, c over 1          all disks
[D, X]   := ∀(q : W → ℕ,  e : D ↓ W → X),       Cell(X) := Core([D, X])                                        the cells of X of all dimensions
(cells)   X, Y : ⋆,  f : X → Y,  i : Inv(Cell(f))      ⟹   Inv(f),       and the same with c in the gap before the object
(ff-side) f : X → L is fully faithful with ⟦D¹⟧ after the object      iff      it is with ⟦D¹⟧ before it
```
  By (tensor) the fibres of D are the disks ⟦Dᵏ⟧. (cells) follows from (cubes) since every cube is glued from disks, and (cubes) from (cells) since D_k is a retract of Q_k, both for all k at once. (ff-side) makes Img the same object at both sides, so (img) holds at both.
- **What rests on what.** (1) The rules of §§2, 4 and 5, first and last structures with (arrow), (nat) and (prod) do not mention Core, except that a term of ⋆ of the second form does. Descent uses only terms of ⋆ of the first form. (2) Core(Y) (§8) can be formed without knowing that it is a groupoid. Its map can uses (prod) at n = 0, to discard an input. (3) (core-grpd) uses (effective) at → from left to right, and not from right to left. (4) (img) and (fill) mention Core. The type of (img) does not use that G is a groupoid. Its derived form, at the map G → Core(Img(ι ∘ g₀)), does, by (core-grpd), and so rests on (effective) at →. The type of (fill) uses only that ℕ is a groupoid, so that Q → ℕ and S → ℕ are fibrations. This follows from (effective) at ≡, without Core (`notes/groupoids-without-directed-descent.md` §3, read). Nothing in (1) to (3) uses (img) or (fill). (5) (k-core) uses all of these.
- **Arrows into a limit.** Let Δ = (Δ₀, r) be a cone whose last entry r : u → v or u ≡ v is a cell of dimension j ≥ 1 between multimaps with source X, and let p : U → U₀ be the map ∀Δ → ∀Δ₀.
```
(lift→)    f, f′ : W → U,   φ : f ; p → f′ ; p,   m : ∂(φ, r)
                                               ⟹  [φ, m] : f → f′,     [φ, m] ; p ≡ φ,     mv([φ, m] ; υ_r) ≡ m
(unit→)    λ : f → f′                          ⟹  [λ ; p, mv(λ ; υ_r)] ≡ λ
```
For r : u → v, ∂(φ, r) is (f ; υ_r) ; (φ ; v) → (φ ; u) ; (f′ ; υ_r). In general it is the type of the total cell of the chain of φ and r, with its faces moved along the cells nat_u(p) : u[υ|Δ₀] ≡ p ; u[υ₀]. This mv is the coherence of *Cells of cones*, which moves m along these cells at all its lower ends. As a conclusion it could also be (con); `kcheck` writes the coherence (S178). φ and r stand in neighbouring gaps. *Proof:* an arrow into U is a structure of Δ on (W, ⟦D¹⟧). Its value at r is a multimap with the neighbouring inputs ⟦D¹⟧ and ⟦Dʲ⟧, which (tensor) turns into one cell (`notes/arrows-into-limits-as-shapes.md` §3). If r has fixed inputs beside X, or starts from X.N, write S(X) for its source. An arrow into U is still a structure on W ⊗ ⟦D¹⟧, and its value at r has the source S(W ⊗ ⟦D¹⟧). Core(Y) is not a cone, since its target X ⊗ ⟦D¹⟧ contains the carrier. An arrow into it is |c| for a cell c of type ≡, by (core-grpd).

A source written with a colimit, a ⊗ or a nested initial model can be written with `lim` sources only: a map out of a colimit is its components, a map out of a ⊗ is a multimap, and for μΔ′ in a source one adds the entries of Δ′ to Δ (`notes/signatures-reduced.md` §3).

### Multimaps

An invertible cell θ in one gap, with (c, d) : Inv(θ), gives |c| in every other gap, by (ind) from the identities at every gap (§5). From this and the rule of §6: the comparison κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) is invertible, by inverse data, with (Dⁿ)° := Dⁿ with all directions reversed.

From the rules of §§5 and 6: ⊗, the unit, A\C, C/A and A\ᵐC with their universal multimaps (pairing, evaluation, the unit's point); the rows for pairs, shape pairs, the unit, evaluation on both sides, products and marked evaluation; and their cut and directed-cut rules (GB-cut), (GB-dcut). At the rows for products and marked evaluation, the multimap or cell that is cut must have the gap condition, read on the cell itself. A shape input stays in its gap: a cut never moves it past the bound object.

### h-levels

(T-fill), (T-inv), (T-ctr), (TRUNC-intro), the datum `grpd_{max(n+1,1)}`, the truncation ‖A‖_n := μ(X : ⋆^{≤n}, A → X), closure of `trunc n` under limits, homs and residuals. (T-fill) also holds at a shape input in any gap.

### Constructions

- **From the rule of §6:** limits, weighted limits, elements, homs, commas and cotensors (ch. 6); colimits, free objects, inductive and higher inductive objects, localisations and truncations (chs. 6, 7, 9); ⊗ and the closures (ch. 8); function sets A\ᵐB (ch. 9 §9.6); coinductive objects (ch. 9 §9.3).
- **The directed universal property of μΔ.** Cells rec_N ⇒ h into a lax morphism h, one whose comparisons are invertible at chosen entries and all of the lax orientation at the others (INIT-lax), and lax k-cells between model morphisms, are derived when Δ satisfies (PW): each operation whose source mentions X has a right-strong source and target (X, X-free, ×, F ⊗ X, pseudo limits, colimits; X, ⊤, pseudo limits), or is a cell of type ≡ between right-strong objects (its boundary maps passing only through right-strong objects), or has only sorts with `grpd_1` (over bases that have it, or with the cells read as vertical over a fixed base), or is an entry that `grpd_k` or `trunc n` on a sort unfolds to (ch. 9 §9.3).
- **As algorithms that produce kernel terms:** Gray tensors of contexts, cylinders, cones, cocones and transfor shapes (ch. 5), lax functors as substitutions into A^lax (ch. 9 §9.8), and the filler tactics (ch. 9 §9.9).
