# The lax square: what the main rule says about directed cells

*2026-12-23, ledger S113. By "Make the kernel uniform in CaTT style", at the coordinator's request, together with "Settle chapter 8's multimap judgment". Argument level, **unread**. I = ⟦D¹⟧. The question: a lax square of cells of X should be the same as a multimap (I, I ▸ X). Which rule should have this as a case?*

## 0. Answer

1. **It is a case of the main rule, and we lost it.** The universal property of a limit or a function object has to hold for cells between structures too, and not only for structures. The published rule does this: CaTT_lim's filler is stated for every n, with transfors. Our sheet had it as "Λ on cells, in transfor form". We removed that as derived. The derivation proves something else (§1).
2. **It does not follow from the present rules without descent along →.** The model that showed this so far, Cat_ω with × for ⊗, does not work, because (cells) fails in it (§2). Another model does the job (§3).
3. **With descent along → I have neither a proof nor a model.** The model of §3 refutes descent, and it cannot be extended in the obvious way (§3.3).
4. **Neither (nat) nor the coherence rule can have it as a case** (§4). They produce a lax square from a multimap, and what is missing is the way back.
5. **Repair:** (lift) and (unit) for cells between structures (§5). For a cone whose entries are operations and 1-cells, which is the lax square itself, it takes one line and no choice of boundaries.

## 1. Where it was lost

(higher), as it is now, says: a k-cell of cones from c to c′ is a cone with apex (W, ⟦Dᵏ⟧) and the given ends, and it lifts to a k-cell between maps into the limit. By (shape) a k-cell between maps W → U *is* a map out of (W, ⟦Dᵏ⟧). So this is (lift) at the apex (W, ⟦Dᵏ⟧). It is a true theorem, but it has no content about cells.

Take the function object [I, A] = ∀(a, b : W → A, r : a → b). An arrow between two maps f, g : W → [I, A] should be two arrows and a filled square. (higher) says that it is a cone with apex (W, I), whose entry at r is a cell between multimaps (W, I ▸ A). That is a multimap (W, I, I ▸ A). Nothing says that such a multimap is a filled square, so the kernel does not say what an arrow of a function object is.

The same holds for homs. An arrow W → Hom_A(x, y) from f to g should be a 2-cell f → g of 𝒦(W, A). The kernel turns the arrow into a 2-cell, by the interchange coherence, but not the 2-cell into an arrow.

## 2. Cat_ω with × is not a model of the present rules

`reviews/sheet-as-one-design-s2-check-2026-12-23.md` §2 says that every rule but descent at → holds there. (cells) does not.
- The disks of (cells) are built with the tensor: D = μ(X; p; a; s, t; c : p ; s → p ; t). So the fibre of D over n + 1 is the fibre over n, times I in this model, with both ends collapsed.
- Over 1 that is I. Over 2 it is I × I with two opposite sides collapsed. A map out of it is a commuting square with two identity sides, so it is an arrow. So the fibre over 2 is I again, and so are all later ones.
- So Cell(X) sees objects and arrows only. Let X have objects x, y, arrows f, g : x → y and two 2-cells φ, ψ : f → g. The map X → ⟦D²⟧ that sends both to the 2-cell induces an equivalence on Cell. It is not an equivalence. ∎

So (cells) already tells ⊗ from ×. It says that the disks *built with the tensor* detect equivalences. It does not say that they are the disks ⟦Dᵏ⟧.

## 3. A model without the lax square

### 3.1 The idea
Keep objects, maps, ⊗ and arrows as they are, and change what a 2-cell is. The rules mention cells of dimension ≥ 2 only through the coherence rule, (eqv), (shape) and entries of signatures. So the 2-cells of the type theory can carry extra data, as long as the coherence operations act on it and an invertible 2-cell carries no extra data.

### 3.2 The model
- *Ambient:* 3-categories up to equivalence (all cells above dimension 3 are equalities), with the Gray tensor truncated at dimension 3.
- *2-cells:* a 2-cell f → g is a pair (φ, α) of a 2-cell φ : f → g and an **idempotent** 3-cell α : φ → φ. A 3-cell (φ, α) → (ψ, β) is a 3-cell θ with α ; θ = θ ; β. Composition and whiskering act on both parts.
- In other words, the cells of level ≥ 2 of A are those of A′, which has the hom 2-categories F(Hom_A(x, y)), where F(H) has the arrows of H with an idempotent endo-2-cell. F preserves products, so A′ is a 3-category with the objects and arrows of A. H → F(H), φ ↦ (φ, 1), is a functor.

*Check of the rules.*

| Rule | Why it holds |
|---|---|
| (coh′), (coh-β) | globular composites are those of A′. The interchange cell of two 1-cells is (χ, 1). For a 2-cell (φ, α) and a 1-cell, the interchange 3-cell commutes with α by naturality, which is an equation here |
| (eqv), and ≡ at every level | (φ, α) is invertible iff φ and α are, and an invertible idempotent is 1. So the invertible 2-cells are those of A |
| (shape), with side inputs | F is represented: ⟦D²⟧ is the suspension of the arrow with a free idempotent on it. It is an object of the model, and L ⊗ – ⊗ R preserves colimits |
| (form), (lift), (unit), (nat), (nat-β) | entries are still maps out of presentable constructions, and a morphism of structures has cells of type ≡ only, which are unchanged |
| (prod) | the mixed cells of two arrows are (χ, 1), invertible iff χ is |
| (img), (cells) | they mention objects, arrows and ⊗ only. D is built with ⊗, so its fibres are the ordinary disks |

*The lax square fails.* Take a lax square in X with 2-cell (φ, α) and α ≠ 1. A multimap (I, I ▸ X) has as its 2-cell an interchange cell, which is (χ, 1). So no multimap has the given square. In the same way no arrow of Hom_X(x, y) gives (φ, α).

*Descent at → fails,* for a reason that has nothing to do with α: for A of dimension 3 the lax functors out of A ⊗ I need the 4-cells that the truncation removes. So this shows that the lax square does not follow from the rules other than descent at →, (cells) included.

### 3.3 Why it does not extend to all dimensions
In ω-categories the interchange 3-cell Γ of φ with a 1-cell commutes with α only up to a 4-cell that need not be invertible. By d(α ⊗ h) = dα ⊗ h − α ⊗ dh and d(k ⊗ α) = dk ⊗ α − k ⊗ dα, this 4-cell goes from Γ ; α₁ to α₀ ; Γ when the 1-cell stands on the right, and from α₀ ; Γ to Γ ; α₁ when it stands on the left. So neither lax nor oplax compatibility with α will do as the definition of a 3-cell. A decoration would have to be natural in the strong sense for free, and I found none that is not trivial. This is some evidence that the full kernel is rigid, but no proof.

## 4. Which rule should have it

| Candidate | Verdict |
|---|---|
| (nat) at an arrow of maps | It gives a square with a cell for a term that is there already. So it goes from a multimap (I, I ▸ X) to a square. The missing direction needs a new multimap, and (nat) makes cells only |
| the coherence rule over a product of contexts | the same. A coherence over the tree with the vertices f and g is an operation on given multimaps. It cannot build a multimap from its values on the generators. In the model of §3 the coherence rule holds |
| (cells) | says that the tensor disks detect equivalences. It would give the lax square if the homs of ⟦D²⟧ could be computed, and that is the question again |
| descent at → | describes families over I ⊗ I, and says nothing about ⟦D²⟧ (`descent-comparison-form.md` §4a) |
| **(lift), at cells between structures** | yes. It is the rule that says what maps into a limit are. In dimension 1 and above it should say what cells between them are |

## 5. The repair

**A cell between structures.** Let Φ be a cone whose entries are operations e and 1-cells r : u → v between maps. X occurs exactly once in each of u and v, so u is an entry followed by a map over Γ, u = e ; h, or a constant map ! ; x, for which k_u is the identity. For structures c, c′ of Φ on W, a **cell k : c → c′** is
```
k_e : c_e → c′_e                                          for each operation e
k_r : c_r · k_v → k_u · c′_r,      k_{e ; h} := k_e ▹ h        for each 1-cell r : u → v      (≡ if r has type ≡)
```
This is the type of a morphism, one level up, with → in place of ≡. The direction of k_r is that of the interchange cell. When r is replaced by a composite nothing has to be chosen, since u and v are maps.
```
(lift)    k : c → c′ a cell of structures            ⟹    [k] : [c] → [c′],    a cell between maps W → U,  with  υ ∘ [k] ≡ k
(unit)    w : f → g a cell between maps W → U         ⟹    [υ ∘ w] ≡ w
```
Here υ ∘ w is the cell of structures with the components e ∘ w and the interchange cell of r with w.

**What it gives at once.**
- *The lax square:* Φ = (a, b, r : a → b), so U = [I, A]. An arrow between two maps into [I, A] is a filled square. Uncurried, that is a multimap (I, I ▸ A).
- *min and the fold I ⊗ I → [2]:* squares whose 2-cell is an identity. So the open defect in Fib(X), sheet §7, is closed.
- *Homs:* Φ = (r : ! ; x → ! ; y). An arrow f → g of Hom_A(x, y) is a 2-cell f → g.

**Higher entries.** For a cone with an entry of dimension j ≥ 2, or a k-cell between structures with k ≥ 2, the square becomes the boundary of ⟦Dʲ⟧ ⊗ ⟦Dᵏ⟧. The pastings in it are chosen by an algorithm (ch. 5 §5.4.3), and the kernel should choose nothing. One case needs no choice: *c and c′ agree except at the last entry r, and k_r is a cell c_r → c′_r.* Then
```
(lift)    c = (c₀, s),  c′ = (c₀, s′),  θ : s → s′            ⟹    [θ] : [c] → [c′],  the identity on c₀, and θ at r
```
In words, this says that ⟦Dʲ⟧ ⊗ I with its sides collapsed is ⟦Dʲ⁺¹⟧. The case above does not give it for j ≥ 2: in §3 one can decorate the cells of dimension ≥ 3 in place of 2, and then the 1-cell case holds and the case j = 2 fails [sketch].

**With connections, the second case is enough for the lax square [argued].** `connections-from-descent.md` derives the squares whose filler is a unit or a composition from (DESC) at →. Take a lax square with sides f, g, k_u, k_v and φ : f ; k_v → k_u ; g. In [I, A] it is the composite of three arrows:
```
f  →  f ; k_v        a square with sides 1 and k_v, whose filler is a composition
f ; k_v  →  k_u ; g      [φ], the second case at j = 1: equal ends
k_u ; g  →  g        a square with sides k_u and 1, whose filler is a composition
```
Its interchange cell is φ, up to units. So with descent the kernel would need only the second case, which has no formula for the sides: **a cell between the last entries of two structures that agree elsewhere gives a cell between their lifts.** In terms of objects: ⟦Dʲ⁺¹⟧ is the tensor suspension of ⟦Dʲ⟧. This is the smallest form that I see, and it uses two things to be settled: that the derivation from descent does not use a definition of Fib that mentions a connection, and the laws of the composite (uniqueness), which (unit) at w has to give.

**Conjecture.** The 1-cell case and this case, for every j, give the comparison ⟦Δ ⊗ Θ⟧ → ⟦Δ⟧ ⊗ ⟦Θ⟧ for all disks, and with it all transfor forms of ch. 5. *Reason:* ⟦Dʲ⁺¹⟧ is then the tensor suspension of ⟦Dʲ⟧, so every disk is built from I by ⊗ and pushouts, and maps out of tensors of these are computed by currying and the lax square.

**Is it a rule for its own sake?** The test of standard 14:
- *Suspect the definition first.* The definition at fault is "k-cell of cones := cone with apex (W, ⟦Dᵏ⟧)". It made (higher) empty, and with it the universal property was stated for structures only.
- *A wanted result:* a lax transformation given by its components, the reading of cells in chapter 0; 1_X and the comma projections as fibrations; composites of 2-cells computed in homs.
- *No new kind of rule.* It is the same two clauses, in the next dimension. The alternative is one more comparison, Inv(⟦Δ ⊗ Θ⟧ → ⟦Δ⟧ ⊗ ⟦Θ⟧). It says the same, but the kernel would need the tensor of contexts, which is an algorithm.
- *Sound:* in Cat_ω, 𝒦(W, U) is the ω-category of cones on W with their lax transfors. That is the enriched universal property of a weighted limit.

## 6. To do

| | Item | Owner |
|---|---|---|
| 1 | A reading of §§2, 3 and 5 | requested from the coordinator |
| 2 | Is the lax square derivable with descent at →? If yes, §5 is not needed | "Settle chapter 8's multimap judgment" |
| 3 | The conjecture in §5, and whether one statement covers both cases without an algorithm | this thread |
| 4 | Naturality and canonicity of §5 | after 1 |
