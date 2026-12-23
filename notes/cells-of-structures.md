# The lax square: what the main rule says about directed cells

*2026-12-23, ledger S113. By "Make the kernel uniform in CaTT style", at the coordinator's request, together with "Settle chapter 8's multimap judgment". Argument level; §§1–3 read, §5 read in its second version. I = ⟦D¹⟧. The question: a lax square of cells of X should be the same as a multimap (I, I ▸ X). Which rule should have this as a case?*

## 0. Answer

1. **It is a case of the main rule, and we lost it.** The universal property of a limit or a function object has to hold for cells between structures too, and not only for structures. The published rule does this: CaTT_lim's filler is stated for every n, with transfors. Our sheet had it as "Λ on cells, in transfor form". We removed that as derived. The derivation proves something else (§1).
2. **It does not follow from the present rules without descent along →.** The model that showed this so far, Cat_ω with × for ⊗, does not work, because (cells) fails in it (§2). Another model does the job (§3).
3. **With descent along → I have neither a proof nor a model.** The model of §3 refutes descent, and it cannot be extended in the obvious way (§3.3).
4. **Neither (nat) nor the coherence rule can have it as a case** (§4). They produce a lax square from a multimap, and what is missing is the way back.
5. **Repair:** (lift) and (unit) also at arrows between maps into a limit (§5). An arrow into ∀(Δ₀, r) is an arrow κ into ∀Δ₀ with a cell that fills the square of κ and r. It is a **new assumption**, exactly as strong as: ⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is invertible for all k, j (`reviews/cells-of-structures-design-check-2026-12-23.md` §1.1).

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
| **(lift), at cells between maps into a limit** | yes. It is the rule that says what maps into a limit are. It should also say what cells between them are |

## 5. The repair: (lift) and (unit) at arrows between structures

*Third version, 2026-12-23. The second version (all k, all entries, by recursion on the cone) was read by five threads. They found: it holds for entries with source X (`reviews/cells-of-structures-check-2026-12-23.md`); it is a new assumption (design review); it covers every pair of disks (`reviews/cells-of-structures-ch8-uses-2026-12-23.md` §4); and it is **unsound at operations with a source A × X or N ×_P X** (`theorem-r-proof.md` §4.13, and independently `fibrations-from-cells.md` §1). It also needs a condition on gaps (`reviews/cells-of-structures-second-reading-2026-12-23.md` §5). This version says less, and none of the corrections is needed in it as an extra clause.*

### 5.1 The rule

Let Δ = (Δ₀, r) be a cone whose last entry r : u → v (or u ≡ v) is a cell of dimension j ≥ 1 between multimaps **with source X**. Put U := ∀Δ, U₀ := ∀Δ₀, and let p : U → U₀ forget r. In diagrammatic order:
```
(lift)    f, f′ : W → U,    κ : f ; p → f′ ; p,    m : ∂(κ, r)     ⟹    [κ, m] : f → f′,
                                                                        [κ, m] ; p ≡ κ,    mv([κ, m] ; υ_r) ≡ m
(unit)    λ : f → f′                                              ⟹    [λ ; p, mv(λ ; υ_r)] ≡ λ
```
In words: **an arrow between two maps into U is an arrow κ between their images in U₀, and a cell that fills the square of κ and r.** κ stands in the gap after W and r in the gap after X, or both before, so that their shapes stand together. In other gaps there is no total cell (`reviews/cells-of-structures-second-reading-2026-12-23.md` §5).

| r | ∂(κ, r) |
|---|---|
| r : u → v, j = 1 | (f ; υ_r) · (κ ; v) → (κ ; u) · (f′ ; υ_r), a lax square |
| dimension j | the type of the total cell of ⟦D¹⟧ ⊗ ⟦Dʲ⟧: from the faces f ; υ_r and f′ ; υ_r and the interchange cells of κ with u and with v |
| r : u ≡ v | the same, of type ≡ |

*The type is computed.* κ is a cell (W, ⟦D¹⟧ ▸ U₀), and r is a cell in the gap after it. So they are two vertices of a chain, and the operation case of the coherence rule gives the type A_T of the total cell (§2 of the sheet). The checker computes A_T[ρ], with ρ given by κ, f ; υ_r, f′ ; υ_r and by the terms u and v at the structure of U₀. It moves the two faces at f and f′ along the cells h_u and h_v, which the program for the type of a morphism computes from υ|Δ₀ ≡ p ; υ₀, and compares with the type of m syntactically (point C3 of the check; `decidability-new-kernel.md` P9). In the conclusions, mv is the same move. u and v may be any terms. No algorithm for transfor shapes is needed.

*W may be a list*, as in the rule for maps. The second conclusion is moved along the first one as well.

### 5.2 Why operations need nothing
A cone can be ordered with its operations first, since they do not mention cells. Let U₀ have operations only. Then a k-cell between maps W → U₀ is a map out of (W, ⟦Dᵏ⟧), by (shape), and (lift) for maps says that it is a value of each operation at the source S(W, ⟦Dᵏ⟧). For S = A × X that is a map out of A × (W ⊗ ⟦Dᵏ⟧), and for S = N ×_P X a map out of N ×_P (W ⊗ ⟦Dᵏ⟧), over the arrow in P. This is the old (higher), and it is right for operations. *Our error was to give an operation a second description.* The new clause has to be restricted: **This is for entries whose source is X.** At A\ᵐC a lax transformation would lift. So the counterexample does not arise in the present version, and the sources A × X and N ×_P X stay.

*The coordinator's reading,* "a cell over S(W ⊗ ⟦Dᵏ⟧)", is this one, and it is derived. Its type need not be displayed as a pasting, because it is only the type of a map with source S(W ⊗ ⟦Dᵏ⟧).

*A carrier with the `grpd_k` datum is excluded.* The definition of a cone excludes it already, since the datum has the target X, and the rule now says so. With it the clause is false. Take Δ = (a, b, r : a → b) with `grpd_1`, so U = Core([I, A]) and U₀ = Core(A × A). A lax square whose sides are invertible and whose 2-cell is not would give an arrow of U, and U is a groupoid. The apex argument above fails too, since W ⊗ ⟦Dᵏ⟧ is no groupoid. Nothing is missing: a cell of level ≥ k into U is |c| for a c of type ≡, by the datum, and cells of type ≡ into U are given by their components, by uniqueness of morphisms, with the 2-cell of the square of type ≡. In general ∀(Δ, datum) and the k-core of ∀Δ have the same universal property, so the clause at Δ and the core give everything. `cells-and-fib-soundness.md` §1.3 repairs the second version by asking for Inv of the carrier component. In the present version no such clause is needed.

*Cell entries with another source, or in another gap,* lose nothing. An entry r : u → v of dimension j with source S(X) is an operation S(X) → [⟦Dʲ⟧, T], or into the residual for the gap in which r stands, and its ends are given by entries of type ≡. So the rule for maps is enough. *Currying r itself would be wrong for a directed r* (found by "Find unbiased rules for the kernel"): a cell between maps A × X → T is lax along A, and a cell between the curried maps X → A\ᵐT is pseudo along A. The cocone entry m of S114 is an example. Entries of type ≡ may be curried, as in Map_Y(E, E′).

### 5.3 What is gone from the second version
- *The recursion on k-cells of cones,* and with it the question which name the side faces have. κ is a cell between maps, so its interchange with u is a coherence.
- *The move along e ⊗ λ* in c ∘ f (`theorem-r-proof.md` §4.13). For g : V → W, g ; [κ, m] is compared with [g ; κ, g ; m], and no lift stands inside a type. What stays is a move along associators, between g ; (f ; p) and (g ; f) ; p (`theorem-r-proof.md` §4.13).
- *k ≥ 2.* It follows from k = 1 with entries of every dimension (design review §1.2; read, `reviews/cells-of-structures-check-2026-12-23.md` §6). Two facts carry the last step. The attached cell is the unique top generator of the Steiner tensor, so the two ends have the same value in 𝔉. And both ends are coherence terms over the chain, so (coh′) joins them by a cell of type ≡, along a whole sphere of such cells, one dimension at a time.
- *First signatures* and *last structures with a carrier in a target.* The first follow by maps into cotensors. For the second nothing is claimed.

### 5.4 What it gives
- *The lax square:* Δ = (a, b, r : a → b), so U = [I, A]. An arrow of functions is two arrows and a filled square.
- *The connections, the fold I ⊗ I → [2], and their laws (Q), (Q′):* squares whose 2-cell is an identity or a unit, written out and read in the second reading, §§1–3. So is ⟦Dⁿ⁺¹⟧ as ⟦Dⁿ⟧ ⊗ I with collapsed ends (§4 there).
- *Homs:* Δ = (r : ! ; x → ! ; y). Then κ is an arrow between maps into ⊤, and an arrow into Hom_A(x, y) is a 2-cell of A.
- *All disks:* ⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is invertible for all k and j, through k = 1. So Lemma C, `mix` and chapter 8 §8.0 item 3 (iv) are derived again.
- *1_X, the comma projections and T Y are fibrations,* and Yoneda (`fibrations-from-cells.md`). The entries used there have source X, or are operations as in §5.2.

### 5.5 Judgment by standard 14
- *Suspect the definition first:* the definition of a k-cell of cones was changed when (higher) was derived, and the content of the rule was lost with it.
- *It is an assumption.* No rule but possibly descent at → gives it (§3). It says what ⊗ is on cells, and nothing else on the sheet does. Conversely it does not give descent at →: (∞,1)-categories with × satisfy it and all other rules (design review §2).
- *Wanted results:* a lax transformation given by its components, 1_X and the comma projections as fibrations, 2-cells as arrows of homs, and the rows of `wanted-results.md` §3.2a.
- *Special case of something better?* It is the universal property of a limit in the ω-category of maps. At k = 0 the same words give the rule for maps: a map into U is a map κ into U₀ with a cell κ ; u → κ ; v.

### 5.6 Proofs
- *Soundness* [checked for the second version, and this is a case of it]. U is the pullback of U₀ and [⟦Dʲ⟧, T] over [⟦∂Dʲ⟧, T]. An arrow into U over κ is an extension of a multimap from (W, ∂(⟦D¹⟧ ⊗ ⟦Dʲ⟧)) to (W, ⟦D¹⟧ ⊗ ⟦Dʲ⟧), and the Gray tensor of two disks has one top cell.
- *Theorem R.* The package of `theorem-r-proof.md` §4.13 at a cell entry with source X. Its data no longer contain an earlier solution, since κ is an argument.
- *Canonicity.* One row in the gluing: the comparison ⟦D¹ ⊗ Dʲ⟧ → ⟦D¹⟧ ⊗ ⟦Dʲ⟧ is invertible if it is in C and in the syntax [argued twice: `canonicity-new-kernel-assembled.md` §17, and independently §18; §17 is read, `reviews/canonicity-cells-of-cones-check-2026-12-23.md`. Clash list 0 open with `--cells` and `--arrow-lift` together].
- *Decidability.* One computation of a type by SC and one syntactic comparison [checked].

## 6. To do

| | Item | Owner |
|---|---|---|
| 1 | A reading of §§2, 3 and of the second version of §5 | done, `reviews/cells-of-structures-check-2026-12-23.md` |
| 2 | A reading of §5 as it is now, and of "k = 1 is enough" (design review §1.2) | done, §§5, 6 of the same check. Its one correction, on cell entries with another source, is applied in §5.2 |
| 3 | Is the lax square derivable with descent at →? | "Settle chapter 8's multimap judgment" |
| 4 | Theorem R §4.13 for this version | done (PR 3276): the package is P3 at the apex W ⊗ ⟦Dᵏ⟧ |
| 5 | The row for canonicity | argued, `canonicity-new-kernel-assembled.md` §17 ("Settle what the surface may identify"), and independently §18 (CCB), which agrees; §17 read, `reviews/canonicity-cells-of-cones-check-2026-12-23.md` |
| 6 | Sheet §6 and chapter 9 | this thread |
