# The lax square: what the main rule says about directed cells

*2026-12-23, ledger S113. By "Make the kernel uniform in CaTT style", at the coordinator's request, together with "Settle chapter 8's multimap judgment". Argument level, **unread**. I = ⟦D¹⟧. The question: a lax square of cells of X should be the same as a multimap (I, I ▸ X). Which rule should have this as a case?*

## 0. Answer

1. **It is a case of the main rule, and we lost it.** The universal property of a limit or a function object has to hold for cells between structures too, and not only for structures. The published rule does this: CaTT_lim's filler is stated for every n, with transfors. Our sheet had it as "Λ on cells, in transfor form". We removed that as derived. The derivation proves something else (§1).
2. **It does not follow from the present rules without descent along →.** The model that showed this so far, Cat_ω with × for ⊗, does not work, because (cells) fails in it (§2). Another model does the job (§3).
3. **With descent along → I have neither a proof nor a model.** The model of §3 refutes descent, and it cannot be extended in the obvious way (§3.3).
4. **Neither (nat) nor the coherence rule can have it as a case** (§4). They produce a lax square from a multimap, and what is missing is the way back.
5. **Repair:** (lift) and (unit) for cells between structures, in every dimension (§5). The form of the rule does not change, but it is a **new assumption**, exactly as strong as: ⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is invertible for all k, j (`reviews/cells-of-structures-design-check-2026-12-23.md` §1.1). A k-cell of cones gets a second description: at an entry e it is a cell with the type of the interchange cell e ⊗ κ. The kernel chooses no boundary.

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

## 5. The repair: (lift) and (unit) at cells of every dimension

*Rewritten 2026-12-23. Design read by "Find what was smuggled into the kernel": to be adopted. Types and soundness: "Check kernel derivations and decidability", under way.*

### 5.1 The definition

The present definition, "a k-cell of cones is a cone with apex (W, ⟦Dᵏ⟧)", is replaced by one that gives the components.

Let Φ = (Φ₀, e) be a cone with last entry e, and U₀ := ∀Φ₀. A cone c on W is c₀ on W with a value c_e at the entry. A **k-cell of cones** k : c → c′ (k ≥ 0, with parallel (k−1)-cells of cones as ends if k ≥ 1; for k = 0 it is a cone) is, by recursion on Φ:
- a k-cell k₀ of cones of Φ₀. It has a lift κ := [k₀], a k-cell between maps W → U₀;
- **k_e, a cell with the type of the interchange cell e ⊗ κ.** Here e is read as a term over U₀: an operation is a map out of the carrier, and a cell r : u → v of dimension j is a cell between u[υ₀] and v[υ₀]. κ and r are composable, so they form a globular pasting context (a chain with a ⟦Dᵏ⟧ and a ⟦Dʲ⟧), and the type is that of its total cell. In this type the faces of r at the ends of κ are the values of e in the ends of k, moved along the cells υ₀ ∘ [c₀] ≡ c₀.

| e | k | k_e |
|---|---|---|
| operation | any | a k-cell between the values |
| cell r of dimension j | 0 | a j-cell: the value of r |
| 1-cell r : u → v | 1 | c_r · (v ◃ κ) → (u ◃ κ) · c′_r, a filled lax square |
| cell of dimension j | k | a cell of dimension j + k, over the boundary of ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ |

> **Correction needed** (`fibrations-from-cells.md` §1, unread): this holds for entries whose linear source is X. For a source A × X or N ×_P X, "a k-cell between the values" makes the rule unsound: every lax transformation would lift to an arrow of A\ᵐC. There k_e has to be the value at the apex (W, ⟦Dᵏ⟧), a term with source N ×_P (W ⊗ ⟦Dᵏ⟧).

> **Condition needed** (`reviews/cells-of-structures-second-reading-2026-12-23.md` §5): the total cell of κ and r exists only if their shapes stand together in the input word. At a cell entry in another gap, for example r : f → g after A for f, g : (X, A ▸ C), k_e has to be the value at the apex as well.

For an entry of type ≡, k_e has type ≡.

*The kernel chooses nothing.* The type of a total cell is what SC, operation case, decides (§2 of the sheet). A term displays the type that it uses, and the checker tests its two ends against ∂⁻τ and ∂⁺τ, as for a coherence. The faces u ⊗ κ and v ⊗ κ are interchange coherences over a chain, for every term u, also a term with other formers. So no algorithm for transfor shapes (ch. 5 §5.4.3) is needed. Those shapes are what the elaborator writes when the lower entries are variables.

### 5.2 The rule
```
(lift)    c a k-cell of cones on W,  k ≥ 0          ⟹    [c],  a k-cell between maps W → U,   with  υ ∘ [c] ≡ c
(unit)    f a k-cell between maps W → U,  k ≥ 0      ⟹    [υ ∘ f] ≡ f
```
k = 0 is the present rule for cones. The form of the rule does not change: the word "structure" is replaced by "cell of structures". Its strength grows by the comparisons ⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧. The old description of a k-cell, as a cone with apex (W, ⟦Dᵏ⟧), is true by (shape), and the rule asserts that the two descriptions agree. In the case of a last structure with its carrier in a target only k = 0 is meant. υ ∘ f has the components e ⊗ f, which are interchange cells. This is the shape of the published rule, whose filler is stated for every n. *Derived:* the same for first signatures with sources over Γ, by maps into cotensors.

(higher) is now (lift) itself and no longer a theorem. The proof of the old (higher) stays valid for the old notion, so (lift) at an apex (W, ⟦Dᵏ⟧) and (lift) at a k-cell give two descriptions of the k-cells W → U. That they agree is the content that was missing.

### 5.3 What it gives
- *The lax square:* Φ = (a, b, r : a → b), so U = [I, A], and k = 1.
- *The connections, and the fold I ⊗ I → [2]:* squares whose 2-cell is an identity.
- *Homs:* Φ = (r : ! ; x → ! ; y). A k-cell into Hom_A(x, y) is a (k+1)-cell of A, for every k.
- *All disks:* Φ = [⟦Dʲ⟧, A]. A multimap (W, ⟦Dᵏ⟧, ⟦Dʲ⟧ ▸ A) is a map on the boundary of ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ with a (j+k)-cell in it. So ⟦Δ ⊗ Θ⟧ → ⟦Δ⟧ ⊗ ⟦Θ⟧ is invertible for all disks, by induction, with no further statement.

### 5.4 The other version
An earlier version of this section had, for higher entries, only the case in which c and c′ agree except at the last entry, so that k_e is a cell c_e → c′_e. It is the case κ = identity of the rule above. The reason for it was that the general case seemed to need an algorithm for the boundary. §5.1 shows that it does not. The special case would also need the connections from descent (`connections-from-descent.md`), and so tie the meaning of a function object to a rule about families. So the general version is the right one.

### 5.5 Judgment by standard 14
- *Suspect the definition first:* the definition of a k-cell of cones was changed when (higher) was derived, and the content of the rule was lost with it.
- *It is an assumption.* No rule but possibly descent at → gives it (§3). It says what ⊗ is on cells, and nothing else on the sheet does. Conversely it does not give descent at →: (∞,1)-categories with × satisfy it and all other rules (design review §2).
- *Wanted results:* a lax transformation given by its components, 1_X and the comma projections as fibrations, 2-cells as arrows of homs, and the rows of `wanted-results.md` §3.2a.
- *Special case of something better?* It is the universal property of a limit in the ω-category of maps, stated in full. I see no more general statement on the sheet that contains it.

### 5.6 The proofs that have to be extended
*k = 1 is enough:* the rule at k = 1, for entries of every dimension, gives it for all k (design review §1.2, unread). So the proofs below are needed for an arrow κ only.
- *Soundness [argued].* U is the pullback of U₀ and [⟦Dʲ⟧, A] over [⟦∂Dʲ⟧, A]. A k-cell W → U over κ is an extension of a multimap from (W, ⟦Dᵏ⟧ ⊗ ⟦∂Dʲ⟧ ∪ ⟦∂Dᵏ⟧ ⊗ ⟦Dʲ⟧) to (W, ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧). In Cat_ω the second is the first with one cell of dimension j + k attached along its boundary, since the Gray tensor of two disks is a polygraph with one top cell. So extensions are the cells of the type of e ⊗ κ.
- *Naturality.* (nat) speaks of any term c, so its statement does not change. Theorem R needs the new rule in functor categories 𝒱^J. Limits, – ⊗ ⟦Dᵏ⟧ and cells are pointwise there, so the argument is the one for (lift) at k = 0 [sketch].
- *Canonicity.* The rule has to hold in the gluing. There a disk is the pair of the disk of C and the syntactic one, and ⊗ is computed on both parts. So the comparison ⟦Δ ⊗ Θ⟧ → ⟦Δ⟧ ⊗ ⟦Θ⟧ is invertible if it is in C and in the syntax, and the second is the rule itself [sketch]. **The proofs as they are now do not cover it.** They treat (nat) at cells, which starts from a given term. For the rule before the reduction, with transfor shapes, there was a row for Λ on cells, and it should be used again.
- *Decidability:* one more use of the SC device, on displayed types.

## 6. To do

| | Item | Owner |
|---|---|---|
| 1 | A reading of §§2, 3 and 5 | **done**: `reviews/cells-of-structures-check-2026-12-23.md`. §§2, 5 hold; C1 swap the names e ⊗ κ / κ ⊗ e; C3 compute the type A_T[ρ] and compare syntactically; §3 satisfies (cells) and (img); descent at → fails there only by truncation. Second reading, from the uses: `reviews/cells-of-structures-second-reading-2026-12-23.md`: the squares, their laws and the suspensions come out; a condition on gaps is missing |
| 2 | Is the lax square derivable with descent at →? If yes, §5 is a theorem about the present rules, and the text of the rule should still say it, as (higher) | "Settle chapter 8's multimap judgment" |
| 3 | One statement for all dimensions without an algorithm | done, §5.1 |
| 4 | Naturality and canonicity of §5 (§5.6) | canonicity: argued, `canonicity-new-kernel-assembled.md` §17 ("Settle what the surface may identify"), unread. Naturality (Theorem R): "Review the conservativity reduction proof" |
| 5 | Sheet §6 and chapter 9 | this thread, after 1 |
