# The kernel summary read by a newcomer, with one worked example per rule

*2026-12-23, by "Ask researchers for the smallest kernel", at the coordinator's request. Text: `spec/kernel-summary.md` on main after PR 3497. I read all of it as someone who knows CaTT, and tried to use each rule from its text alone. By hand, argument level. f ; g is f first.*

## Verdict

**Every example goes through, and one conclusion has no type on the sheet.** (unit) promises a cell for every entry of the signature, and only the cell at a carrier can be written from the text (R-1). The other points are wording (§3).

## 1. The examples

### Product, by (form), (lift), (unit) for a last structure

Δ = (W, a : W → A, b : W → B). Each entry has the one linear source W, so Δ is last.
- (form): P := ∀Δ with υ = (π_a, π_b).
- (lift) at σ = (V, f, g): [σ] has a map u : V → P and cells
  `[σ]_a : (1_V ; f)⟨u⟩ ≡ u ; π_a`, and the same for b.
- The β law f ≡ u ; π_a needs (1 ; f)⟨u⟩ ≡ f. This is (nat) at the type `p⟨h⟩ ≡ p`, which at h = 1 is (nat-β). It is allowed because A does not depend on the carrier.
- (unit) at the carrier: the map of [υ] is ≡ 1_P.

*Naturality square of pairing.* Let k : V′ → V. Then k is a morphism (V′, k ; f, k ; g) → (V, f, g), by the same step as for β. (nat) at the type `h ; [τ] ≡ [σ]` gives k ; ⟨f, g⟩ ≡ ⟨k ; f, k ; g⟩. The sources and the target P are over Γ, and at h = 1 it is a unit coherence. ✓

### ℕ, by the same rules for a first structure

Δ = (X, z : ⊤ → X, s : X → X). The targets are X, so Δ is first, and unbased.
- (lift) at σ = (B, b, g): a map r : ℕ → B with `z⟨r⟩ ≡ b` and `(1_ℕ ; s)⟨r⟩ ≡ r ; g`. At z the source ⊤ is over Γ, so nothing is composed. ✓
- The usual equations z ; r ≡ b and s ; r ≡ r ; g follow from p⟨h⟩ ≡ p ; h, by (nat) at that type.

*Naturality square of recursion.* For a morphism h : σ → τ, (nat) at `[σ] ; h ≡ [τ]` has source ℕ and target B. At h = 1 it is a unit coherence. ✓

*Naturality of a term,* c := s ; s. The type `c[σ] ; h ≡ h ; c[τ]` has the source A, which is over Γ, and the target B. At h = 1 it is a unit coherence. No clause looks inside c. ✓

### The lax square, by (tensor) and the case ⟦Dᵏ⟧ of (lift)

Ξ for (D¹, D¹) has 3 × 3 entries: four points, four arrows and one 2-cell. The coherence rule fixes the direction of the 2-cell, as in §2: from (first factor at 0, second moves ; first moves, second at 1) to the other route.
- *From a square to a multimap.* Four arrows of A and a cell between the two routes are a structure of Ξ. (lift) gives ⟦Ξ⟧ → A. The inverse from (tensor) gives ⟦D¹⟧ ⊗ ⟦D¹⟧ → A, so a multimap (⟦D¹⟧, ⟦D¹⟧ ▸ A).
- *Back:* restrict along the nine cells a₁ ⊗ a₂.
- *Both round trips* are ≡ 1, by Inv and by uniqueness of maps out of ⟦Ξ⟧. ✓

*Naturality square of a directed cell.* For α : f → g between maps B → C and an arrow x → y of B, the square is the operation case of the coherence rule over a tree with two vertices. ✓

### ΩS¹, by (effective) at ≡

- *The base.* The rule wants S = B ⊔_A C. Take B = C = ⊤ and A = ⊤ ⊔ ⊤. The sheet does not say that this is the circle μ(X, x, ℓ : x ≡ x). It is a short exercise in first structures.
- *The arity.* ℤ := μ(X, z : ⊤ → X, s : X → X, s invertible), in the notation of §6. F_B = F_C is ℤ → ⊤, a fibration since ⊤ is a groupoid. h is 1 on one point and s on the other, with the inverse data of s.
- *The conclusion.* A fibration E over S whose fibre at the point is ℤ, by the second part of the type. ✓
- *From here to ΩS¹ ≃ ℤ* one uses §11: transport gives x ↓ S → E, and (DESC-maps) with recursion on ℤ gives the inverse, as in `descent-and-what-it-gives.md` §4.1. ✓
- To write the term one needs the structure map q and its cells β. The sheet names them and does not write them (W-1).

### The remaining rules

| Rule | Example | Result |
|---|---|---|
| (coh′), (coh-β) | transport of d : P(u) along c : u ≡ y, and its value at refl | ✓ |
| (eqv) | s with its inverse on ℤ gives ℤ ≡ ℤ | ✓ |
| (lift), cones of operations | (A, B ▸ C) gives (B ▸ A\C), and evaluation returns it | ✓ |
| (prod) | n = 0: the unit is ⊤. n = 2: pairing (A, B ▸ A × B) | ✓ |
| (img) | g₀ : ⊤ → Core(L), with L a set | the core of the image is ⊤ ✓ |
| (cells) | the premise and the conclusion are Inv of definite maps | ✓ |
| `trunc n` | n = 0, −1, −2 give sets, propositions and ⊤ | ✓ |

## 2. A rule that cannot be applied from its text

**R-1. (unit) at an entry that is not a carrier has no stated type.** The sheet says that a conclusion that is a morphism "stands for one term for each carrier and each entry". For [υ] ≡ 1_υ this needs the notion of a cell between two morphisms, and it is not defined.

*Smallest example:* Δ = (X, x : ⊤ → X).
```
[υ]_x   :  υ_x⟨[υ]⟩ ≡ υ_x            (1_υ)_x  :  υ_x⟨1⟩ ≡ υ_x
```
The two cells have different ends, so `[υ]_x ≡ (1_υ)_x` is no type. One of them has to be moved along unit_X : [υ]_X ≡ 1. Here that is one instance of (ind).

*In general* the cell at e has to be moved along the cells at all earlier entries. This is not one contraction to (υ, 1_υ). After contracting, h_d becomes a coherence at refl, which is only ≡ to (1_υ)_d by (coh-β). So a definition has to go along the entries one by one. `ad-hoc-primitives.md` §2.3, Lemma U, step 2, met the same point.

*It is not only a matter of text.*
- The Rocq table has (unit) at carriers only: the row `s_unit` in `rocq/Core/Structures.v` returns nothing at any other entry.
- The cells at the entries carry information. Let Δ = (X, x : ⊤ → X, E : 1_X ≡ 1_X). If only the carrier is stated, unit_X may be any cell [υ]_X ≡ 1, for example the right one followed by E. Then [υ]_x, moved along it, differs from (1_υ)_x by the loop E at x, and no rule decides it. This is the defect that (nat-β) repairs for naturality.

*What to do.* Either define a cell of morphisms h ≡ h′ in §6, by recursion on the length of Δ, or find a form of (unit) that needs no such definition, as contraction did for (nat). I tried the obvious analogue, "what is given at 1_υ is given at [υ], for every type C over a morphism υ → υ". It is not enough by itself: for a constant C such as ℕ it produces a number that no rule compares with the given one.

*What it affects.* Uniqueness in §11 ("joined by a cell of type ≡, and so on at every level") is proved there at the carriers only. At the entries it rests on R-1.

## 3. Wording

*W-1 to W-9 are written in on the sheet. R-1 is ledger S117.*

- **W-1** (§7). Write out the structure map q : G_∼(h) → S, the leg m₀ and the cells β₀, β₁. Terms at → are in `reviews/decidability-one-descent-rule-reading-2026-12-23.md`. At ≡, q is the lift of (p_B ; ι_B, p_C ; ι_C, the cell of S), and β is its cell at each leg.
- **W-2** (§6, (nat)). Say after the rule that p⟨h⟩ ≡ p ; T(h) for a multimap p, and p⟨h⟩ ≡ p if the target of C is over Γ. A reader needs this at once to see f ≡ ⟨f, g⟩ ; π_a. It is now only in §11, *Determination*.
- **W-3** (§8, (tensor)). "The total cell of the chain of a₁, …, aₙ": *chain* was defined as a tree with one input. What is meant is the tree with the vertices a₁, …, aₙ, which have no inputs, under one vertex for the universal multimap. Also say that the Θᵢ are globular, since a pasting context may now be a planar tree.
- **W-4** (§6, *Instances*). In Hom_C(x, y) the sign ! is the map W → ⊤. It is not introduced, and a few paragraphs earlier ! is the morphism from a structure to the base.
- **W-5** (§6, *The full image*). "By (lift) at an arrow they are the disks ⟦Dᵏ⟧": that clause is gone. It should be (tensor). The same in §11 under (universal), where it is (lift→).
- **W-6** (§6, (nat)). "Or a linear one" can go: N ×_P X is a last structure with the carrier in its targets only, so it is covariant already.
- **W-7** (§6). Add the circle to the instances, as μ(X; x, ℓ : x ≡ x) and as the pushout that (effective) uses.
- **W-8** (§11, *map objects*). "(§6, (last))" names a rule label that no longer exists.
- **W-9** (§7, table). "h : j*E_B → k*E_C over A" includes a cell over A. Say so, since q uses it.
