# Check of Lemma Cyl (`kernel-soundness.md` §41, PR 1783)

*Thread "Check the strict inner interchange proof", 2026-12-22, at the coordinator's request. By hand, argument level. Nothing was run. The author of this check wrote the planar proof for a Π without cells (`kernel-soundness-40-check-2026-12-22.md` §4), which §41 generalises.*

## 0. Verdict

**Lemma Cyl holds, in every dimension, for contexts whose cells are all `inv`.** Loops, parallel cells, cells on identities, cylinders of cylinders and 3-cells give no counterexample. A closed formula for the operation spaces (§2) explains why, and it gives more than §41 uses.

**It does not finish the canonicity theorem.** Three things are needed around it:

| | Item | Kind |
|---|---|---|
| C1 | (SLOT-coh) has a second form, with *directed* cells on the spine (`slot-coherence.md` §2.3). Its heads need (HR) too, and neither §41 nor §2.5 covers them | **gap**. §4 has a sketch for the semantic half |
| C2 | The boundary of σ_c has to be defined for boundaries that contain heads | **gap in the definition**, repaired in §3 |
| C3 | "Exists and is unique exactly when S40's side condition holds over Cyl(Π)" | **replaced** by a statement that needs less (§2) |
| C4 | Heads whose output is a list object are not operations of O_Π | wording |

## 1. The proof, step by step

- **Step 1 holds.** In the category-of-operators form, Q^{[1]} is Fun(Δ¹, Q^⊗) restricted to the constant arrows of Δ^op. So a map O → Q^{[1]} is an arrow of maps O → Q. This gives Map(O ⊗ [1], Q) ≃ Map(O, Q^{[1]}). The statement about ∞-categories of algebras follows by putting Q^{[k]} for Q, because the cotensors by [1] and [k] commute.
- **Step 2 holds.** The attaching map Free(S^{d−2}·T) → O_Π may hit composites, and T may repeat colours. Neither matters, since the pushout is taken in Op.
- **Steps 3 and 4 hold.** The relative statement is right: a family of squares over D^{d−1}, given over S^{d−2} and with both ends given, is a d-disk attached along ∂(D^{d−1} × I). Nullary nodes are included. Their squares are e_y ∘ f₀ ≅ f₁.
- *One precision.* If Π makes a unary map invertible, the operad presented by the cells is not complete, and Op completes it. Operation spaces and algebras do not change, so nothing is affected.

## 2. A closed formula

**Proposition.** For every planar ∞-operad O, O ⊗ [1] ≃ O × [1]^⊔. So its colours are pairs (x, i), and

  (O ⊗ [1])((x₁, i₁), …, (xₙ, iₙ); (y, j)) ≃ O(x₁, …, xₙ; y) if every iₖ ≤ j, and is empty otherwise.

*Proof.* For symmetric ∞-operads this is Higher Algebra 2.4.3.18: Alg_{C^⊔ × O}(D) ≃ Fun(C, Alg_O(D)), the product taken over Fin_*. The published proof has a gap, and "On diagrams of algebras" (arXiv:2304.05796, Theorem 2.1.3) repairs it. Planar ∞-operads are symmetric ones over Assoc. Take the fibre over the structure map to Assoc on both sides. On the right it is the fibre over the constant diagram, so it is Fun(C, –) of the planar algebras. Put C = [1]. Operation spaces of the product are products, and [1]^⊔(i₁, …, iₙ; j) = ∏ₖ Δ¹(iₖ, j). ∎

With Lemma Cyl, this computes O_{Cyl(Π)}. It agrees with P in `slot-coherence.md` §2.5 when Π has no cells.

**What it gives.** Let c be a head over Π with type A. The boundary of its (HR) cell lies in O_{Cyl(Π)}(x⃗₀; y₁) ≃ O_Π(x⃗; y). Under this equivalence both ends of the cylinder become the same thing: e and all squares become identities, and c₀ and c₁ both become c. So:
- the boundary of the (HR) cell of c **always** has a filler, given by the identity on c, and naturally so;
- it is unique up to contractible choice if the component of O_Π(x⃗; y) that A lies in is contractible, which is what the side condition over Π is for.

So the soundness of (HR) cells needs the side condition over **Π** only. No soundness proof over Cyl(Π) is needed. What S40 still has to give is syntactic: the rule must accept the (HR) cell over Cyl(Π) whenever it accepts the head over Π.

## 3. The boundary of σ_c (C2)

§41 says that σ_c has "the cylinder of c's boundary" as its boundary. In Op this is determined. In the kernel it needs a definition, since the boundary of a 3-cell c consists of composite 2-cells, which can contain coherences and other (SLOT-coh) heads.
- **Definition.** Fix once, for the disk context with nodes g, h of profile T and cells up to dimension d, the type of σ. For c in Π, substitute into it the cylinders S_t of the terms t in c's boundary. Define S_t by recursion on t: a variable gives its square or filler, a composite gives the paste, and a head gives its own (HR) cell with the cylinders of its arguments substituted.
- *No circle.* The heads in c's boundary have smaller derivations than the entry c, and their (HR) cells live over cylinders of their own contexts.
- *Why a fixed choice is needed.* When c is a cell on identities, two natural ways to write the boundary can differ by a self-braiding, as ℓ does in `conservativity-reduction-check-2026-12-22.md` §1. The two contexts are then different, and only the one of the definition represents the attaching map of step 4.

## 4. Directed cells (C1)

**The gap.** §41's Scope says that directed cells on the spine are not covered, and gives as reason that §5.3 of the marked-gluing analysis asks for no lax squares. These are two different things. §5.3 excludes *directed squares*, i.e. lax transitions. It does not exclude heads over a Π with a *directed cell* α and invertible transitions. Such heads are in the kernel: ⟪L, α⟫ for a lax α, ⟪L, α ; β⟫ ≅ ⟪L, α⟫ ; ⟪L, β⟫, and the naturality of `nest` and `swap` in α. C5⁺ has a clause for every rule, so it needs their (HR) cells. Row 41 of §40 lists only the bare and `inv` forms, so its table has this gap as well.

**The semantic half extends.** *Sketch.* Replace a planar ∞-operad by a pair: a monoidal ∞-category 𝓜, and an (∞,ω)-category 𝓔 with the same objects, whose underlying ∞-category is 𝓜, on which 𝓜 acts by L ⊗ –. This is the structure that has ⟪L, α⟫ and not ⟪α, R⟫. The action is strictly natural in maps of L, because the Gray tensor is a functor of maps, so arbitrary legs e_l cause no directed interchange.
- *Step 1.* The cotensor uses arrows whose squares are invertible in every dimension. It is computed pointwise and preserves limits, so the left adjoint exists.
- *Step 4.* A directed cell of dimension d is a free family over the (d−1)-disk K, now an ω-category. An arrow is two functors K → 𝓔(a; a_y), K → 𝓔(a′; a′_y) and a *natural equivalence* between their images in 𝓔(a; a′_y). Given it on ∂K, an extension to K is one `inv` cell of dimension d + 1 between the two whiskered top cells, because a natural transformation is an equivalence when its components are.
- So Cyl(Π) has c₀ and c₁ directed and the filler σ_c **`inv`**. For α : g ⇒ h this is σ_α : s_g ; (α₀ ▹ e) ⇛ (e ◃ α₁) ; s_h, as before.

The filler for an operation-case head should again be the identity on c by the analogue of §2. That analogue is not proved here.

**The syntactic half is missing.** `slot-coherence.md` has no form that combines invertible squares with directed spine cells. The sentence at the end of its §2.3 combines directed cells with `inv` *nodes* only.

## 5. The tests

In each case the space of operations at (x⃗₀; y₁) was computed from the cells of Cyl(Π) and compared with O_Π(x⃗; y).

| Π | O_Π(x⃗; y) | Cyl(Π) at (x⃗₀; y₁) |
|---|---|---|
| a loop f : x → x | words fⁿ, discrete | words in f₀, f₁ with one e, modulo e f₀ ≅ f₁ e: one point for each n. The squares of fⁿ form a chain with n edges |
| parallel α, β : g ⇒ h | a circle | 4 vertices, 6 edges (s_g, s_h, and two copies each of α, β), 2 disks: a circle |
| the same, with a 3-cell α ⇛ β | a point | the disk times the interval, a point |
| a loop α : f ⇒ f | a circle | an annulus: 2 vertices, 3 edges, 1 disk: a circle |
| a 3-cell c : 1_f ⇛ 1_f | S² | S² ∨ S² with a 3-disk joining them: S² |
| α : 1_x ⇒ 1_x | the free monoid on a circle, ΩS² | ΩS² acting on both sides of e, with σ_α joining the actions: ΩS² |
| two profiles, e.g. T = (x, x; x) with one f | trees in f | the cube complexes of cuts, contractible for each tree |
| Cyl(Π) itself, whose squares and fillers are `inv` cells between composites | O_Π(x⃗; y), by the formula | O × ([1] × [1])^⊔, so again O_Π at (00 … ; 11). This is the next dimension of (HR) |

So Cyl does not create new loops and does not remove any. In rows 2, 4, 5 and 6 the component is not contractible, so a head over the *whole* context must be refused, before and after Cyl alike. This is a requirement on S40's side condition over Π.

An `inv` cell entered together with its inverses and laws adds only contractible data, so it gives the same O_Π as the marked cell alone.

## 6. The cone rule: where Φ(h) comes from (P1)

P1 of `brep-actions-r1-r4-l1-third-reading-2026-12-22.md` asks why Φ(h) acts on cones. The spec said "because θ is covariant in X". That is enough for the objects of θ and not for its arrows: for an arrow t : S(X) → S′(X) of θ it needs the naturality of t along h, for an arbitrary strong h.

**Answer:** the first of its two options. The rule and the notation use Φ(h) only on cones that factor through a leg, and there the naturality is derived.
- *Φ(rec_X)·π_G* uses the naturality of t along rec_X, which is ν_t (R3).
- *Φ(κ)·π_G* uses that ν_t at G followed by S(κ) is S′(κ), which is w at the single object S′ (R3, step 2).
- *Φ(h)·π_σ* for h : σ → τ: by u_σ, π_σ ≅ Φ(rec_σ)·π_G. So t[τ] ∘ S(h) ∘ S(rec_σ) ≅ t[τ] ∘ S(rec_τ) ≅ S′(rec_τ) ∘ t[G] ≅ S′(h) ∘ S′(rec_σ) ∘ t[G] ≅ S′(h) ∘ t[σ] ∘ S(rec_σ), by h ∘ rec_σ ≅ rec_τ and ν_t at τ and at σ.

The rule at Φ uses ν at the entries of Φ's diagram, and ν at S′ uses the rule at the single object S′. For a single object no arrow is involved, so there is no circle. The spec now says this.

## 7. Owners

- C1, both halves, and C3's syntactic statement: ledger E20. The formulation is with "Settle chapter 8's multimap judgment", the gluing with "Prove the whole kernel sound".
- C2 and C4: applied to §41 as a note in the same PR.
- P1: closed here.
