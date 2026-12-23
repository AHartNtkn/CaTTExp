# Check: is the coherence rule closed under the mirror?

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request, after (effective) was stated for both sides of ⊗ (S125-G). Read against `spec/kernel-summary.md` §§2, 4, 5 and chapters 2 and 8. Argument level, except §3, which was also run.*

*Read by a second thread on the same day: it holds. `coherence-rule-mirror-second-reading-2026-12-23.md` adds the interchanger in the middle gap and in mixed gaps, and what the checker and Rocq do.*

## Verdict

**Yes, for the rule as §5 of the sheet states it.** The mirror image of every instance of (coh′) is an instance of (coh′), with the same case of SC. The image of (coh-β) is an instance, or the inverse of one, which is derived (§5).

**The sheet's §2 and one sentence of §5 needed a repair of wording.** §2 fixes the order Θ₁ ⊗ … ⊗ Θₙ and the direction of the interchanger. Both are right only for cells in the last gap. A map has two gaps, and in the first gap the order and the direction are the opposite ones (§4). Read literally, §2 with "no term has the reverse type" and §5 with "with one input … this is §2" contradicted §5's own rule for the input word. The rule itself does not change.

## 1. The mirror

M keeps objects and maps, and replaces each object X by X^op, with the cells of odd dimension reversed. A k-cell of X is a (k+1)-cell of the kernel, so M reverses the kernel's cells of dimension 2, 4, 6, …. On the syntax:

| Expression | Image |
|---|---|
| (X₁, …, Xₙ ▸ Z) | (Xₙ′, …, X₁′ ▸ Z′) |
| t →_g u, a type of k-cells, n inputs | u′ →_{n−g} t′ for k even, t′ →_{n−g} u′ for k odd |
| t ≡ u, k-cells | u′ ≡ t′ for k even, t′ ≡ u′ for k odd |
| Θ, of maps X → Y and cells above them | the same variables, with the ends of the even cells exchanged |

M is defined by recursion on expressions, so it commutes with substitution, and it keeps the list order of a context.

**Which duality the earlier reviews covered.** PR 3647 (`self-duality-new-rules-check-2026-12-23.md`) covers the *total dual* D, for the rules of S122–S124 only. D reverses the cells of every dimension above maps and keeps the order of inputs. (coh′) under D was read earlier, in PR 3160. For the mirror, PR 3647 has only its item A2, on (arrow). For (coh′) under the mirror there was one line in `kernel-soundness.md` S.3, without a proof. This note is that proof.

## 2. The input word

A vertex with n inputs and its shape in gap g goes to one with its inputs reversed and its shape in gap n − g. By induction on the tree, **w(MT) is w(T) reversed**, with each Θ_v replaced by Θ_v^op. Hence:
- the shapes stand together in w(MT) iff they do in w(T);
- if they stand after g of the n objects of w(T), they stand after n − g objects in w(MT). This is the gap in which M puts the type;
- a tree without shapes stays one without shapes, and (X⃗ ▸ Z) goes to its reversal;
- each vertex and edge is still used once.

Θ_v^op is again a globular pasting context, with its entries in another order (§4, second repair).

## 3. SC

**Lemma.** For augmented directed complexes with basis, a₁ ⊗ … ⊗ a_m ↦ a_m ⊗ … ⊗ a₁ is an isomorphism (K₁ ⊗ … ⊗ K_m)^op ≅ K_m^op ⊗ … ⊗ K₁^op that sends basis elements to basis elements.

*Proof.* Take m = 2, with a of degree p and b of degree q. The boundary of K^op is (−1)ᵏ∂ in degree k. On the left, ∂(a ⊗ b) becomes (−1)^{p+q}(∂a ⊗ b + (−1)ᵖ a ⊗ ∂b), which is sent to (−1)^{p+q} b ⊗ ∂a + (−1)^q ∂b ⊗ a. On the right, the boundary of b ⊗ a is (−1)^q ∂b ⊗ a + (−1)^q (−1)ᵖ b ⊗ ∂a. They are equal. The general case is by induction. ∎

So the total cell of the word goes to the total cell of the reversed word. If the total cell has odd dimension as a cell of the tensor, ∂⁻ and ∂⁺ are exchanged. That is exactly when M exchanges the ends of the type, since the kernel dimension is one more.

- *Operation.* ⟦s⟧ = ∂⁻τ_T and ⟦t⟧ = ∂⁺τ_T go to the same two equations over MT, for the exchanged or the kept type.
- *Coherence.* ⟦s⟧ = ⟦t⟧ and "each side uses every variable" are symmetric, and M keeps the variables. So →_g and ≡ both pass.
- *Values.* ⟦Mt⟧ = M⟦t⟧ by induction on t: a variable names its generator, an operation-case coherence the total cell, and a coherence-case one the common value. The values of maps are trees, which are reflected.

The converse holds as well, since M is an involution. So M neither gains nor loses an instance.

*Run (a throwaway script).* The lemma, and the exchange of ∂⁻ and ∂⁺ in every dimension, on 712 tensors, which are all tensors of at most three shapes among the globes of dimension ≤ 3 and the binary composites of 1- and 2-cells, up to total dimension 6, for op and for co. The statement about words, on 1791 trees with at most three vertices and every placement of shapes. No failure.

## 4. The interchanger, and the two repairs

Take α : f → f′ between maps x → y, and β : g → g′ between maps y → z.

| Gap of α and β | Word | Total cell |
|---|---|---|
| last | x, ⟦α⟧, ⟦β⟧ | (f ◃ β) ; (α ▹ g′) → (α ▹ g) ; (f′ ◃ β) |
| first | ⟦β⟧, ⟦α⟧, x | (α ▹ g) ; (f′ ◃ β) → (f ◃ β) ; (α ▹ g′) |

Both are the one statement "from the later factor of the word first to the earlier factor first". M sends the first row to the second: Mα : f′ → f and Mβ : g′ → g stand in the first gap, the 3-cell keeps its direction, and its source is (Mα ▹ g′) ; (f ◃ Mβ), which is the source in the second row for Mα and Mβ.

So in the first gap the interchanger points the other way. In terms of transformations, it is the naturality cell of an oplax transformation. In each gap the reverse direction is refused.

**Repair 1 (sheet §§2, 5, chapter 8).** §2 has to say that its formula for 𝔉(Δ) and its interchanger are those of the last gap, and that in the first gap the factors stand in the opposite order. §5's "with one input, T is a chain and this is §2" then holds for both gaps. Chapter 8 said that with one input all cells stand in the last gap. Its own rule for trees allows the first gap too. Without cells in the first gap the rule would not be closed under the mirror: chapter 2, §2.7 says rightly that {2, 4, 6, …} exchanges lax and oplax.

**Repair 2 (sheet §5).** The image of a pasting context has its entries in the same list order, but its canonical order may be another one. *Example:* x, y, f : x → y, z, g : y → z as cells inside a hom goes to f : y → x, g : z → y, and then the canonical list starts with z. Chapter 8 allows every order in which each entry follows the variables of its type, and ⊢ct says "in some order". The sheet did not say it for trees. The total dual needs it too.

## 5. Contraction and (coh-β)

- *Contraction.* An entry c : u ≡ y or c : y ≡ u may be contracted, so exchanging the ends of c changes nothing. "The one declared later is removed" uses the list order, which M keeps. refl_u goes to refl_{u′} literally, because it is a coherence at x ≡ x over a generic cell. So M(κ) is the κ of MΔ along the same set C, and M(Γ₀) is its Γ₀. Whether the rule applies is also unchanged.
- *The matching.* A[κ] = A₀[ρ] is an equation between expressions, and M commutes with substitution, so it is kept. This includes types A with other formers in them, as long as the image of each former is one fixed expression in the images of its parts. The pattern (Θ, A₀) consists of variables and coherences over patterns, for which the image is literal.
- *(coh′)* therefore goes to (coh′) at (MΔ, MA; C; MΘ, MA₀, Mρ).
- *(coh-β)* is a cell t ≡ u, where t and u are the same pair of terms formed over the image. If t is a k-cell, this is a (k+1)-cell. For k odd M keeps its direction, and the image is an instance. For k even, which includes maps (k = 0), M reverses it, and the image is the inverse of an instance. Inverses are coherences over (x, y, c : x ≡ y). The total dual has the same feature for every k. It is the comparison D2 of the reading of S.3.

## 6. What this gives

With (effective) at both sides, the one place that was still only asserted for the mirror is now proved. The group of symmetries of the coherence rule is {1, D, op, co}, where co is the mirror followed by D. The script covers co directly.

## Items

| Item | Status |
|---|---|
| Repair 1, repair 2 | applied to the sheet and to chapters 2 and 8 with this note. No rule changes |
| S.3, the line on (coh′) under the mirror | points here |
