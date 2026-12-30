# Review of `inert-maps-and-directed-attachments.md` (S197)

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Read: §§1 to 5 in the version of PR 4651, with Proposition 6 and Theorem 7. Argument level: nothing was formalized or run.

**Verdict: Theorems 1 to 5 and 7 and Proposition 6 hold. I found no false theorem.** Two proofs need a repair before they are complete: one step of the lemma on composites (I-1), and the construction in Proposition 6 (I-2, I-3). One remark after Theorem 3 is false as stated (I-4). No step rests on arXiv:2612.47110.

## 1. Findings

**I-1. The lemma on composites uses a splitting that is not proved or cited** (§1). "P is composite. Then P = P₁ ⊔_Q P₂" says two things: that the total cell splits, and that P is the *pushout* of the two parts over their common boundary.
- The second needs that P₁ and P₂ share no cell outside Q. Statements of this kind are where the older theories of pasting diagrams had errors, so it needs a source or a proof.
- "Loop-free" should be "strongly loop-free" (with a unital basis). Steiner's result that the class is closed under ⊗ is for that one (arXiv:math/0403237, Example 3.10), and so is Campion's site (arXiv:2311.00205, Example 3.2).
- *A route without the general lemma.* The proof only uses D¹ ⊗ Dᵏ and D¹ ⊗ (Dᵏ ⊔ Dᵏ). Loubaton's formula writes [C,1] ⊗ [1] as the colimit of [1] ∨ [C,1] ← [C ⊗ {0},1] → [C ⊗ [1],1] ← [C ⊗ {1},1] → [C,1] ∨ [1] (arXiv:2406.05425, Prop. 2.3.1.10). The class 𝓛 is closed under suspension, since suspension permutes the generators.
  1. For a generator s = Σt, the map s ⊗ [1] is a colimit of [1] ∨ Σt, Σ(t ⊗ [1]) and Σt ∨ [1], so it is in 𝓛 by induction.
  2. For D¹ → D⁰ it is a colimit of collapses.
  3. The composite cell Dᵏ⁺¹ → Dᵏ ⊗ [1] is Σ of the one below, followed by a pushout of two maps ∇. So it is in 𝓛 by induction.
  4. For ∇₀ₖ, use the cancellation of the note. The composite cell of (Dᵏ ⊔ Dᵏ) ⊗ [1], glued along a point, is one composition along dimension 1 of two whiskered cells. I checked this for k = 1 and only sketched it for larger k.

  The factor D¹ is on the other side here. The dualities exchange the sides and permute the generators.

**I-2. Proposition 6 does not say what 𝒟 is** (§4.1). "The object of families over Aᵒᵖ" reads as a universe, and the kernel has none. A small one is enough, and our notes have it.
- Take the category of fibres of the family x ↦ ∫(Hom_A(–, x) ⊔ ⊤) over Core(A), together with A itself (`directed-classifier.md` Theorem 1). Take its slice over A, as in Theorem C of `segal-families-by-modules.md`.
- Choose the arrows that preserve cartesian lifts and the summand ⊤ (`objects-from-homs.md` Theorem A). Preserving the summand is a property, because the maps from ⊤ to the summand ⊤ are one point.
- The map κ_W then comes from Theorem 2 of `directed-classifier.md`, which holds over any base W. Its condition holds: the fibre at y is Hom_{W⁰}(–, y) ⊔ ⊤, and every object of W is in W⁰.

**I-3. Z(u) is not the pushforward of families** (§4.1). The pushforward u_! of the constant family ⊤ is not ⊤ in general. Over a′ it is the classifying space of the arrows from a′ to objects u(a). *Example:* for u : ∅ → ⊤ it is ∅. So u_!(Hom_A(–, x) ⊔ ⊤) is Hom_{A′}(–, u x) ⊔ u_!⊤. The right map is the pushforward of *pointed* families: u_! followed by the pushout along u_!⊤ → ⊤. This is left adjoint to restriction on pointed families, and it gives Hom_{A′}(–, u x) ⊔ ⊤. Steps 2 and 3 hold with it.

**I-4. "The unlabelled arrow entries can be ignored" is false for a general signature** (§3). Theorem 3 is about arrows attached *last*. *Counterexample:* one point x with arrows f, g, h : x → x and entries f ; g ≡ 1 and h ; f ≡ 1. The result is S¹, whose core has ℤ many loops. The arrow entries cannot be dropped, because the entries of type ≡ mention them. The last sentence of that paragraph, that a new invertible cell needs an entry of type ≡, is right. The example with ℤ many objects is right too.

**Small points (I-5).**
- *Theorem 4 step 3.* Degrees add for composition along dimensions below k. Along dimension k or above, the two cells have the same degree. The conclusion does not change.
- *Theorem 4, Corollary.* "Attaching cells above dimension j changes no j-cell" is Theorem 4 at the higher k: every cell below k has degree 0. Say so.
- *Theorem 5.* S has to contain the boundaries of its cells, as Theorem A_k needs. If the source of an entry is not a groupoid, "the cells of every entry" includes the cells over the higher cells of the source.
- *Proposition 6 step 3.* The comparison is a map of families over W. That is why it is invertible when it is so at each point. For a lax transformation it would not follow.
- *Theorem 7 step 1.* (DESC) is stated for gluing along an arrow or an invertible cell. The case of a 2-cell needs a line: D² is the square with two sides collapsed, and a family over the square is a map of families over the arrow that need not preserve lifts.

## 2. What I tried, and why it holds

**Theorem 1.**
- *Conduché gives the entries.* The two facts about composite cells hold in chain complexes: D¹ ⊗ ∇ sends the top cell e ⊗ d to e ⊗ (d₁ + d₂), which is the total cell, and D¹ ⊗ (collapse) sends it to an identity. Cancellation then applies.
- *The entries give Conduché.* The set of generators is closed under D¹ ⊗ – up to colimits, because Dᵐ ⊗ – preserves colimits. In step 3, collapsing the parts over 0, 2 and then 1 gives ∇₀ₖ and not another map, by the same count of top cells.

**Theorem 2, step 2.** This was named as the first place to attack. It holds.
- *Yoneda with a parameter.* T(b p) is a pullback of a cotensor along a constant map, so the free fibration on a constant map H → B is the cartesian product H × T(b p), for any object H. So maps of fibrations H_n(a p) × T(b p) → F_B are maps H_n(a p) → F_B(b p), with all their cells.
- *The square.* (DESC-maps) at → asks for one cell of type ≡ between two maps out of P ×_a E_B. Since E_B is a coproduct, this is one equation for each n, and it fixes h_{n+1} and nothing else.
- *All n at once.* The families (h_n) with their equations form a contractible object by induction on ℕ, because each h_{n+1} together with its cell is contractible over h_n.
- P must be a groupoid here. The theorem says so.

**Theorem 3.** Monic on cores by the summand H₀, and surjective by (img). Both steps hold.

**Theorem 4.** I checked that ⊤ → 𝔹ᵏℕ is orthogonal to both kinds of generators in every dimension, also above k. A cell above k that contains some e ⊗ top has a k-dimensional source of positive degree, by the same orthogonality. So the part of degree 0 is Dᵐ ⊗ ∂Dᵏ.

**Theorem 5.** q is monic because an invertible arrow is a transported identity, so S contains it. Then r ; q ≡ 1 makes q invertible.

**Proposition 6.**
- *In the model* the right adjoint exists, because ⊤ → 𝔹Bool is discrete Conduché, and Z(A) is it: over the arrow 1 its arrows are the maps from two points to A.
- *κ of Z(A) is the identity.* Hom_{Z(A)}(x, y) is y(x) by the Yoneda lemma, naturally in both. Its part of degree 1 is already ⊤, so the collapse does nothing.
- *Maps over 𝔹Bool* have no extra data: 0 is the only invertible degree, so maps W → 𝔹Bool form a set.
- *Z_B(T) is a fibration.* Precomposition with a lift of degree 0 is the comparison of T on the part of degree 0, and the identity comparison of B on the part of degree 1.

**Theorem 7.**
- *Step 2.* W = Z_B(F)(a p) × ⟦D¹⟧ gets the degree "deg z or deg t". Its part of degree 0 is the two ends. So α_p exists, is unique, and has the right ends, because Z(f_!) is the transport of Z_B(F). The product is × and not ⊗, since a fibration over an arrow is a mapping cylinder for ×.
- *The map E → 𝔹Bool.* It needs a transformation from the identity of 𝔹Bool to itself with component 1. It is natural because "or" is commutative.
- *Step 5.* Both maps keep α, because cells between maps out of W are fixed by their two ends. This is the step that makes the inclusion monic, and I found no gap in it.

## 3. The outside results

| Used for | Source | Independent of 2612.47110, and says what is needed? |
|---|---|---|
| Discrete Conduché maps; pullback along them preserves colimits | Loubaton, arXiv:2406.05425, Def. 2.2.2.2 and Thm 2.2.2.10 | Yes. I read the statements and the proof of Lemma 2.2.2.3, which is a composite lemma for shapes in Θ |
| Discs are retracts of cubes | Campion, arXiv:2209.09376, (4.4). The note cites no source and should | Yes |
| The formula for [C,1] ⊗ [1], in the repair of I-1 | Loubaton, arXiv:2406.05425, Prop. 2.3.1.10 | Yes |
| ⊗ and the strict free object on a diagram | Campion, arXiv:2311.00205; Steiner, arXiv:math/0403237 | Yes, for strongly loop-free diagrams (I-1) |
| P = P₁ ⊔_Q P₂ | none cited | **Missing** (I-1) |

I read the statements used and not every proof behind them.

## 4. Standard 14, and S196

No rule is proposed, and none is needed. I agree that inert maps are a definition.

*A route for S196 that the note does not mention.* It says that for j ≥ 2 there is no target in which the homs Z_{j−1}(Hom_A(x, x′)) are monic. Theorem C of `segal-families-by-modules.md` needs no such target: it makes an object from a Segal family. The candidate is X₀ = Core(A), with X_n the product of the Z_{j−1}(Hom_A(x_{i−1}, x_i)). Composition exists by the universal property: over "d₁ or d₂" the part of degree 0 of the product is the product of the parts of degree 0. What has to be shown is that this is one family over Δ, with all its coherence. I have not tried that.
