# Pointwise structures on cotensors, and uniqueness at every level

*2026-12-23, "Prove SUB's binder laws", for the first-or-last rule (`ad-hoc-primitives.md` §2.3, `rules-from-wanted-results.md` §6.2). Contractibility of the space of morphisms out of a first structure, and into a last one, rests on this lemma (`reviews/binder-and-one-rule-check-2026-12-23.md` §3.3). Argument level, unchecked.*

## 0. Summary

- **Lemma P** (§2): a structure σ on A gives a structure σ^K on the cotensor [K, A], for K a groupoid with a diagonal. Evaluation at a point of K is a morphism, and [K, h] is a morphism for a morphism h.
- **Proved here for signatures whose operations have one input from the sorts**, at any base and with any cells as entries.
- **For an operation with two or more inputs from the sorts**, such as (X, X ▸ X), the construction needs K ⊗ Y ≃ Y ⊗ K, natural in Y. For a groupoid K this comes from (C1′), the case n = 2 of (prod), through K ⊗ Y ≃ K × Y. I found no derivation without it (§3).
- **Uniqueness at every level** (§4) then follows from (uniq), or from (nat) and (unit), at level 0, applied to σ^{⟦Sⁿ⟧}.
- **Superseded for uniqueness.** `ad-hoc-primitives.md` §2.3 Lemma U gets uniqueness at every level from (nat), (unit) and the contraction of the coherence rule, with no structure on [K, A]. I checked it (`reviews/binder-and-one-rule-check-2026-12-23.md` §6.3). So uniqueness depends neither on Lemma P nor on (C1′). Lemma P stays a derived fact, with uses of its own: pointwise structures on [K, A], such as loops of models. Its dependence on (C1′) for operations with several inputs from the sorts (§3) is the finding worth keeping.

## 1. Setting

- Σ is a signature with sorts X (several allowed), each with a base B over Γ. Its entries are:
  - operations d : (S₁, …, Sₙ ▸ T), where the Sᵢ and T are `lim` expressions over the earlier entries;
  - cells r : u → v and r : u ≡ v, between terms whose types are such expressions.
- K is an object over Γ, and [K, A] is the cotensor, with W → [K, A] ↔ (W, K ▸ A). The map ! : K → ⊤ gives c_A : A → [K, A], the constant family.
- For a sort over B, the carrier of σ^K is [K, A]₀ := [K, A] ×_{[K, B]} B, taken along c_B. These are the families whose image in the base is constant, as in item 3 of `sheet-section-6-two-forms.md`.
- A **diagonal** on K is a map Δ_K : K → K ⊗ K with (! ⊗ 1) ∘ Δ_K ≡ 1 ≡ (1 ⊗ !) ∘ Δ_K, through I ≃ ⊤ by (A1), and with a cell of coassociativity.
  - For K free on ≡-data, such as ⟦Sⁿ⟧, a diagonal exists. A map out of K is a choice of ≡-data in K ⊗ K, and the generator e goes to (e ⊗ 0) ; (1 ⊗ e).
  - The cells of counit and coassociativity come from uniqueness out of K, since both sides are maps out of K that agree on generators up to a coherence.

## 2. Lemma P

> **Lemma P.** Let K be a groupoid with a diagonal. Suppose that every operation of Σ has at most one input from the sorts. Then each structure σ on A induces a structure σ^K on [K, A]₀. For each point k : ⊤ → K, ev_k : σ^K → σ is a morphism. For each morphism h : σ → τ, [K, h] : σ^K → τ^K is a morphism. These are natural in k and in h.

*Construction.* By recursion on a `lim` expression S, build a comparison χ_S : S([K, A]₀) → [K, S(A)]:
- *a sort:* the inclusion [K, A]₀ → [K, A];
- *an object C over Γ:* c_C;
- *⊤, a limit:* componentwise, since [K, –] preserves limits;
- *a cotensor C\F or F/C by C over Γ:* the swap of cotensors, [K, [C, F]] ≃ [C, [K, F]]. This is the first place that needs K ⊗ C ≃ C ⊗ K, and there C is over Γ (see §3).

χ is natural in A along maps over the base.

- *An operation* d : (S ▸ T), with one input from the sorts and the other inputs Cⱼ over Γ: d^K is
  ```
  S([K,A]₀) --χ_S--> [K, S(A)] --[K, d]--> [K, T(A)] <--χ_T-- T([K,A]₀)
  ```
  This needs χ_T to be invertible, or at least that the map lifts along it. χ_T is invertible for `lim` expressions whose constants C are groupoids, by the swap. For a general constant C in T, the composite lands in [K, C], and has to be read back through c_C. This works because the base part of the operation is constant: d° makes its value in C factor through the base, and on [K, A]₀ the base is constant.
- *A cell* r : u ⇒ v: [K, r], moved along the χ of its ends. Its ends are composites of operations, so their χ-images agree with u^K and v^K by naturality of χ, up to coherences.
- *ev_k is a morphism:* its cell at d is the naturality of χ at k : ⊤ → K. It is a coherence when χ is built from limits and constants.
- *[K, h] is a morphism:* its cell at d is [K, h_d], moved along χ.

∎ (argued)

## 3. Operations with several inputs from the sorts

For d : (S₁, S₂ ▸ T), d^K has to be a multimap ([K, S₁A], [K, S₂A] ▸ [K, TA]), that is, a multimap ([K, S₁A], [K, S₂A], K ▸ TA).

From d, ev and the diagonal one gets ([K, S₁A], K, [K, S₂A], K ▸ TA). To merge the two K's, one of them has to move past [K, S₂A]. That is a map K ⊗ Y → Y ⊗ K, which a planar multicategory does not have in general.

- *For a groupoid K, the mixed cells of K ⊗ Y are invertible.* A mixed cell over an invertible cell f of K is invertible, with its inverse built from the mixed cell over f⁻¹, by the relation for the mixed cell of a composite (the Gray relation γ_{f;g′} = γ_f pasted with γ_{g′}, and γ_1 = 1). In the kernel this is a coherence followed by (ind) along f ; f⁻¹ ≡ 1, and I expect it to be the "mixed cells over ≡-data" lemma of the core notes. So K ⊗ Y is P(K, Y), the tensor with its mixed cells inverted.
- *(C1′)* gives P(K, Y) ≃ K × Y ≃ Y × K ≃ P(Y, K) ≃ Y ⊗ K. Without (C1′) I see no map P(K, Y) → P(Y, K): it would be a multimap with its inputs exchanged.

So **Lemma P for all signatures holds given (C1′)**, as `rules-from-wanted-results.md` §7.1 states it: (prod) at n = 2. Lists, trees, ℤ and free monoids are signatures whose operations take two inputs from the sorts. They are covered only through this.

## 4. Uniqueness at every level

Let the first structure be (U, υ), and let h, h′ : υ → σ be morphisms.

- *Level 0:* (uniq), or (nat) at c := [X] with (unit).
- *Level 1:* let ℓ : h ≡ h be a loop of morphisms. Let K := ⟦S¹⟧, the free ≡-loop. By Lemma P, ℓ is a morphism ℓ̂ : υ → σ^K with ev_base ∘ ℓ̂ = h. Level 0 at σ^K gives a cell between ℓ̂ and the constant loop ĥ. At the base point that cell is a loop e : h ≡ h. On the loop it says ℓ ; e ≡ e ; 1, since both ends move by the same e. So ℓ ≡ 1. For parallel θ, θ′ : h ≡ h′, the composite θ ; θ′⁻¹ is a loop, so θ ≡ θ′.
- *Level n:* the same with ⟦Sⁿ⟧. A free n-loop that is freely homotopic to a constant one is trivial.
- *The last structure:* the same with the arrows reversed, using morphisms σ → υ and σ^K → υ.
- *Directed cells* between morphisms need [⟦Dᵏ⟧, A] with a directed K, which is not a groupoid. The swap of §3 fails there. This is (PW), as `sheet-section-6-two-forms.md` item 3 says.

**Without Lemma P.** The kernel can state uniqueness at every level instead:
```
(uniq_k)   θ, θ′ parallel k-cells of morphisms between the same structures, as in (lift)   ⟹   θ ≡ θ′, as cells of morphisms
```
This is the form of (LIFT) on cells that BREP had as (higher). It has no premise over a variable structure. It does not depend on (C1′), so it keeps uniqueness independent of the comparison rules. A second option is to state (nat) as natural in h at every level as well. That is longer, and gives the same.

## 5. Open

| Item | Owner |
|---|---|
| The invertibility of mixed cells over ≡-cells (§3), written as a kernel derivation | "Prove SUB's binder laws" (this thread), when the rule is encoded in `rocq/Core/` |
| χ at a cotensor by a constant C that is not a groupoid (§2) | this thread |
