# Soundness of (nat) by contraction (`morphisms-by-contraction.md` §§2–4) in Cat_ω

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. Model: C (Loubaton's (∞,ω)-categories), and the same argument in D and in 𝒱^J. I searched for counterexamples at the edges of the side condition before writing the proof. Argument level.*

## Verdict

**The rule is sound, as stated.** The proof is the note's "Directly" paragraph (§4), made precise in §1 below. Of the five places named, two are counterexamples to variants that the rule does not allow:
- if morphisms had directed cells at the entries (§2.2);
- if the target were contravariant through a residual by a carrier (§2.1). The grammar of sheet §6 already excludes this, since a residual A\F takes A over Γ.

The other three (a directed result cell, first structures, and types that mention the cells of h) are fine. There are two write-ins, C-1 and C-2, and neither changes the rule.

| Edge | Verdict |
|---|---|
| The target mentions B (or τ) contravariantly | **excluded by the grammar, and needed** (§2.1, with a counterexample of the form μ(Y; B\Y ▸ Y)). The syntactic test agrees with semantic covariance, by induction on F (C-1) |
| h only lax, with directed cells at the entries | **counterexample** (§2.2). The rule holds because the sheet's morphisms have h_e of type ≡. If lax morphisms are ever added, (nat) by contraction must stay at the pseudo ones |
| The result cell is directed (→) | sound (§2.3) |
| First structures, and the dual | sound. The rule does not depend on first or last. The dual rule, along morphisms *into* τ, is also sound (§2.4), but it is not stated and not needed |
| The type mentions cells of h (ends with h_X, h_e) | sound (§2.5). The ban on h in the target T is stronger than needed (C-2) |
| Determination (§3.2 of the note) | sound: natural sections agreeing at the initial object are joined |

## 1. The proof

Let Γ be interpreted at a point of 𝒱 (for 𝒱^J, at each j, below). Fix σ, a structure of Δ on A.

1. **The coslice.** Let Str := Str_Δ, the (∞,1)-category of structures of Δ and their morphisms. A morphism has maps h_X at the carriers and cells h_e **of type ≡** at the entries, so it is a structure in Fun([1], 𝒱) (`reviews/first-or-last-structure-check-2026-12-23.md` §1). A structure of Δ^σ is an object (τ, h) of the coslice σ/Str. A morphism of structures of Δ^σ is a map g of σ/Str: g : τ → τ′ with g ∘ h ≃ h′, and σ and A fixed. The identity 1_σ is initial in σ/Str. This holds in any (∞,1)-category, so in particular in the core of maps of Str.
2. **The type is a functor.** Put F(τ, h) := the space of terms of C at (τ, h), which is the core of the hom of 𝒱 in which C lives. A map g : (τ, h) → (τ′, h′) acts by x ↦ (nat_b(g)) · T(g)(x) · (nat_a(g))⁻¹, where a and b are the ends of C.
   - T(g) exists because T is covariant in (B, τ) (C-1).
   - The sources are over Γ, so they do not move.
   - nat_a(g) and nat_b(g) are the naturality cells of the terms a and b along morphisms of Δ^σ. These are terms over Γ, Δ^σ, and Δ^σ is a signature of sheet §6: h_X : A → B and h_e an ≡-cell with ends in σ and τ. The cells are **of type ≡** because morphisms of Δ^σ are pseudo. So the inverse exists.
   - Coherence in composites of g is Theorem R's naturality: terms over a signature are functors Str_{Δ^σ} → 𝒱, compatible with the maps of homs.
   - For C a type of multimaps the action is x ↦ x ; T(g). For a cell of dimension k it is the same in the hom of the hom, at every level.
3. **Yoneda.** Sections of F over σ/Str are F(1_σ), by evaluation, since 1_σ is initial. Put p⟨h⟩ := F(h)(p), where h is the unique map 1_σ → (τ, h). Then (nat-β) is F(1) ≃ 1. That p⟨–⟩ is natural in (τ, h), which is what makes it a term over Δ^σ, is functoriality: F(g) F(h) ≃ F(g h).
4. **Stability under substitution in Γ.** Every step is uniform in the point of Γ.
5. **𝒱^J and D.** In 𝒱^J the coslice is taken in Str(𝒱^J), and T and the ends are pointwise. So F_J(h)(p) at j is F(h_j)(p_j). This is the Theorem R package, the present one for (nat) with the value at 1_σ prescribed, as the note says. In D the argument is the same, since D is an (∞,ω)-category with these structures.

This is the note's §4 "Directly". Its "new rule from the old" is step 2 written with the old nat_a(m) at the morphism m : 1_σ → h of Δ^σ-structures.

## 2. The edges

### 2.1 Contravariance in the target

*Counterexample to the variant.* Allow a residual by a carrier in a first source. Let Γ := (), A := ∅, Δ := (X), and so Δ^σ = (B, h : ∅ → B). Let T(B) := μ(Y; c : (B\Y ▸ Y)), the initial algebra of Y ↦ [B, Y].
- For B = ∅, [∅, Y] = ⊤, so T(∅) = ⊤.
- For B ≠ ∅, ∅ is an algebra, since [B, ∅] = ∅. So T(B) = ∅.

Take C := (⊤ ▸ T(B)). Then C[σ, 1] = (⊤ ▸ ⊤) is inhabited, while for B := ⊤ the type C[τ, h] = (⊤ ▸ ∅) is empty. So the side condition is needed in the form "**covariant with polarity**", and not only "B does not occur in a source of C".

*The sheet's grammar already has this polarity.* In F ::= K | X | μΔ′ | ∀Δ′, a carrier of Δ occurs:
- in a first Δ′, only in sources of its entries, which are positive for μ (a map S → S′ of sources gives μS → μS′);
- in a last Δ′, only in targets, which are positive for ∀;
- in a residual A\F, F/A or A\ᵐF, only on the right, because A is over Γ.

So the example above is not an expression of the sheet.

**C-1** (write-in for §2 of the note): "covariant in B" means F of sheet §6 at (B, τ). A one-line induction on F shows that it is semantically a functor on Str_{Δ^σ}. The base case is a carrier, and the steps are μ, ∀, N ×_P X and the residuals by objects over Γ. In the ∀ and μ cases, cell entries with ends that are terms over τ are moved by nat cells of type ≡, as in step 2. For N ×_P X with X → P an entry, use that g carries that entry with an ≡ triangle, and pull back along the fibration. The text "the test is syntactic" should cite this.

### 2.2 Lax morphisms

*Counterexample to the variant.* Let Δ := (X, f : X → X), and suppose a morphism could have a directed h_f : σ_f ; h → h ; τ_f. Take C := (A ▸ B) cells h ; τ_f → σ_f ; h. Its ends are terms over Δ^σ, and its target B is covariant. At 1_σ this is 1 ; σ_f → σ_f ; 1, which a unit coherence inhabits. But for A = B = ⟦D¹⟧ (objects 0 ≤ 1), σ_f := const 0, τ_f := 1 and h := 1, the lax cell const 0 → 1 exists and no cell 1 → const 0 does. So the rule would be false.

In the proof it fails at step 2: nat_a(g) is directed, so the action needs it in the wrong direction at one end. **The rule is sound because the sheet's morphisms have h_e of type ≡.** This should be said beside the rule. A future rule for lax morphisms would need C to be a functor on the lax coslice, which is not a syntactic condition on C of this kind.

### 2.3 A directed result

C of type a → b, of any dimension, gives F(τ, h) as the core of a hom. The action in step 2 uses only the ≡-cells nat_a and nat_b, not an inverse of the result, so → is as good as ≡. *Test:* Δ := (X, s, t : X → X, r : s → t) and C := (A ▸ B) cells h ; τ_s → h ; τ_t, with p := σ_r. Then p⟨h⟩ is σ_r ; h moved along h_s and h_t, which is h ◃ τ_r up to h_r. That is consistent.

### 2.4 First structures, and the dual

The proof uses only Str_Δ and its coslice, not whether Δ is first or last. For σ := μΔ, the initial structure, σ/Str ≃ Str, and the rule says that a cell given at the initial structure extends to all structures. That is the universal property again, and it is consistent with (lift) and (unit).

*The dual rule.* Let Δ_τ := (A, σ, h : σ → τ) be a generic morphism *into* a fixed τ, and C a type with target over Γ and sources covariant in A. Given p at 1_τ, it gives p⟨h⟩ for every h. This is sound by Yoneda with 1_τ terminal in Str/τ, since C is then contravariant in (σ, h). It is not on the sheet, and the note does not ask for it. The total dual D keeps the direction of maps, so it does not turn one rule into the other.

### 2.5 Types that mention the cells of h

- The ends of C may use h_X and h_e. These are entries of Δ^σ, so their nat cells along g are the structure maps of g (g ∘ h ≃ h′ and its cells). These are ≡, so step 2 applies.
- *Tests.* C := (⊤ ▸ B) cells τ_x → σ_x ; h, for Δ := (X, x : ⊤ → X), gives p⟨h⟩ = h_x⁻¹ after the unit. Determination at the pair σ_f ; h and h ; τ_f gives h_f. Both are consistent.
- **C-2.** The ban on h in the target T is stronger than step 2 needs. T(B) = Img(h) or the fibre ⊤ ×_B A of h over τ_x are functors on σ/Str. The ban is harmless, and it keeps the test syntactic, so no change is proposed.

## 3. Determination, §3.2 of the note

If t and t′ are terms of type C and q : t[1_σ] ≡ t′[1_σ], then the rule at the type t ≡ t′ gives t ≡ t′. Semantically these are two sections of F joined at the initial object, so they are joined. Each listed consequence holds by this:
- 1_A⟨h⟩ ≡ h_X;
- p⟨h⟩ ≡ p ; T(h);
- nat_d(h) ≡ h_d;
- pasting of nat over composites;
- T(h) ≡ 1_{T(A)}⟨h⟩.

## 4. Items

| Item | Owner |
|---|---|
| C-1 (the induction for the covariance test), and the sentence that morphisms are pseudo (§2.2), beside the rule | "Make the kernel uniform in CaTT style" |
| §7 of the note (structures in multimaps) | not read here |
