# Gaps and invertible cells: the square □_t, and moving an invertible cell between gaps

*2026-12-23, ledger S101. By "Decide whether the kernel needs marks". Argument level. **Read once** (`reviews/spec-without-marks-final-reading-2026-12-23.md` §3): Lemma 1 and the three points of §3 are right. The lemma on inner gaps still needs a reader. Two points that came up when the kernel sheet was rewritten for the kernel without marks. Rule names are those of spec chapters 3 and 8.*

## 0. Result

1. **□_t for a gap can be written with primitive formers only.** The older text read it through the shape-pair row. That row is derived, and one of its derivations uses (C1′), whose statement mentions □_t. With the definition below there is no such circle.
2. **An invertible cell between multimaps can be moved from one gap to any other by (path) and (ind).** So (CEN), the clause of (SLOT-coh) that forgets the gaps of invertible entries, follows from the rest at every type where the clause for labelled entries does. At types with an earlier instance at a coherence it stays a rule.

## 1. The square

Let m : (X, ⟦D¹⟧, ⟦D¹⟧, Y ▸ Z), with X one object. Put Z′ := Z/Y. The right row of (BREP) gives m̂ : (X, ⟦D¹⟧ ▸ Z′/⟦D¹⟧). Let e^r : (Z′/⟦D¹⟧, ⟦D¹⟧ ▸ Z′) be the evaluation and η : 0 ⇒ 1 the generating arrow of ⟦D¹⟧. The action of a last slot on a directed cell gives

    α := m̂ ∘ ⟪X, η⟫ : m̂₀ ⇒ m̂₁ : X → Z′/⟦D¹⟧,
    λ := e^r ∘ ⟪Z′/⟦D¹⟧, η⟫ : e₀ ⇒ e₁ : Z′/⟦D¹⟧ → Z′.

**Definition.** sq(m) := α ⊗ λ, the Gray cell of chapter 2.

- *What it uses.* The right row, the clause of (SLOT-coh) for directed cells in last slots, and (coh). For □_t the two outer blocks of t are curried first, which uses both rows. The shape-pair row and (CONN) are not used.
- *Its value in the models.* m is a map X ⊗ D¹ ⊗ D¹ → Z′. The faces of α ⊗ λ are the four composites m̂ᵢ ; e_j = m(–, i, j). The Gray cell is by definition the image of the generating square of D¹ ⊗ D¹ under (α, λ), and the evaluation turns that back into m. So sq(m) is the image of the generating square under m.
- *It agrees with `ps`.* For a cell t between maps B → C, chapter 3 puts □_t := ev_B ⊗ t. This is the case where the first slot comes from the source and the second from t itself.

**Lemma 1 (cutting).** Let h : X₁ → X and k : Y₁ → Y. Then sq(m ∘ (h, –, –, k)) is joined to sq(m) cut along h and k.

*Argument.* At h: α of the cut map is h ; α by (SLOT-coh), and (h ; α) ⊗ λ is h ▹ (α ⊗ λ) by (coh). At k: let k* : Z/Y → Z/Y₁ be the map that k induces, and k*/⟦D¹⟧ the map on cotensors. By β of the right row, m̂ of the cut map is m̂ ; k*/⟦D¹⟧, and (k*/⟦D¹⟧) ; λ₁ is λ ; k*. The Gray cell of α whiskered by a map with λ₁ is the Gray cell of α with that map whiskered with λ₁, by (coh). So the square is (α ⊗ λ) ; k*. ∎

Lemma M of chapter 8 §8.1 needs no more than this: it cuts □_t along X → A/⟦D¹⟧ and Y → ⟦D¹⟧\W.

**Lemma 2 (the older reading).** Once the shape-pair row is derived, sq(m) is joined to the restriction of m along σ_□ : D² → D¹ ⊗ D¹.

*Argument.* Both are natural in Z′ by the argument of Lemma 1, so it is enough to compare them at the universal m, the pairing (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧ ⊗ ⟦D¹⟧). There both are cells with the four generating faces that map to the generating square of the free object, and that object's cells with a given full boundary are joined by (INIT). ∎ No rule uses Lemma 2.

## 2. Moving an invertible cell between gaps

**The type has no gap.** For parallel multimaps a, b : (X₁, …, Xₙ ▸ Z) there is one type a ≡ b. In the models it is a space of paths in the core of the multimap object. An arrow a → b has a gap g, since it is a cell at a shape input ⟦D¹⟧ in gap g. Write a →_g b for the type of these arrows. For c : a ≡ b put

    |c|_g := ind(a →_g b; 1_a; b, c),        Inv_g(θ) := (c : a ≡ b, d : |c|_g ≡ θ).

**(path) at a gap.** The witness `data` is stated for arrows in the last gap only. In an inner gap s ; t is not a term, since (SLOT-coh) takes directed cells in last slots. The other gaps follow:

> **Lemma (inner gaps).** Let θ : a →_g b be an arrow (L, ⟦D¹⟧, R ▸ Z) whose currying θ̂ : (L, ⟦D¹⟧ ▸ Z/R) has inverse data. Then there are c : a ≡ b and d : |c|_g ≡ θ.

*Argument* (from `reviews/spec-without-marks-final-reading-2026-12-23.md` §2, which found that the first version of this note had no term for the premise). (path) at θ̂ gives p : â ≡ b̂ with |p| ≡ θ̂. Let U(x) := e^r ∘ ⟪x, R⟫. (ind) on p gives U(p) : U(â) ≡ U(b̂) with |U(p)|_g ≡ U(|p|) ≡ U(θ̂). β of the right row gives U(θ̂) ≡ θ over the multimap type of θ. Move the pair (U(p), its comparison) along β by (ind), at the motive x ↦ (c : x₀ ≡ x₁, d : |c|_g ≡ x), with x₀, x₁ the faces of x. ∎

*Soundness of the result.* The walking invertible arrow E¹ is contractible, so L ⊗ E¹ ⊗ R ≃ L ⊗ R for all L and R. So an invertible θ in any gap is a path from a to b.

*Two types.* In d the type is a →_g b, with the ends fixed. β is over the multimap type, with the ends free. The two must be kept apart: in S¹ the loop and the identity are joined over the second and not over the first.

**Proposition 3 (transport).** For θ : a →_g b with (c, d) : Inv_g(θ), the cell θ^{g′} := |c|_{g′} : a →_{g′} b is invertible, with (c, refl) : Inv_{g′}(θ^{g′}). Moving back gives θ up to d. Any two choices of (c, d) give joined results.

*Proof.* The first two statements are the definitions. Inv_g(θ) is a property, by the argument of chapter 3 for the last gap, which uses only (ind), (path) and `data`. ∎

For a higher cell θ whose boundary contains invertible arrows in gap g, move the boundary first. By (ind) at those arrows one may take them to be identities, and then Proposition 3 applies one dimension higher.

**Proposition 4 ((CEN) from the rest).** Let Π be a planar context with labelled cells in any gaps, and A a type over Π whose heads are bare, or of the `inv` form at cell variables (`hr-without-a-rule.md` §2.8). Then the instance of (SLOT-coh) at A, with the gaps of labelled entries forgotten as (CEN) allows, is given by the bare rule over Π₀ and (ind).

*Argument.* This is Claim 4.1 of `kernel-without-marks-rules.md` with one change. There a labelled z : x → y comes in a group (y, z, c : x ≡ y, d : |c| ≡ z). Here z is in gap g and d has type |c|_g ≡ z. The group is contractible all the same, with centre (x, 1_x, refl, comp): use (ind) at d and then at c. After all groups are contracted, a labelled cell in any gap is an identity in that gap, and an identity in a gap is an identity coherence that leaves no trace in the forest. So the condition of (CEN), equal forests after the gaps of labelled entries are forgotten, becomes the condition of the bare rule over Π₀. ∎

**What stays open.** A type such as the pentagon contains an associator in a slot, which is an earlier instance at a coherence and not at a variable. For those the clause stays in (SLOT-coh). (β at the second gap, and the transport of β that `residual-beta-gap.md` §3 uses, are instances of Proposition 3 and do not need the clause.)

## 3. What to check

1. Lemma 1 at k, the whiskering step.
2. The soundness of `data` at a middle gap: that the homs in which the inverses live have the slot at one end after currying.
3. Proposition 4: that an identity in a gap leaves no trace in the forest.
