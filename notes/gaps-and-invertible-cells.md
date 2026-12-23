# Gaps and invertible cells: the square □_t, and moving an invertible cell between gaps

*2026-12-23, ledger S101. By "Decide whether the kernel needs marks". Argument level. **Read once** (`reviews/spec-without-marks-final-reading-2026-12-23.md` §3): Lemma 1 and the three points of §3 are right. The lemma on inner gaps still needs a reader. Two points that came up when the kernel sheet was rewritten for the kernel without marks. Rule names are those of spec chapters 3 and 8.*

## 0. Result

1. **□_t for a gap can be written with primitive formers only.** The older text read it through the shape-pair row. That row is derived, and one of its derivations uses (C1′), whose statement mentions □_t. With the definition below there is no such circle.
2. **An invertible cell between multimaps can be moved from one gap to any other by (path) and (ind).** So the clause (CEN) of (SLOT-coh), under which labelled entries could stand at any gap, had no use left, and it is no longer in the kernel (spec §8.0 item 3).

*Checked:* `reviews/gaps-and-invertible-cells-check-2026-12-23.md`. Its corrections are in the text. It refuted a former Proposition 4, by which (CEN) in full would follow from the rest at types with bare heads.

## 1. The square

Let m : (X, ⟦D¹⟧, ⟦D¹⟧, Y ▸ Z), with X one object. Put Z′ := Z/Y. The right row of (BREP) gives m̂ : (X, ⟦D¹⟧ ▸ Z′/⟦D¹⟧). Let e^r : (Z′/⟦D¹⟧, ⟦D¹⟧ ▸ Z′) be the evaluation and η : 0 ⇒ 1 the generating arrow of ⟦D¹⟧. The action of a last slot on a directed cell gives

    α := m̂ ∘ ⟪X, η⟫ : m̂₀ ⇒ m̂₁ : X → Z′/⟦D¹⟧,
    λ := e^r ∘ ⟪Z′/⟦D¹⟧, η⟫ : e₀ ⇒ e₁ : Z′/⟦D¹⟧ → Z′.

**Definition.** sq(m) := α ⊗ λ, the Gray cell of chapter 2.

- *What it uses.* The right row, the clause of (SLOT-coh) for directed cells in last slots, and (coh). For □_t the two outer blocks of t are curried first, which uses both rows. The shape-pair row and (CONN) are not used.
- *Its value in the models.* m is a map X ⊗ D¹ ⊗ D¹ → Z′. The faces of α ⊗ λ are the four composites m̂ᵢ ; e_j = m(–, i, j). The Gray cell is by definition the image of the generating square of D¹ ⊗ D¹ under (α, λ), and the evaluation turns that back into m. So sq(m) is the image of the generating square under m.
- *It agrees with `ps`.* For a cell t between maps B → C, chapter 3 puts □_t := ev_B ⊗ t. This is the case where the first slot comes from the source and the second from t itself.

**Lemma 1 (cutting).** Let h : X₁ → X and k : Y₁ → Y. Then sq(m ∘ (h, –, –, k)) is joined to sq(m) cut along h and k.

*Argument.* The comparisons are over multimap types and hold up to boundary comparisons. At h: α of the cut map is h ; α by the cut of the right row and (SLOT-coh), and (h ; α) ⊗ λ is h ▹ (α ⊗ λ) by (coh). At k: let k* : Z/Y → Z/Y₁ be the map that k induces, and k*/⟦D¹⟧ the map on cotensors. By the cut of the right row, (GB-cut_r), m̂ of the cut map is m̂ ; k*/⟦D¹⟧. By its β, (k*/⟦D¹⟧) ; λ₁ is λ ; k*. The Gray cell of α whiskered by a map with λ₁ is the Gray cell of α with that map whiskered with λ₁, by (coh). So the square is (α ⊗ λ) ; k*. ∎

Lemma M of chapter 8 §8.1 needs no more than this: it cuts □_t along X → A/⟦D¹⟧ and Y → ⟦D¹⟧\W.

**Lemma 2 (the older reading).** Once the shape-pair row is derived, sq(m) is joined to the restriction of m along σ_□ : D² → D¹ ⊗ D¹.

*Argument.* Both are natural in Z′ by the argument of Lemma 1, so it is enough to compare them at the universal m, the pairing (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧ ⊗ ⟦D¹⟧). There both are cells with the four generating faces that map to the generating square of the free object, and that object's cells with a given full boundary are joined by (INIT). ∎ No rule uses Lemma 2.

## 2. Moving an invertible cell between gaps

**The type has no gap.** For parallel multimaps a, b : (X₁, …, Xₙ ▸ Z) there is one type a ≡ b. In the models it is a space of paths in the core of the multimap object. An arrow a → b has a gap g, since it is a cell at a shape input ⟦D¹⟧ in gap g. Write a →_g b for the type of these arrows. For c : a ≡ b put

    |c|_g := ind(a →_g b; 1_a; b, c),        Inv_g(θ) := (c : a ≡ b, d : |c|_g ≡ θ).

It starts from the identity 1_a in gap g. The kernel has it as a term in every gap.

**(path) at a gap.** The witness `data` is stated for arrows in the last gap only. In an inner gap s ; t is not a term, since (SLOT-coh) takes directed cells in last slots. The other gaps follow:

> **Lemma (inner gaps).** Let θ : a →_g b be an arrow (L, ⟦D¹⟧, R ▸ Z) whose currying θ̂ : (L, ⟦D¹⟧ ▸ Z/R) has inverse data. Then there are c : a ≡ b and d : |c|_g ≡ θ.

*Argument* (from `reviews/spec-without-marks-final-reading-2026-12-23.md` §2, which found that the first version of this note had no term for the premise). (path) at θ̂ gives p : â ≡ b̂ with |p| ≡ θ̂. Let U(x) := e^r ∘ ⟪x, R⟫. (ind) on p gives U(p) : U(â) ≡ U(b̂) with |U(p)|_g ≡ U(|p|) ≡ U(θ̂). β of the right row gives U(θ̂) ≡ θ over the multimap type of θ. Move the pair (U(p), its comparison) along β by (ind), at the motive x ↦ (c : x₀ ≡ x₁, d : |c|_g ≡ x), with x₀, x₁ the faces of x. ∎

*Soundness of the result.* The walking invertible arrow E¹ is contractible, so L ⊗ E¹ ⊗ R ≃ L ⊗ R for all L and R. So an invertible θ in any gap is a path from a to b.

*Two types.* In d the type is a →_g b, with the ends fixed. β is over the multimap type, with the ends free. The two must be kept apart: in S¹ the loop and the identity are joined over the second and not over the first.

**Proposition 3 (transport).** For θ : a →_g b with (c, d) : Inv_g(θ), the cell θ^{g′} := |c|_{g′} : a →_{g′} b is invertible, with (c, refl) : Inv_{g′}(θ^{g′}). Moving back gives θ up to d. Any two choices of (c, d) give joined results.

*Proof.* The first two statements are the definitions. Inv_g(θ) is the fibre of |–|_g : (a ≡ b) → (a →_g b) over θ. Currying R gives equivalences of a ≡ b with â ≡ b̂ and of a →_g b with â → b̂ in the last gap, which commute with |–| by the lemma. So this fibre is equivalent to the one over θ̂, which is a property by chapter 3. ∎

For a higher cell θ whose boundary contains invertible arrows in gap g, move the boundary first. By (ind) at those arrows one may take them to be identities, and then Proposition 3 applies one dimension higher.

**What does not follow.** (CEN) in full, for a type with labelled entries in inner gaps, is not derived this way. Contracting a labelled z in gap g by (ind) leaves f ∘ ⟪L, |refl|_g, R⟫, an identity arrow in an inner slot, and the bare rule does not accept that. It would, with the convention that an identity in any gap is read as its node in the forest, which is sound by the free-model argument of `kernel-without-marks-rules.md` §4. No derivation needs such a type (`reviews/derived-rules-without-marks-check-2026-12-23.md` §1).
