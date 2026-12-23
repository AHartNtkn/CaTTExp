# Second reading of `descent-from-algebras.md`

*2026-12-23, thread "Check kernel derivations and research answers", at the author's request. By hand, argument level. It reads the version on main after PRs 2894 and 2901, and the first check `reviews/descent-from-algebras-check-2026-12-23.md` ("Find unbiased rules for the kernel"). Asked: (i) the lemma that α ∘ Tα ≡ α ∘ μ follows from i; (ii) cells between maps of fibrations as maps into E′^{Dᵏ}; (iii) §3.2, that is (DESC-po), (DESC-lax) with an arbitrary h, the orientation of S ⊗ ⟦D¹⟧, and the sketch that the general colimit follows by attaching cells. The universality lemma and the circle test that this reading uses are in `archive/descent-universality-and-circle.md`.*

## 0. Verdict

| # | Point | Verdict |
|---|---|---|
| (i) | α Tα ≡ α μ from (α, o, a, t, i) | **holds.** The two cells are identified below. m ∘ n is invertible *as a cell*, not only at components, because the uniqueness it uses is stated on families |
| (ii) | a k-cell of Fib(X) is a map of fibrations E → E′^{Dᵏ} | **holds**, for cells over X (vertical). The pointwise α needs only the constant map [⟦D¹⟧, X] → [⟦Dᵏ⟧, [⟦D¹⟧, X]], not an exchange of two cotensors. A caution for cells over a non-identity base cell is in §2 |
| (iii)a | (DESC-po) | **holds**, citation level. One wording in the list of pushouts should change (§3.1) |
| (iii)b | (DESC-lax) with h arbitrary | **holds, and h must be arbitrary.** The orientation is right: S ⊗ ⟦D¹⟧ with S on the left classifies lax transformations, and an arbitrary map over S produces exactly the lax naturality cell (§3.2). Citation level in (∞,ω) by Loubaton, Thm 4.1.4.2 with Cor. 4.1.4.3, not a sketch |
| (iii)c | levels k ≥ 1 | **hold.** One clarification: the invertible cell σ : θ₁ h ≅ h′ θ₀ in a map of descent data is *data*. It is not a canonical comparison (§3.3) |
| (iii)d | the general row by attaching cells | **one error in the sketch.** A labelled cell is not attached along ∂Dⁿ × X → Dⁿ × X: that pushout attaches a non-invertible cell. Attach the walking invertible cell, or attach Dⁿ and then localise, which is one more (DESC-po). With that fix the plan is right, and it is still to be written out (§3.4) |
| new | universality and (coll) | **universality is a lemma** of (DESC-po) and (DESC-lax), for pseudo pushouts (`archive/descent-universality-and-circle.md` §1). It uses the arbitrary h in an essential way: the map E → S × Z is not a map of fibrations. The total space of (DESC-lax) as a collage, and hence (coll), is not reached by the same argument and stays open |
| new | ΩS¹ ≃ ℤ | **holds**, from (DESC-po) at levels 0, 1 and 2, the free fibration, and INIT for ℤ. No universality and no (DESC-lax) are needed (`archive/descent-universality-and-circle.md` §2) |
| §4 | citations | Loubaton Thm 3.2.2.24 is a characterization of left cartesian fibrations, not straightening. The straightening is Thm 4.1.4.2 and Cor. 4.1.4.3 (§3.5) |

## 1. (i): α Tα ≡ α μ

Write a point of T T E as ((e, f), g), with f : p e → x and g : x → x′. Then μ sends it to (e, g f), and Tα to (f_!e, g), where f_!e := α(e, f) and ℓ_f := α(1, f, 1) a⁻¹ : e → f_!e over f.

- **m : α μ ⇒ α Tα.** The family of 1-cells (ℓ_f, 1, 1) : (e, g f) → (f_!e, g) of T E is a cell μ ⇒ Tα between maps T T E → T E. It is μ · Tρ followed by the unit cell μ Tη ≅ 1. Put m := α · (μ · Tρ).
- **n : α Tα ⇒ α μ.** Let v := a α(ℓ_{gf}, g, 1) : f_!e → (gf)_!e. It lies over g, and v ℓ_f ≅ ℓ_{gf} by the existence half of §2.2. The family (v, 1, 1) : (f_!e, g) → η((gf)_!e) is a cell Tα ⇒ η α μ. Put n := a ∘ α of it.
- **n ∘ m is invertible.** The composite family is (v ℓ_f, 1, 1) ≅ (ℓ_{gf}, 1, 1) = ρ at (e, g f). So n ∘ m ≅ (α · ρ) · μ, which is invertible by i.
- **m ∘ n ≅ 1.** m ∘ n is a cell from α Tα to itself, with components g_!f_!e → g_!f_!e over 1. By the uniqueness half of §2.2 (which uses i), applied twice, a cell out of g_!f_!e over a fixed base cell is determined by its composite with ℓ_g ℓ_f. That composite is m ℓ_{gf} ≅ ℓ_g ℓ_f: decompose (ℓ_f, g f, 1) : (e, 1) → (f_!e, g) as (ℓ_f, f, 1) followed by (1, g, 1), and apply α and a. So m ∘ n ≅ 1.
- **As a cell, not only at components.** The uniqueness of §2.2 is a statement about families: v ↦ v λ_c and u ↦ a α(u, h, 1) are maps of families over any W, so they act on k-cells over a fixed base cell (first check, §2, row "§2.2 uniqueness"). Taking W := T T E, the argument above is about the cell m ∘ n as a whole. So m ∘ n is invertible with its naturality cells, and m is invertible.

So the lemma holds, and it uses i exactly in the two places that `cocart-as-comma-algebras.md` §2.3 now records: θ invertible (uniqueness of 1-cells) and ε invertible (uniqueness of 2-cells).

## 2. (ii): k-cells as maps into E′^{Dᵏ}

Let E′^{Dᵏ} := X ×_{[⟦Dᵏ⟧, X]} [⟦Dᵏ⟧, E′], over X. Its points are k-cells of a fibre of E′.

- **Its α.** T(E′^{Dᵏ}) = E′^{Dᵏ} ×_X [⟦D¹⟧, X]. A point is (w, f), with w a k-cell of E′_x and f : x → y. Send it to the Dᵏ-shape s ↦ (w(s), f) of T E′. As a term this is [⟦Dᵏ⟧, –] applied to the pairing of w with the *constant* Dᵏ-shape at f, through [⟦D¹⟧, X] → [⟦Dᵏ⟧, [⟦D¹⟧, X]], induced by Dᵏ → ⊤. Then apply [⟦Dᵏ⟧, α′]. The result lies over the constant shape at cod f, so it lands in E′^{Dᵏ}.
- **No Gray exchange is needed.** Had the base been [⟦Dᵏ⟧, X], one would need T([⟦Dᵏ⟧, E′]) → [⟦Dᵏ⟧, T E′], which exchanges the comma direction with the cotensor direction. [⟦D¹⟧, [⟦D¹⟧, X]] is a map out of D¹ ⊗ D¹ in one order, and the other order is a different object. Over a constant base shape the two agree. So the definition is right for **cells over X**, which is what Fib(X) uses. It does not extend as it stands to cells over a non-identity cell of the base. At k = 1 over a lax square of the base, the pointwise lift would need a cocartesian 2-cell in a hom fibration, and those are cartesian. That case is not used in the note.
- **o, a, t and i** are [⟦Dᵏ⟧, –] applied to those of E′, restricted along the constant map. [⟦Dᵏ⟧, –] preserves Inv, so i holds.
- **What j says.** For a k-cell θ : h ⇒ h′ over X, the transpose θ̂ : E → E′^{Dᵏ} is a map over X. Its comparison at (e, f) is a cell of [⟦Dᵏ⟧, E′] from f_!(θ_e) to θ_{f_!e}. At k = 1 its components are c_h and c_{h′} at e, and its 2-cell is the interchange of θ with the lifts. So Inv of it is "h, h′ are maps of fibrations, and the mixed cell of θ at every lift is invertible". That is the old CC, and Gepner–Heine's cells of Fun^{oplax,cocart} (2607.18418, Notation 5.1.12 to Remark 5.1.16), as the first check says.

## 3. (iii): §3.2

### 3.1 (DESC-po)

Sound: Fib(S) ≃ Fun(S, Cat_ω) by straightening, and Fun(–, Cat_ω) sends pseudo pushouts to pseudo pullbacks. An Inv map of fibrations over A is an equivalence of fibrations, as the arity asks.

*Wording.* The list of pushouts says "⊤ ⊔_{⊤⊔⊤} I, with I identified to a point (the circle S¹ = coeq(1, 1) as ⊤ ⊔_{⊤⊔⊤} ⊤ along the two ends …)". The pseudo pushout ⊤ ⊔_{⊤⊔⊤} ⊤ is already S¹. In Cat_ω the inclusion of ∞-groupoids has a right adjoint (the core), so it preserves colimits, and this pushout is the homotopy pushout. No I is needed. `archive/descent-universality-and-circle.md` §2 uses this presentation.

### 3.2 (DESC-lax): h arbitrary, and the orientation

*The orientation.* By `conventions.md` §3.1, a map X ⊗ D¹ → Y classifies a **lax** transformation α : F ⇒ G, with naturality cell G f ∘ α_x ⇒ α_y ∘ F f. Let h : E₀ → E₁ be any map over S, and let F₀, F₁ be the straightenings. For an arrow f of S and the lift ℓ : e → f_!e in E₀, h(ℓ) lies over f, so it factors through the lift of E₁: h₀e → f_!(h₀e) → h₁(f_!e). The factor is a cell F₁f ∘ h₀ ⇒ h₁ ∘ F₀f. That is the lax row with α = h. It is invertible iff h preserves the lift. So arbitrary maps give lax transformations, which are maps S ⊗ D¹ → Cat_ω with S **on the left**, as in (DESC-lax). With ⟦D¹⟧ ⊗ S one would get oplax transformations, the other direction, which arbitrary maps do not give.

*The citation.* Loubaton, arXiv:2406.05425, Theorem 4.1.4.2: Hom⊖(A, ω) ≃ LCart^c(A), where the 1-cells of Hom⊖(A, ω) are the lax transformations A ⊗ [1] → ω and those of LCart^c(A) are "morphisms that do not necessarily preserve cartesian liftings". With Cor. 4.1.4.3 at the base A ⊗ [1], this is (DESC-lax) on objects: fibrations over A ⊗ [1] are the 1-cells of Hom⊖(A, ω), which are the arbitrary maps over A. Loubaton's ⊗ is the one in the table (`conventions.md` §3.1, "Other names"), and his left cartesian fibrations are the kernel's cocartesian ones: lifts of 1-cells at the source, and right cartesian (target) lifts on homs (his Thm 3.2.2.24 (5)). So §4's "for (∞,ω) this rests on the lax functoriality of the free fibration and is a sketch" can say "citation level, Loubaton 4.1.4.2". The marked form of that theorem (for a marked I, the transformations are lax exactly at the unmarked cells) is the literature's version of "the entry at a cell is read at the cell's type".

*Why h must be arbitrary.* Besides `pushout-homs-operation.md` §6.1, universality needs it (`archive/descent-universality-and-circle.md` §1): there h is a map E → S × Z over S, which is a map of fibrations only when it sends lifts to the trivial lifts of S × Z.

### 3.3 Levels k ≥ 1

A map between two glued fibrations over S ⊗ ⟦D¹⟧ is glued from maps of fibrations θ₀, θ₁ and an invertible cell σ : θ₁ ∘ h ≅ h′ ∘ θ₀. This is right, and it agrees with `dj-over-l.md` §11.4: between two data, the cell along the unlabelled arrow is invertible. But σ is part of the datum. It is the restriction of the comparison of the glued map along the generating arrow, which θ₀ and θ₁ do not determine. The first check (§4, "For k ≥ 1") says "again the invertible cell must be the canonical one". That holds for the α-comparisons j inside θ₀ and θ₁, and not for σ. The note's text is right as it stands; it should not be changed to make σ canonical.

### 3.4 The general row by attaching cells

The plan is right, with one fix.

- *Labelled cells.* "Attaching a labelled (pseudo) cell is a pushout along ∂Dⁿ × X → Dⁿ × X." That pushout attaches a non-invertible n-cell. A labelled cell should be attached along ∂Dⁿ × X → Jⁿ × X, with Jⁿ the walking invertible n-cell, or Dⁿ attached and then inverted by one more pushout along Dⁿ → Jⁿ (localisation is a pushout: `kernel-summary.md`, "Loc_w(G) is the pushout G ⊔_{W×⟦D¹⟧} (W × ⟦J⟧)"). Either is (DESC-po). Since Jⁿ ≃ Dⁿ⁻¹, the pushout along ∂Dⁿ → Jⁿ is the fold of the two faces. At n = 1 and X = ⊤ it is ⊤ ⊔ ⊤ → ⊤, which gives §3.1's circle. The product with X is right here: a Gray cell with an invertible factor is invertible, so Jⁿ ⊗ X ≃ Jⁿ × X.
- *Unlabelled cells of dimension d.* The entry is a map out of B_v ×_{γ(x)} E_x with B_v = γ(x) ⊗ D^{d−1}, which is (DESC-lax) at the base S := B_v with F₀ the pullback of E_x along B_v → γ(x). It is then attached along B_v ⊗ ∂D¹ by (DESC-po). This is the cartesian domain that the old spec required at d ≥ 2, so the Gray-cylinder objection of the first check (§4) does not apply to this route.
- *Checked on one case.* Γ = (x, l : x → x), l unlabelled, γ = ⊤. (DESC-lax) at S = ⊤ glues a fibration over ⟦D¹⟧ from φ : F → F. (DESC-po) along ⊤ ⊔ ⊤ → ⟦D¹⟧ and ⊤ ⊔ ⊤ → ⊤, with the identity at both ends, gives a fibration over the directed circle with fibre F and transport φ. That is `higher-inductive.md`'s example of Desc^∅(L; ⊤).
- *To write out:* the induction over Γ, with the compatibility at each attaching map taken from the data already glued, and the levels k ≥ 1 carried along.

### 3.5 Citations in §4

- (DESC-po) cites Loubaton Thm 3.2.2.24 for straightening. That theorem characterizes left cartesian fibrations by lifting properties. Straightening is Thm 4.1.4.2 and Cor. 4.1.4.3.
- Gepner–Heine 2608.02592 for straightening, as the note now says, is right. 2607.18418 announces it (§1.6).

## 4. Open

| Item | Owner |
|---|---|
| Write in §3.1's wording, §3.4's fix to the labelled attachment, §3.5's citations, and "citation level" for (DESC-lax) | the author, "Settle the kernel mark judgment" |
| The induction from the two operations to the general row (§3.4) | the same |
| The total space of (DESC-lax) as the collage, and (coll) from it | "Extend classifiers and fibration colimits" (it owns (coll) and N2) |
| A kernel proof that the α-lift is cocartesian (N3 of `universality-carry-over.md`) | "Extend classifiers and fibration colimits" |
| A reading of `archive/descent-universality-and-circle.md` | requested from the coordinator |
