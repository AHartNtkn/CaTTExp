# Check: `fibrations-by-lifts.md` (Fib(X) by its lifts)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. Read in full. The coordinator asked about two points in particular: the instance W = T E, t = 1, and the definition of a map of fibrations.*

## Verdict

**Right, at argument level.** The ℓ-form is a property, it passes the three tests, and its map of fibrations is right. There is one reconciliation with `fibrations-from-cells.md` (B-3) and two small precisions.

## B-1. The instance W = T E, t = 1: I agree with the note

- **The generic instance gives uniqueness** (§2), which is all that a property needs. Step 2 works because Q does not mention α. So y′ is a point of Q over (1, α′), it has a preimage v : α → α′, and the composites are ≡ 1 by injectivity.
- **It does not give Inv(P) at other t.** At (W, t, e) the target e : W → E need not factor through t. So the generic instance, which speaks of maps T E → E, says nothing about it without a left Kan extension along t, and that is the question of whether restriction along t keeps a cell cocartesian. Base change, the lifts of other cells, and maps of fibrations (B-2) all use P at t ≠ 1. So j has to stay **Inv of the whole map of objects**, as §1 states it.
- My last section of `reviews/fib-as-adjunction-check-2026-12-23.md` said "all of this is one instance". That is true of what pins the σ_w, which is uniqueness, but it is not a replacement for j. A correction line is added there.

## B-2. The map of fibrations ✓: "ℓ ▹ h is a lift" is equivalent to Inv(c_h)

Let P_h be the P of the candidate lift α ; h, ℓ ▹ h of (pr ; h) ; p′ → cod ; b. Its o comes from o and s.
- *The targets agree.* Q_h at (W, t, e) is Q′ at (W, t ; T h, e), because t ; T h ; pr′ = t ; pr ; h and t ; T h ; cod′ = t ; cod ; b. So Q_h = (T h × 1)*Q′.
- *The sources differ by c_h.* There is a map c_h^* : L_h → (T h × 1)*L′, given by v ↦ (t ◃ c_h) ; v. The definition of c_h, as the preimage under P′ of (ℓ ▹ h, k, r), gives P′((t ◃ c_h) ; v) ≡ (t ◃ (ℓ ▹ h)) ; v. So **P_h ≡ (T h × 1)*P′ ∘ c_h^\***.
- (T h × 1)*P′ is invertible, being a pullback of the invertible map P′. Here j′ is used at t ; T h, which is why j must be the whole map (B-1).
- So Inv(P_h) holds iff c_h^* is invertible.
  - If c_h is invertible, so is c_h^*.
  - Conversely, take W := T E, t := 1, e := T h ; α′. The preimage of 1 under c_h^* is v with c_h ; v ≡ 1. Then c_h ; (v ; c_h) ≡ c_h ; 1, and since c_h^* is invertible on cells too (W := T E ⊗ ⟦D¹⟧), v ; c_h ≡ 1.
- So "ℓ ▹ h is a lift" is equivalent to Inv(c_h), and it needs no inverse of P′ in its statement. It is the form to encode. ✓

## B-3. T Y and S₁: reconcile with `fibrations-from-cells.md`

- §4 says T Y needs S₁, the square with boundary (f, g, 1, f ; g) and the unit filler, and that this is the open shape-pair row.
- `fibrations-from-cells.md` Proposition 1 builds the same ℓ as the cell of cones (k_y = 1, k_x = g, k_f = the unit), lifted by **(lift) at 1-cells of the comma cone** T Y. The inverse reading is given by (unit). T Y's entries have source X or are cells, so the correction of §1 there does not apply (`reviews/fibrations-from-cells-check-2026-12-23.md`).
- **So S₁ and its inverse reading are the case k = 1 of (lift) and (unit) at cells, for the cone T Y.** That rule gives cells into a limit from components and filler, and it does not go through the shape-pair row for ⟦D¹⟧ ⊗ ⟦D¹⟧.
- Change §4 and the table to: T Y and the comma projections are fibrations given (lift) and (unit) at cells (`cells-of-structures.md` §5, corrected), or given the shape-pair row. The first has a full proof, in `fibrations-from-cells.md` Proposition 1.

## The rest

- **§1.** The form is right. Every entry is a limit, a coherence or Inv. P is typed correctly, with the parameter on the left. "A lift of any other cell into p is a restriction of this one" holds because j is the whole map (B-1).
- **§3.**
  - (a): a is contracted against r, and no square is built. ✓
  - (b): P sends ψ to ψ composed with γ. id and z have the same image, and at points P is the identity. ✓ This agrees with my check.
  - (c): ✓
- **§4, base change and composites.** The contraction of a_Y against a_Y ≡ g ; k_Y is right, and so is P_f = P pulled back along k_Y ↦ k_Y ▹ f. Composites: ✓.
- **§5, comparison.** ✓ This agrees with `fib-as-adjunction.md` §3, where u is recovered from (ℓ, c) by (lift) at cells.
- **§5, the new example for the old form (u, v, i₁, i₂).** ✓ for what I checked.
  - At a square φ : f → f′ in C, the naturality cell is G φ. Its law γ_f ; G φ = φ ; γ_{f′} is the naturality of γ.
  - i₁ and i₂ hold: u is the identity at 1₀ and 1₁, and the endo-homs are trivial.
  - **Not joined.** A joining cell k : cod ⇒ cod is the identity, since endo-homs are trivial. A modification u^γ ⇛ u⁰ needs m_f : G f → f with γ_f ; m_f = 1. Here s_f is one, and γ_f one in the other direction. But for C = Set none is invertible: m(a, 0) = a already covers A, so m cannot be injective on A × {0, 1}.
  - I did not redo the corner squares (from 1₀, to 1₁). The note has them checked in Rocq, in review.
- **Precision 1.** In §2 step 3, "invertible cells v are the cells of type ≡ (Lemma E)" should cite the lemma in full: `descent-finite-colimits.md` Lemma E.
- **Precision 2.** In §6, (tr-lift) "with its uniqueness at every level" is j at t := ⟨s, ĉ⟩. Again this is the whole map, not the generic instance.

## Items

| Item | Owner |
|---|---|
| B-3: §4 and the table, S₁ as the case k = 1 of (lift) at cells | the note's author ("Decide whether the kernel needs marks") |
| Descent proofs read with ℓ and j | "Settle the kernel mark judgment", as the note says |
