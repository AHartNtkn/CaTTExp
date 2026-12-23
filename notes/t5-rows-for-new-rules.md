# T5 for the rules added on 2026-12-23: three new rows for `kernel-soundness.md` §62

> **The rule on the sheet has changed since** (`descent-one-rule.md`): L(h) and the clause tr_c ⇒ h are not in the rule any more. The row for (effective) covers the first two clauses, with G_T(h) for L(h).

*2026-12-23, thread "Review the conservativity reduction proof", at the coordinator's request. Argument level. Read (`reviews/t5-rows-for-new-rules-check-2026-12-23.md`): Rows 2–4 right; Row 1 re-argued by T-1; T-2 and T-3 applied. Folded into §62.2 of `kernel-soundness.md` with the agreement of its author, "Prove the whole kernel sound". This note keeps the lemma the rows share and the list of thin points.*

Since §62 was written, the sheet has changed in three places that T5 must cover:
- the clause of (lift) and (unit) for k-cells into a limit (sheet §6, ledger S113; `theorem-r-proof.md` §4.13);
- Fib(X) in the ℓ-form (sheet §7);
- descent as the rules (universal) and (effective), with (DESC) and (DESC-maps) derived (sheet §7, §11).

The notation is that of §62: Gl^{(J)} = C^{(J)} ↓ G^{(J)}, with (G1) and (G2). Throughout, two facts about the comma are used:
- Map_Gl(X, Y) is the pullback Map_C(X_C, Y_C) ×_{Map_C(X_C, G Y_syn)} Map_𝒮(X_syn, Y_syn).
- A map of Gl is invertible iff both its components are, because the comma is conservative. So **Inv is componentwise**.

## Row 1: (lift) and (unit) at k-cells of cones

| Former in Gl^{(J)} | How it holds | Faces and projections |
|---|---|---|
| the clause for k-cells into ∀Φ (κ an argument, a cell of type ∂(κ, r)) | by reduction to one comparison of shapes (T-1 of `reviews/t5-rows-for-new-rules-check-2026-12-23.md`, the argument of `canonicity-new-kernel-assembled.md` §17.2–17.3). *Not* by "∀Φ is componentwise": that holds only when every entry has source X alone. A\C, A × X, N ×_P X and \|X\| give a glued last structure (P, U_syn, x) with P over G U_syn. (i) Given the other rules, the clause at k = 1 gives every k, and the clause at (1, j) follows from Inv of c_j : ⟦D¹ ⊗ Dʲ⟧ → I ⊗ ⟦Dʲ⟧ (`reviews/cells-of-structures-design-check-2026-12-23.md` §§1.1–1.2). These derivations use only rules that §62 gives in Gl^{(J)}, so they hold for every last structure, whatever its glued value. (ii) c_j is a map between closed shapes. Its source is (Q_C, ⟦Q⟧, the canonical map), and its target is componentwise with (G2). The syntactic part is the rule. The C-part is Steiner's theorem: the Gray tensor of two globes is free on its basis, with one top cell. It is a map of Gl because (G2) ∘ (e_I ⊗ e_{Dʲ}) and G(c_syn) ∘ e_Q agree on each generator (a, b). Inv is componentwise, so c_j is invertible in Gl^{(J)}. Coinductive objects are not covered by the clause, so they need no row | yes: shapes are constant diagrams, and the same reduction runs in each C^{(J)} |

*Coinductive objects* are not covered by the clause (`reviews/cells-and-fib-soundness-check-2026-12-23.md`), so they need no row. The last-structure row of §62.2 covers them at k = 0.

## Row 2: Fib(X) in the ℓ-form

| Former in Gl^{(J)} | How it holds | Faces and projections |
|---|---|---|
| Fib(X): E, p, α, o, ℓ, c, Inv(P), with P : α ↓ E → M | T E, α ↓ E and M are limits by the lax cotensors [⟦D¹⟧, –] and [⟦D²⟧, –], so they are componentwise by (G1). P is componentwise, and Inv(P) is componentwise. Hence a glued fibration consists of three things: an ℓ-fibration in C, an ℓ-fibration in 𝒮, and a structure map ψ : E_C → φ* G E_syn over X_C that commutes with α up to the invertible cell that a map of Gl carries. That cell is the statement that ψ is a map of fibrations. This is the form of `canonicity-descent-and-image.md` §1.1 ("fibrations in Gl are componentwise") with the ℓ-entries in place of the algebra entries. That any two elements are joined is a derivation in the kernel (`fibrations-by-lifts.md` §2), so it needs no row | yes, by Theorem R §4.9′ (a) in C^{(J)}, and pointwise in 𝒮^{(J)} |

## Rows 3 and 4: (universal) and (effective)

**A lemma used by both.** L(h) = μ(X; i₁ : E₁ → X, m : (E₀, I ▸ X), m|₁ ≡ h ; i₁, Inv of the square) is a first structure.
- Its sources are E₁, and E₀ ⊗ I with a closed shape I, so they are componentwise (G2). Its other entries are a ≡-cell and an Inv, which G preserves.
- So, by the clause "when every source is componentwise" of the first-structure row of §62.2:
  L^Gl(h) = (L_C(h_C), L_syn(h_syn), λ),
  where λ : L_C(h_C) → G L_syn(h_syn) is the unique algebra map. On i₁ it is G i₁,syn ∘ ψ₁, and on m it is G m_syn ∘ (ψ₀ ⊗ I) followed by (G2), with the cells of the glued h and of m|₁.

| Former in Gl^{(J)} | How it holds | Faces and projections |
|---|---|---|
| **(universal)**: Inv(L(t) → E) for F ∈ Fib_Gl(S) | **Derived** since the sheet has descent as the single rule (effective)⁺ at ≡ and → (ledger S115, `descent-is-effectivity.md`, read twice). It is then a derived term from last structures, lift→, (cells), (img), (eqv), (prod) and (effective)⁺, whose packages are their own rows, so it needs no package. Until then, or as a check: S is componentwise: at ≡ a pushout (colimit row), at → the cylinder A ⊗ I (⊗ with a closed shape). The ends and the transport t of a glued fibration are limit terms, so they are componentwise. By the lemma, L^Gl(t) → E is the pair (L_C(t_C) → E_C, L_syn(t_syn) → E_syn). Inv is componentwise. The first component is invertible by (universal) in C^{(J)} (Theorem R §4.9′ (b)), the second by the rule in 𝒮^{(J)}. The type is a proposition, so the solution space is contractible | yes |
| **(effective)**: for E₀, E₁ ∈ Fib_Gl(A) and any glued h, a fibration structure on L(h) → S, Inv of the ends, and Inv of tr_c ⇒ h | *Fibration structure.* By Row 2 it is three things: an ℓ-fibration structure on L_C(h_C), given by (effective) in C^{(J)}; one on L_syn(h_syn), given by (effective) in 𝒮; and the fact that λ is a map of fibrations into φ_S* G L_syn(h_syn). Put F′ := φ_S* G L_syn(h_syn). It is a fibration over S_C by (G1) and base change. Its ends are φ* G E_{k,syn}, and its transport is φ* G(tr_c), which is ≡ to φ* G(h_syn) by the theorem that the transport of a glued family is h, which holds in 𝒮 (sheet §11; until PR 3395 this was the third output of (effective)). λ restricts at the ends to ψ₀ and ψ₁, which are maps of fibrations, and σ : G(h_syn) ∘ ψ₀ ≡ ψ₁ ∘ h_C is the cell of the glued h. By uniqueness out of L_C(h_C), λ ≡ Φ(ψ₀, ψ₁, σ): the two agree on i₁, and on m, where Φ sends the lift to the lift followed by the comparison. So λ is a map of fibrations by the Theorem of `descent-comparison-form.md` §3 in C^{(J)} (T-2). *For the sheet's form* (G_T(h) in place of L(h), and Inv(P_m) as the last clause): G_T(h) is a finite limit followed by a pushout, so it is componentwise by (G1) and the colimit row. λ is the induced map, uniqueness out of L becomes uniqueness out of the pushout and the cylinder pullback, and the rule now has only the two clauses (fibration structure, Inv of the ends); see Theorem R §4.9′ (c′). *The Inv outputs* are componentwise, and each component holds by (effective) in C^{(J)} and in 𝒮 | yes: each component is preserved (Theorem R §4.9′ (c); pointwise in 𝒮^{(J)}) |
| (universal), (effective) at v = − | **Derived** since the sheet has descent as the single rule (effective)⁺ at ≡ and → (ledger S115, `descent-is-effectivity.md`, read twice). It is then a derived term from last structures, lift→, (cells), (img), (eqv), (prod) and (effective)⁺, whose packages are their own rows, so it needs no package. Until then, or as a check: Rows 3 and 4 read with the cartesian forms (T E := X ↓ p, ℓ : α → pr). In 𝒮 the rules at v = − are rules. In C^{(J)} they are the images of v = + under the total dual. No action of the dual on 𝒮 is used (T-3) | yes |

**What happens to the descent row of §62.2.** (DESC) and (DESC-maps) are now opaque definitions, and their values in Gl^{(J)} are the values of their bodies (`descent-forms-translation.md` §§1–3, read). The old row, R_S an equivalence through glue with ψ_glue and the mixed hom of canonicity §15, is no longer an input. It remains a correct description of the same values. It is also what canonicity §15 reads, and that is consistent with `descent-forms-translation.md` §3 (Gl₂ is a model of K₁).

## Where these rows are thinnest

1. *Row 1* is re-argued by T-1 (reduction to c_j), so the earlier middle leg is gone.
2. *Row 4, λ at the generating arrows.* It uses that the composite through (G2) sends the generating cell c of I_C to G of the syntactic c. That is the definition of the glued value of the closed shape I.
