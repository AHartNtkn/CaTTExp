# T5 for the rules added on 2026-12-23: three new rows for `kernel-soundness.md` §62

*2026-12-23, thread "Review the conservativity reduction proof", at the coordinator's request. Argument level, **unread**. Folded into §62.2 of `kernel-soundness.md` with the agreement of its author, "Prove the whole kernel sound". This note keeps the lemma the rows share and the list of thin points.*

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
| the clause for k-cells into ∀Φ (κ an argument, a cell of type ∂(κ, r)) | ∀Φ is a finite limit, so it is componentwise by (G1). W ⊗ ⟦Dᵏ⟧ is componentwise with (G2), and ⟦Dᵏ⟧ is a closed shape whose glued value is (⟦Dᵏ⟧, ⟦Dᵏ⟧, the canonical map). By the mapping-space pullback, a map W ⊗ ⟦Dᵏ⟧ → ∀Φ in Gl is a triple: a C-map, a syntactic map, and a cell between them in Map_C(W_C ⊗ ⟦Dᵏ⟧, G ∀Φ_syn). The clause's data split the same way, since every entry type is a finite limit of hom objects and G preserves these (G1). The comparison "maps into ∀Φ → data of the clause" is therefore a map of cospans. Its three legs are: §4.13 in C^{(J)}; the rule itself in 𝒮^{(J)}, which is a model; and §4.13 in C^{(J)} for the cone G ∀Φ_syn, which is a limit in C by (G1). Each leg is an equivalence, so the pullback is one. (unit) is the inverse direction | yes: each leg is preserved (Theorem R §4.13 in C^{(J)}, and pointwise in 𝒮^{(J)}) |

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
| **(universal)**: Inv(L(t) → E) for F ∈ Fib_Gl(S) | S is componentwise: at ≡ a pushout (colimit row), at → the cylinder A ⊗ I (⊗ with a closed shape). The ends and the transport t of a glued fibration are limit terms, so they are componentwise. By the lemma, L^Gl(t) → E is the pair (L_C(t_C) → E_C, L_syn(t_syn) → E_syn). Inv is componentwise. The first component is invertible by (universal) in C^{(J)} (Theorem R §4.9′ (b)), the second by the rule in 𝒮^{(J)}. The type is a proposition, so the solution space is contractible | yes |
| **(effective)**: for E₀, E₁ ∈ Fib_Gl(A) and any glued h, a fibration structure on L(h) → S, Inv of the ends, and Inv of tr_c ⇒ h | *Fibration structure.* By Row 2 it is three things: an ℓ-fibration structure on L_C(h_C), given by (effective) in C^{(J)}; one on L_syn(h_syn), given by (effective) in 𝒮; and the fact that λ is a map of fibrations into φ_S* G L_syn(h_syn). The target is a fibration over S_C by (G1) and base change. λ's ends are ψ₀ and ψ₁, which are maps of fibrations. At the generating arrows, λ sends m_C(e, c) to G m_syn(ψ₀ e, c). In the target this is the lift followed by G of the syntactic comparison tr_c ⇒ h_syn, which is invertible by (effective) in 𝒮 and because G preserves Inv. So λ preserves cocartesian arrows at the ends and at the generating arrows, and §3.3 of `descent-comparison-form.md` (Lemma 5 and (tr-comp)), read in C^{(J)}, extends this to every arrow. So λ is a map of fibrations. *The Inv outputs* are componentwise, and each component holds by (effective) in C^{(J)} and in 𝒮 | yes: each component is preserved (Theorem R §4.9′ (c); pointwise in 𝒮^{(J)}) |
| (universal), (effective) at v = − | the total dual, which acts on C and on 𝒮 and commutes with G, since G = 𝒮(⊤, –) and D fixes ⊤ | yes |

**What happens to the descent row of §62.2.** (DESC) and (DESC-maps) are now opaque definitions, and their values in Gl^{(J)} are the values of their bodies (`descent-forms-translation.md` §§1–3, read). The old row, R_S an equivalence through glue with ψ_glue and the mixed hom of canonicity §15, is no longer an input. It remains a correct description of the same values. It is also what canonicity §15 reads, and that is consistent with `descent-forms-translation.md` §3 (Gl₂ is a model of K₁).

## Where these rows are thinnest

1. *Row 1, the middle leg.* It needs the clause in C^{(J)} for the cone G ∀Φ_syn, with κ the C-side of a glued κ. That is §4.13 applied to a cone of C, so nothing new is used. But the claim that the entry types of the clause are finite limits of homs, which G preserves, should be checked at the ≡-entries, where the free invertible cell ⟦Jʲ⟧ appears in place of ⟦Dʲ⟧.
2. *Row 4, λ at the generating arrows.* It uses that the composite through (G2) sends the generating cell c of I_C to G of the syntactic c. That is the definition of the glued value of the closed shape I.
