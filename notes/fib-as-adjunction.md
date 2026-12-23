# Fib(X) without ρ and without the connection: α as a left adjoint of η

*2026-12-23, "Settle the kernel mark judgment", answering the Rocq port of D1 ("Move the formalization to Rocq"): ρ : 1 ⇒ η ∘ α in the sheet §7 uses the connection min : (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧), and no term for min is known from the present rules once the shape-pair row is not derived. Argument level, **unchecked**.*

## 0. Answer

1. **I have no derivation of min or of ρ from the sheet.** `descent-from-algebras.md` §2.1 says "min is used only as a map out of a free object". That needs ⟦D¹⟧ ⊗ ⟦D¹⟧ ≅ ⟦D¹ ⊗ D¹⟧, the shape-pair row, so it is not a derivation if that row is not derived.
2. **The definition can avoid ρ, and should.** Take the unit as an entry:
   ```
   Fib(X) :=  E : ⋆,  p : E → X,  α : T E → E,  o : p ∘ α ≡ cod,
              a : α ∘ η ≡ 1_E,  t : p ▹ a ≡ (o ▹ η) · β,
              u : 1_{TE} ⇒ η ∘ α,  v : (cod ▹ u) · (β ▹ α) · o ≡ 1_cod   (u is vertical over X),
              τ₁ : (u ▹ η) ; (η ▹ a) ≡ 1_η,   τ₂ : (α ▹ u) ; (a ▹ α) ≡ 1_α
   ```
   That is, α is a left adjoint of η over X with invertible counit a: a **lali** (left adjoint, left inverse). The entries are finite. u is a directed cell, the triangles τ₁, τ₂ and v are of type ≡. No connection and no i : Inv(α · ρ) occur, because τ₂ makes α · u invertible, with inverse a · α.
3. **It is the same notion.** T E = E ×_X [⟦D¹⟧, X] is a lax idempotent (Kock–Zöberlein) monad on objects over X. For such a monad, a normal pseudo-algebra structure on E is the same as a left adjoint of the unit η with invertible counit, and it is unique when it exists (Kock, "Monads for which structures are adjoint to units", JPAA 104 (1995); Street, "Fibrations and Yoneda's lemma in a 2-category", 1974, for the comma). The algebra form (α, a, Inv(α · ρ)) of `cocart-as-comma-algebras.md` is this, with ρ the unit of the adjunction. For (∞,1)-categories this is Riehl–Verity's characterisation of cocartesian fibrations, *Elements of ∞-Category Theory* Thm 5.2.8 (dual form: E → p ↓ B has a left adjoint left inverse over B). For ω-categories it rests on T being lax idempotent there. That is the one point to check (§2).
4. **It is a property.** A left adjoint of a given map, with its unit and counit, is unique up to a unique invertible cell (the standard argument from the triangles, which uses only cells and their composites, so (coh) and ≡). So two elements of Fib(X) over the same (E, p) are joined, as before.

## 1. What changes in `descent-from-algebras.md` §2

- **The lift.** ℓ_f := pr_E ∘ u at (e, f): u at (e, f) is an arrow (e, f) → (α(e, f), 1) of T E, and its E-component is an arrow e → α(e, f) lying over f. So λ_c := pr_E · u at (e, ĉ), with no κ and no min.
- **(tr-lift).** It is the universal property of the unit. A cell from s to T′ over h ∘ c is a cell of T E from (s, ĉ) to η T′. By the adjunction it factors uniquely through u, as a cell α(s, ĉ) = tr_c ∘ s ⇒ T′ over h. Existence, the comparison and uniqueness at every level are the adjunction's (mates), so the argument of §2.2 that used i is replaced by τ₁ and τ₂.
- **The free fibration T Y** (DJ-cocart_L). α := μ_Y, and u at ((y, f), g) is the arrow ((y, f), g) → ((y, g f), 1) of T T Y with components 1_y, the arrow g, and the composition cell g ∘ f ⇒ (g f) ∘ 1. These are coherences of the cotensor. So the unit of the free fibration needs no connection either. The triangles are unit laws of composition.
- **Composites.** u_{qp} is the composite of the two units, since adjunctions compose. This replaces the step "a_{qp} uses min on a degenerate square".
- **Maps of fibrations.** The comparison j : Inv(α′ ∘ T_b h ⇒ h ∘ α) is the mate of η′ h ≡ T_b h ∘ η under the two adjunctions. It is the same entry as now, and Lemma E's proof becomes the usual "mate of an invertible cell".

## 2. To check

| Item | Owner |
|---|---|
| T E = E ×_X [⟦D¹⟧, X] is lax idempotent over X in the kernel: argued in §3, to be read with §§0–1 | this thread; reader requested |
| Riehl–Verity at ω: the soundness citation for (∞,ω) | this thread, with "Prove the whole kernel sound" |
| An independent reading of §§0–1 | requested from the coordinator |
| If the reading passes: replace i and ρ by u, v, τ₁, τ₂ in the sheet §7, and the matching lines of `descent-from-algebras.md` §2 | this thread |

*For the Rocq port meanwhile:* encode `fib_ctx` with the entries u, v, τ₁, τ₂ of §0 in place of i. That needs no parameter for ρ and no connection. The only terms it uses are η, cod, β and the whiskerings, which D1 already has.

## 3. T is lax idempotent (argued)

A point of T T E is ((e, f), g) with f : p e → x and g : x → x′. The two maps T E → T T E are
- η_T (e, f) = ((e, f), 1_x), and
- T η (e, f) = ((e, 1_{pe}), f).

**The cell κ : T η ⇒ η_T.** At (e, f) it is the arrow ((e, 1), f) → ((e, f), 1) of T T E with these components:
- the T E-arrow (e, 1_{pe}) → (e, f), which is (1_e, f, the unit cell f ∘ 1 ⇒ f);
- the X-arrow 1_x;
- the cell 1 ∘ f ⇒ 1 · f.

Each is a coherence of composition in the lax cotensor, built from (coh) and Λ-terms. No connection is used, because the squares needed are composition triangles with an identity side.

**The KZ laws.** For a lax-idempotent monad, μ ∘ κ and κ ∘ η are identities, and μ is left adjoint to η_T with unit κ (Kock 1995, Def. 1.1 and Prop. 1.5).
- μ ∘ κ at (e, f) is the arrow (e, f) → (e, f) whose X-cell is the composite of two unit cells. That composite is ≡ 1 by (coh).
- κ ∘ η at e is κ at (e, 1), whose components are identities up to unit cells, so it is ≡ 1 too.

So T is lax idempotent, with every law a coherence of type ≡. Kock's theorem then gives that a normal pseudo-algebra structure on E is the same as a left adjoint of η with invertible counit. This is the step §0.3 needs. It is argued, and has not been read.
