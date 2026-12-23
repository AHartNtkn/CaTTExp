# Draft: sheet §4 and the edits it needs in §§1, 2 and 8

*2026-12-23, ledger S105. By "Decide whether the kernel needs marks". Draft text for `spec/kernel-summary.md`, to go in together with `spec-03-invertible-cells.md`. The sheet is unchanged.*

---

## 4. Invertible cells (ch. 3)

t ≡ u is the type of invertible cells from t to u. The rule for them is the coherence rule, with cells of type ≡ allowed in its context.

**Contraction.** For an entry c : u ≡_B y or c : y ≡_B u, with y a variable that u does not mention: remove y and c, and put u for y and refl_u for c. Doing this along some entries of Δ gives a context Γ₀ and κ from Γ₀ to Δ.

**Pattern.** (Θ, A₀), with A₀ a type of cells over Θ, is a pattern if Θ contracts along all its cells of type ≡ to a pasting context Θ₀, its types and A₀ are built from variables and coherences over patterns, and A₀ after contraction satisfies SC over Θ₀ (§2). For a type t ≡ u it has to be the coherence case.
```
(coh)    (Θ, A₀) a pattern,   Γ ⊢ σ : Θ                                   ⟹  coh_{Θ, A₀}[σ] : A₀[σ]
(coh′)   Δ contracts to Γ₀ by κ,   Δ ⊢ A a type of cells,
         (Θ, A₀) a pattern,   Γ₀ ⊢ ρ : Θ,   A[κ] = A₀[ρ],   Γ ⊢ σ : Δ     ⟹  coh_{Δ, A; Θ, A₀, ρ}[σ] : A[σ]
(coh-β)  the same premises,   Γ ⊢ γ : Γ₀          ⟹  a cell  coh_{Δ, A; Θ, A₀, ρ}[κ][γ] ≡ coh_{Θ, A₀}[ρ][γ]
(eqv)    t : a → b,   s, s′ : b → a,   l : s ; t ≡ 1_b,   r : t ; s′ ≡ 1_a
                                                ⟹  eqv(t; s, s′; l, r) : a ≡ b,    eqv°(t; s, s′; l, r) : |eqv(t; s, s′; l, r)| ≡ t

refl_a := coh at x ≡ x, over one generic cell x : B, at a : B
|c|    := coh at x → y, over (x, y, c : x ≡ y)
Inv(t) := (c : a ≡ b, d : |c| ≡ t)             for t : a → b, with d over the arrow type a → b (ends fixed)
```
- (coh) without cells of type ≡ is the rule of §2, and it is (coh′) with Δ = Θ and A = A₀. (coh′) is for types that contain other formers. A[κ] and A₀[ρ] are equal as expressions. (coh-β) says that at identities the term is the pattern's.
- **In SC,** a term of type ≡ and its arrow |c| have the value of an identity in 𝔉(Θ₀). A coherence over a context with cells of type ≡ has the value of its contraction.
- **(eqv)** a and b are objects, arrows, or parallel multimaps, with t in the last gap. l and r have type ≡.
- (coh′) does not occur inside a pattern. In a positive context (§6) it does not mention a sort.
- No rule concludes a ≡ b from infinitely many cells.

Induction along c : a ≡ b, inverses, composites, and closure of invertibility under every operation are derived (§11).

**Notation for data.** *(unchanged)*

**Labels.** *(unchanged, without the last row: a planar pasting context has entries of type ≡ and no label `inv`)*

---

The edits elsewhere on the sheet are in `switch_invertible_cells.py`.
