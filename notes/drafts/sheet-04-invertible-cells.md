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

## Edits elsewhere on the sheet

- **§1, syntax.** The line "refl_a | ind(…) | comp(…) | path(…) | path°(…)" becomes "coh_{Δ, A; Θ, A₀, ρ}[σ] | cohβ(…) | eqv(…) | eqv°(…)".
- **§2.** "Every variable of Δ is an object or an arrow" becomes "Cells of type ≡ in Δ are contracted first (§4)". "Coherence-case cells are invertible, by the witness `coh`" becomes "In the coherence case the type may be t ≡ u".
- **§8, (SLOT-coh).** The item on cells labelled `inv` goes, and σ needs no i. In its place: "Cells of type ≡ in Π are contracted first (§4)". The paragraph **Gaps** becomes: "All arrows in Π and in the type are in the last gap, with one exception: Π₀ may be the cells of one multimap, all in one gap g, with the type in the same gap. So 1_a and |c| exist in every gap, and invertible cells are central (§11)."
- **§8, (A1), (C1′), (CONN).** "(witness `const`)" goes. Each gives an element of Inv of the map or square.
- **§6, (LIFT).** One row more: θ : R u ≡ R u′ gives a cell u ≡ u′, with its comparison. Comparison cells have type ≡.
- **§11, closure.** "From (refl), (ind) and (path)" becomes "From (coh), (coh′), (coh-β) and (eqv)". Add (ind) and comp to the list of derived rules, with the statement of Proposition 3.3.1 of chapter 3.
- **§10, trusted base.** The row "refl, (ind), (path)" becomes a row for (coh′), (coh-β) and (eqv), with the state of the Rocq encoding.
