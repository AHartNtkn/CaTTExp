# Reading: the four new rows of T5 in Gl^{(J)} (`t5-rows-for-new-rules.md`, for `kernel-soundness.md` §62)

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Read: `t5-rows-for-new-rules.md` (PR 3336), against `kernel-soundness.md` §62 and `spec/kernel-summary.md` §§6–7. I checked each row against three facts: a last structure is not computed part by part in the gluing, the syntax has finite limits only, and (effective) needs a fibration upstairs that lies over the syntactic one. Argument level.*

## Verdict

**Rows 2, 3 and 4 are right. Row 1 is wrong as argued, but its conclusion holds by another argument (T-1).** Two smaller points concern Row 4 (T-2) and the sign v = − (T-3). With T-1 applied, the conclusion of §62.4 covers the present sheet.

| Row | Verdict |
|---|---|
| 1, (lift) and (unit) at k-cells of cones | **the argument fails for most cones**: "∀Φ is a finite limit, so componentwise" holds only when every entry has source X alone. The conclusion holds by the repair in T-1 |
| 2, Fib(X) in the ℓ-form | right |
| 3, (universal) | right |
| 4, (effective) | right. The step for λ should cite the Theorem of `descent-comparison-form.md` §3 in the form it has (T-2) |
| v = − | right, but D need not act on 𝒮 (T-3) |

## T-1. Row 1: most cones are not componentwise in Gl

Row 1 says that ∀Φ is a finite limit, so it is componentwise by (G1). That holds for cones whose entries all have source X alone: limits of homs, commas, and cotensors by closed shapes. It fails as soon as an entry has another source.
- *Source (A, X), as in A\C.* §62.2's own residual row says that A\C is **not** componentwise. It is the Artin-gluing exponential (A_C\C_C) ×_{A_C\G C_syn} G(A_syn\C_syn).
- *Sources A × X, N ×_P X and |X|.* The same holds. In general the glued last structure is (P, U_syn, x), with P the terminal structure over G U_syn (§62.2, the last-structure row; canonicity §10.4).

So the description of a map W ⊗ ⟦Dᵏ⟧ → ∀Φ in Gl as a triple of maps into the components, and the "middle leg" at the cone G ∀Φ_syn, are not available for these cones. For G(A\C)_syn there is no such cone in C to apply §4.13 to.

**Repair: reduce to one comparison of shapes, which is componentwise.** This is the argument of `canonicity-new-kernel-assembled.md` §17.2–17.3, run in Gl^{(J)}.
1. Given the other rules, the clause at k = 1 for entries of every dimension gives it at every k (`reviews/cells-of-structures-design-check-2026-12-23.md` §1.2). The clause at (1, j) follows from the invertibility of c_j : ⟦D¹ ⊗ Dʲ⟧ → I ⊗ ⟦Dʲ⟧ (same review, §1.1, "Back"). Both derivations use only rules that §62 and Rows 2–4 give in Gl^{(J)}. So they hold there **for every last structure, whatever its glued value**, and P is never opened. At entries with source N ×_P X the corrected component is the value at the apex (`fibrations-from-cells.md` §1), which is the present (lift) and is in §62 already.
2. c_j is a map between closed shapes, and its source and target are componentwise. ⟦Q⟧ for Q := D¹ ⊗ Dʲ is (Q_C, ⟦Q⟧, the canonical map). I ⊗ ⟦Dʲ⟧ is componentwise with (G2). Inv is componentwise, so c_j is invertible in Gl^{(J)} iff its two parts are, provided it is a map of Gl.
   - *Syntactic part:* the rule, which holds in 𝒮.
   - *C-part:* Q_C ≅ I_C ⊗ Dʲ_C. The Gray tensor of two globes is free on its Steiner basis, with one top cell (Steiner 2004, and Campion's tensor is the strict one on Steiner shapes, F1).
   - *It is a map of Gl:* (G2) ∘ (e_I ⊗ e_{Dʲ}) and G(c_syn) ∘ e_Q are two maps Q_C → G(I ⊗ ⟦Dʲ⟧). Maps out of Q_C are labellings of Q, and at each generator (a, b) both give c_syn(g_{a,b}), by the formula for (G2) on labelled pairs. So the square commutes.
   - Pointwise in J, since the shapes are constant diagrams.

This replaces the table entry for Row 1. Its "faces and projections" column then holds by the same reduction in each C^{(J)}.

## Rows 2 and 3

- *Row 2.* T E, α ↓ E and M are cotensors by closed shapes and finite limits of them. These are the componentwise case, by (G1). (G1) says that G preserves the lax cotensors. At [⟦D¹⟧, –] that includes its cells, which is the cell clause in 𝒮; it now holds there. The glued α is a map of Gl, and its cell says that ψ preserves the chosen lifts. With the glued ℓ, this is "ψ is a map of fibrations" in the sense of sheet §7. The target φ* G E_syn is a fibration over X_C by (G1) and base change. ✓
- *Row 3.* S is componentwise: the pushout by the colimit row (𝒮 has finite colimits), and the cylinder by (G2) with a closed shape. t = α ∘ (e, c) is componentwise by Row 2. The canonical map is the pair of canonical maps, and Inv is componentwise. ✓ The lemma on L(h) is right. Its sources are E₁, an object over the context, and E₀ ⊗ I, which is componentwise with (G2). Its Inv entry is a pair of inverses in Gl, which is componentwise. So the clause "when every source is componentwise" of §62.2's first-structure row applies.

## T-2. Row 4: the step for λ

This is where (effective) needs a fibration upstairs over the syntactic one, and the row argues it right. But it extends λ from the ends and the generating arrows "by §3.3 (Lemma 5 and (tr-comp))", and §3.3 is stated for a map of the form Φ(h₀, h₁, σ) between two fibrations over one base. Say instead:
- F′ := φ_S* G L_syn(h_syn) is a fibration over S_C. Its ends are φ* G E_{k,syn}, since G and base change commute with restriction to the ends. Its transport is φ* G(tr_c), which is ≡ to φ* G(h_syn) by the third output of (effective) in 𝒮.
- λ restricts to ψ₀ and ψ₁ at the ends, which are maps of fibrations. The square σ : G(h_syn) ∘ ψ₀ ≡ ψ₁ ∘ h_C is the cell of the glued h.
- λ ≡ Φ(ψ₀, ψ₁, σ), by uniqueness out of L_C(h_C). Both maps agree on i₁, and on m, where Φ sends the lift to the lift followed by the comparison.
- So λ is a map of fibrations, by the Theorem of `descent-comparison-form.md` §3 in C^{(J)}.

This is the same argument, with the hypotheses of the theorem displayed.

## T-3. v = −

The row says that the total dual acts on 𝒮 and commutes with G. The kernel has no term for the duality, and a translation of the whole syntax by D is not established here. It is also not needed. In 𝒮 the rules at v = − are rules. In C^{(J)} they are the D-images of v = +. So the rows at v = − are Rows 2–4 read with the cartesian forms (T E := X ↓ p, ℓ : α → pr), with no use of D on 𝒮.

## Owners

| Item | Owner |
|---|---|
| T-1 in Row 1, T-2 in Row 4, T-3 in the row for v = − | "Review the conservativity reduction proof" |
| Folding the rows into §62 | the same thread, with "Prove the whole kernel sound", as the note says |
