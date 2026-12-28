# Plan: (DESC) and the finite fibration data in Rocq `Core/`

**Archived 2026-12-28.** It describes the kernels in Rocq before `rocq/Kernel/` was written from the sheet. The code is at commit `ead440351`. What is there now: [rocq/README.md](../../rocq/README.md).

*2026-12-23, "Settle the kernel mark judgment". Start from the form of D4, the comparison of map objects, as the coordinator asked, for "Move the formalization to Rocq" (the coordinator's request: "the finite fibration data first, then the rule"). It is a plan, not a proof. The rule is `kernel-summary.md` §7. The argument-level sources are `descent-from-algebras.md` §§1–2, `descent-and-what-it-gives.md` §1 and `descent-finite-colimits.md`. Nothing here uses `Kernel/` or `Descent/`. Those stay as records of the old rules (`port-scope.md`, N12/N14 note).*

**Later the same day:** the sheet has one rule, (effective), for cocartesian families, with a plain pushout and two clauses (sheet §7, `descent-one-rule.md`). D3 onward should encode that, and (universal), (DESC), (DESC-maps) as derived.

**Update 2026-12-23.** A comparison form of descent, (universal) + (effective) (`what-could-still-go.md` §2), is preferred once its case → is written out and its Proposition B is read (`reviews/descent-comparison-form-check-2026-12-23.md`). D1–D2 serve both forms, so start with them, and hold D3–D4 until the form is settled. **Settled, 03:30Z:** the case → is written and read (`descent-comparison-form.md`, `reviews/descent-comparison-form-directed-check-2026-12-23.md`), Proposition B is read (`reviews/colimits-fibre-by-fibre-check-2026-12-23.md`), and sheet §7 now states (universal) and (effective). D3 and D4 are no longer on hold, and they change: D3 encodes S_T (the pseudo pushout, and the cylinder A ⊗ I at →), L_T(h), and the two rules as Inv of the canonical maps, with the fibration structure and, at →, Inv(tr_c ⇒ h) as the type of (effective). D4 becomes the proof of (DESC-maps) from them (`descent-comparison-form.md` §3, Lemmas 1–5), which is a test of the rules and not an axiom. The rows below still describe the earlier form.

**Done, 2026-12-23 (ledger S86 (d)).** The rule on the sheet is now (effective) with two clauses, at ≡ and →, for cocartesian families. D1, D2 are `rocq/Core/FibData.v`, D3 is `rocq/Core/Desc.v` with `DescExamples.v`: the rows of both cases, with a proof that each arity and type is well formed. D4 and D5 are no longer encoded, since (DESC-maps) and the cartesian rule are derived (`descent-is-effectivity.md`). Left: map objects (D2, second half), which need multimap entries in `Structures.v`; the derived (universal), which needs the source N ×_P X there; and D6's circle, which needs the fibration data of maps to a groupoid as terms. Owner: "Decide whether the kernel needs marks". The rows below describe the earlier form.

## 0. What goes in, and what does not

- **In the kernel:** one operation symbol (DESC) at T ∈ {→, ≡}, with its levels k ≥ 1, and its cartesian image under the duality D. It is a `former` of `Core/Syntax.v` with a table entry: an arity context, a type and a decidable validity test, like any operation symbol (`Core/Definitions.v`, `Core/Registry.v`).
- **Not in the kernel:** Fib(X), maps and cells of fibrations. They are **notation**: Rocq functions that build contexts and types from terms. No new judgment, no new type former, no marks.
- **Derived, not encoded as rules:** transport (tr), (tr-lift), (tr-cc), base change, DJ_L. In Rocq they are definitions (terms) whose typing is a theorem. They come after the rule, and are optional for the first PR.

## 1. Steps, in order

| Step | File (proposed) | Content | Depends on | Done when |
|---|---|---|---|---|
| D1 | `Core/FibData.v` | `lax_comma X p : Tm` := E ×_X [⟦D¹⟧, X] as a BREP limit term, with `cod`, `eta`, the β-cell of the cotensor, and `rho`. Then `fib_ctx X : Ctx` extending the context by E, p, α, o, a, t, i exactly as in the sheet §7 (t : p ▹ a ≡ (o ▹ η) · β, i : Inv(α · ρ)) | `Core/Brep.v`, `Core/Multimap.v` (the cotensor), `Core/Contract*.v` (≡, Inv) | `fib_ctx` is well formed over any Γ ⊢ X : ⋆, proved once, generically in X |
| D2 | same | `fibmap_ctx b F F′` (h, s, j : Inv(α′ · T_b h · ρ)) and `fibcell_ctx k` as maps into the vertical cotensor X′ ×_{[⟦Dᵏ⟧,X′]} [⟦Dᵏ⟧,E′] | D1 | both well formed; substitution commutes with all three builders (`Core/Subst.v`) |
| D3 | `Core/Desc.v` | The colimit S_T: the initial model of the cocone with one cell of type T (→ or ≡), as a BREP term. (DESC) at level 0: arity `A B C j k`, `fib_ctx B`, `fib_ctx C`, e, s_e, and `Inv e` when T is ≡; type: glue in `fib_ctx S_T`, γ_B, γ_C with their Inv, ζ | D1, D2 | the table entry is valid: arity and type well formed, validity test decidable (Boolean, with a soundness lemma) |
| D4 | same | **Comparison of map objects, in place of the levels** (`reviews/sheet-strangers-reading-2026-12-23.md` §1, D1; checked in `reviews/descent-maps-finite-form-check-2026-12-23.md`). First the map object Fib(F, F′) := ∀(m : (W, E ▸ E′), s : m ; p′ ≡ pr ; p, c′ : α′ ∘ Tm ≡ m ∘ (W ⊗ α), r : |c′| ≡ c_m), a limit with **the parameter W on the left** (D1-a) and Inv as ≡-entries (D1-b), and Map_A(E, E′), the same without c′, r (`reviews/descent-maps-finite-form-check-2026-12-23.md`, checked). This is (DESC-maps) of the sheet §7. Then one finite operation: for F, F′ in `fib_ctx S_T`, Inv of the canonical map Fib(F, F′) → Fib(F_B, F′_B) ×_P Fib(F_C, F′_C), with P := Map_A(j*E_B, k*E′_C) and the two maps h_B ↦ tr_c(F′) ∘ j*h_B, h_C ↦ k*h_C ∘ tr_c(F). P is Map, not Fib, because at T = → the transports are arbitrary maps; Fib ⊂ Map is monic, so at T = ≡ this is the same pullback. No index k, no boundary | D3 | the entry is valid; the examples of D6 use it for decode and for uniqueness of glue |
| D5 | `Core/DescDual.v` | The cartesian image (DESC)ᶜᵒ, through D on `Core/` (N4) | D3, D4, N4's duality | D maps each entry to a valid entry |
| D6 | `Core/DescExamples.v` | Typed instances: the circle S¹ := ⊤ ⊔_{⊤⊔⊤} ⊤ with the glue for (ℤ, succ); the directed circle (second check §3.4); the Gray cylinder as T = → with A = B = C, j = k = 1; a refused instance (T = ≡ without Inv e) | D3, D4 | each checks or is refused by computation |
| D7 (later) | `Core/Transport.v` | tr_c, λ_c, base change, the free fibration, DJ_L as Core definitions; their typing as theorems | D1, D2 | typed, with `Print Assumptions` clean |

## 2. Choices that the Rocq side should not reopen

- **e is arbitrary at T = →.** No comparison, no Inv. This is what makes universality and (coll) work (`archive/descent-universality-and-circle.md` §1).
- **Levels are for any two fibrations**, not only glued ones (H1 of `reviews/homs-of-glued-objects-check-2026-12-23.md`).
- **One symbol with T as part of the index**, not two symbols. The index data of the former carries T, as a label does in `Core/Syntax.v`.
- **No gluing along a cell of dimension ≥ 2.** Higher cells come from Lemma S of `descent-finite-colimits.md`. The induction over a finite index is a theorem for later, not a rule.

## 3. Open on the Rocq side

- Whether `Core/` already has the lax cotensor [⟦D¹⟧, X] as a term with its β-cell, or needs it from `Core/Multimap.v`. If it is missing, it comes before D1.
- How `Inv` of a map, as an arity entry, is written in `Core/` (the contract layer N15 has Inv of cells; Inv of a map is Inv of its identity-comparison or the bi-inverse data).

| Item | Owner |
|---|---|
| D1–D6 | "Move the formalization to Rocq", with this thread answering questions on the statement |
| D7 | after D6, same |
