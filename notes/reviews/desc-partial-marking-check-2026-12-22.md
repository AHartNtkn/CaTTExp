# Check of PR 1519: the DESC filler of an invertible cell at a partial marking

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger E11. Subject: `marks-soundness.md` §11.2, spec §3.3 (LIFT-inv) and §9.2. Argument level; the cited papers were not reopened. Relative to the same citations and cell-match assumption as DESC's own soundness row.*

## Verdict

- **(i) holds at every μ.** If θ is inv, its filler v is inv. No counterexample at an unmarked arrow.
- **(ii), listed as open, has a positive answer** under the same assumptions: for θ cocartesian but not invertible, v can be taken in Fib(S), so its naturality cells at ℓ^♮ are inv.
- One reading must stay explicit: "θ inv" includes the comparison cells along the unmarked variables.

## 1. The unmarked arrow

Take Γ = (x, y, h : x → y) with h unmarked, over the point. Then S = D¹. Descent data are functors F : E₀ → E₁, by any map, not a pullback. A 1-cell θ from F to F′ is (θ₀, θ₁, c : F′θ₀ ⇒ θ₁F).

- **The inverse.** An inverse of θ has components θ₀⁻¹, θ₁⁻¹ and a comparison F θ₀⁻¹ ⇒ θ₁⁻¹F′. Conjugating c gives a cell θ₁⁻¹F′ ⇒ F θ₀⁻¹, which is the wrong direction. The right one is the conjugate of c⁻¹. So the worry was the right place to look, and what is needed is exactly that c is inv.
- **c is inv, twice over.** It is a component of θ, and the side condition of DESC_{k+1} at a partial μ also asks for it.
- **If the premise looked only at the vertices, the clause would be false for general cells.** Take E₀ = ⊤, E₁ = D¹, F′ = 0, F = 1, θ₀ = θ₁ = 1 and c the arrow 0 → 1. The vertices are inv and θ is not invertible. The side condition excludes this θ.
- **Higher cells.** For a (k+1)-cell the comparison along h is a cell one dimension up, between whiskered vertex components. The same conjugation gives the inverse's comparison from the inverse of that cell. The same applies to unmarked variables of higher dimension.

So the inverse of an invertible θ is again in Desc^μ_cc: its vertex components are equivalences, hence cocartesian, and its comparisons are inv.

## 2. The proof of (i)

E : Fib(S) → Desc^μ_cc is an equivalence (citations of §9.2), and θ is invertible in Desc^μ_cc by §1. E reflects invertibility, so v is inv. This is the same as PR 1519's argument. It uses only that Desc^μ_cc is closed under inverses. That R_μ is mono also holds, since the inclusion is cut out by replete conditions on cells of each dimension, but it is not needed separately.

The claims about components are right: v inv makes each component inv, comparison and naturality components included.

## 3. (ii)

Question: for θ cocartesian and not invertible, are v's naturality cells at ℓ^♮ inv?

θ is a cell of Desc^μ_cc by the side condition. Interpret the filler as v := E⁻¹(θ), which is a cell **of Fib(S)**. In Fib(S) the component on ℓ^♮ is typed into the marked cotensor (spec §9.2, "Its k-cells are read componentwise"), so its squares are pseudo and the naturality cells are inv. The filler is a named head, so its interpretation is ours to choose, and this choice satisfies R_μ v ≅ θ.

So the clause "at a partial μ, the mates of v at ℓ^♮ are inv" is sound to add. It is not needed on C5⁺'s path. At μ = all without a cocartesian condition on θ it is false, since θ and v may then be any map over S. v itself is still not inv when θ is not.

## 4. What this does not cover

- The match between the kernel's componentwise k-cells and the cited mapping objects, open in spec §9.2, is assumed for (i) and (ii).
- Route (B)'s use of (i) also assumes that the DESC heads' transitions are realised as lifts (§11.2 there). I did not check the encoding.
