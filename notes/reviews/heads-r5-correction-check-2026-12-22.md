# Check of the round-5 heads correction (descent at lax index 2-cells)

*Thread "Verify coherence for homwise Steiner diagrams", 2026-12-22. Subject: `conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md` as in PR 1624, with the unchanged r5 prompt and the cores r4 response. By hand, argument level. The script of the response was not run.*

| Question | Verdict |
|---|---|
| Is the old clause wrong? | **Yes.** The response's proof of ∅ ≃ ⊤ holds on my reading of its §§1–3 |
| The correction's short argument | **Had a gap.** Replaced (§1) |
| Part (a), index contexts of dimension ≤ 1 | **No collapse found.** Two presentations agree in every case tried (§2) |
| Part (b), as first worded | **Collapses again over a base that is not a point.** Replaced (§3) |

I passed the old clause in the final readings of both prompts (r4 and r5) earlier today. Those readings compared the text with the spec and tested marked index cells only. The defect is at unmarked ones, and the spec has it too.

## 1. The short argument

PR 1624 said that marking v leaves the colimit S unchanged. That is what the long argument proves at the end; it is not available at the start. In (∞,ω)-categories the unmarked colimit is D² and the marked one is D¹, so a reader would reject the step.

*Replacement.* Compare D² as the lax colimit of ⊤ over the walking 2-cell with D² as the quotient of J ⊗ D¹. The second gives a map J × A → Z with the same ends a, b as the lax cell A ⊗ D¹ → Z. It needs only that restriction to an end of J is restriction along f or g. With A = D¹ and Z = D² this would be a commuting square in D² with r and s as opposite sides, and there is none. This shows that the rule is false in (∞,ω)-categories. The inconsistency inside T is the response's longer argument, and the correction now says so.

## 2. Part (a)

*Why it should hold.* For a lax arrow γ(x) → γ(y), a functor out of the lax colimit into the classifier 𝒰 is an arrow of the lax functor category L(γ(x), 𝒰), and those correspond to all maps E_x → γ(f)*E_y over γ(x) (Gepner–Heine 2608.02592, Thms 1.8.1–1.8.2, as cited in spec §9.2). So the data are determined by S, whatever the presentation.

*Presentations compared.*

| Object | Presentations of dimension ≤ 1 | Data, both ways |
|---|---|---|
| D² | quotient of J ⊗ D¹ | A, Z and a map J × A → Z |
| lax triangle | lax colimit of J → ⊤; D² glued to a commuting triangle | A → B, A → C, B → C and a map A × D¹ → C |
| J ⊗ D¹ | lax colimit of 1 : J → J; two commuting triangles glued along D² | k : A → B, k′ : A′ → B′, a, b and a cell k′a ⇒ bk, pseudo-natural in A |
| D² ⊗ D¹ and D³ | lax colimit of 1 : D² → D²; pasting of D³, with D³ the quotient of D² ⊗ D¹ | the 3-cell is a map A × D² → Z in both |
| B²N | quotient of D²; quotient of BN ⊗ D¹ | an endo-cell of 1_A in A^A |
| lax against pseudo with the same colimit | γ(x) = ∅ | E_x = ∅, so the mark holds automatically |

- *Maps of families.* On D², a cocartesian map has constant components along J, and an invertible comparison with the map J × A → Z. That is an invertible square in Z^A, the same as over the walking 2-cell. At all-pseudo diagrams maps glue without restriction, by universality.
- *Higher cells.* Over S = D¹ with constant families, a cell with invertible comparison is a map (A ⊗ Dᵏ) × D¹ → Z. This agrees with cells (A × D¹) ⊗ Dᵏ → Z that are invertible at the mixed cells along the cocartesian arrows.
- *Iterated colimits.* A 2-cell built in dimension-1 steps gets the pseudo-natural datum, not the lax one. So the old collapse does not return.

These are tests, not a proof that T with (a) is consistent. That rests on the citations above.

## 3. Part (b)

The first wording took the components of E_v "in the cartesian product with the walking cell" over every base. This is right over a point and wrong in general. Let γ be constant at J, with v unmarked and A = ⊤ as fibre. Dimension-1 steps give S = J ⊗ D², and a datum there is any map J ⊗ D¹ → Z, for example a lax square. The cartesian wording allows only J × D¹ → Z. Restriction must land in the allowed data, so every lax square would again have a pseudo one with the same ends, and the collapse of §1 returns.

*The form that agrees with dimension-1 steps.* For v of dimension d ≥ 2 from x to y, E_v is a map over γ(y)

  (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x → E_y,

lax along the base and pseudo-natural along the fibres. It comes from Dᵈ = (Dᵈ⁻¹ ⊗ D¹) with its ends collapsed, and one use of the arrow rule over γ(x) ⊗ Dᵈ⁻¹. It is also the form in spec §9.2's note on all-map descent. At d = 2 over a point it is A × D¹ → Z.

*Consequence for the spec.* DESC₀ at index cells of dimension ≥ 2 follows from the arrow rule by iterated pushouts, so restricting DESC to dimension ≤ 1 loses no gluing of objects.

## 4. Open

| Item | Owner |
|---|---|
| Repair of spec §9.2 with the form of §3, or with the restriction (a) | "Settle the kernel mark judgment" |
| κ_v in terms of the new E_v at d ≥ 3 | same |
| Item 7 of the cores prompt, if a further round is sent | "Get the groupoid core by comprehension" |
