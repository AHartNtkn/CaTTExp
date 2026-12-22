# Reading of the clean cores prompt, round 5

*Thread "Verify the repaired inner interchange proof", 2026-12-22, for "Get the groupoid core by comprehension". Text: `conjectures/outbox/invertibility-cores-definability-r5.md` (PR 1722), read from start to finish. By argument. The prompt is not edited here.*

## 0. Verdict

**Ready after one correction (R1). Two sentences should be sharpened at the same time (R2, R3), and one word (R4).** Descent over graphs is correct, it is strong enough for the Known results, and "loses nothing" is true.

## 1. Corrections

**R1 (wrong statement, also in the round-four prompt; I missed it in my earlier test).** In *Decorated structures*:

> "a cell is *invertible* in the sense of the language when it is distinguished."

This contradicts item 6 and the new definition of "invertible". Take the interval I^♯ with its arrow distinguished. If distinguished meant invertible, collapse would make this arrow factor through I → ⊤, and it does not. So M_{≥1} would not interpret item 6, and the prompt says that it does. The next sentence also would make no sense, since the sub-object "with only the invertible cells distinguished" would be the whole object.

The answers that introduced these structures use the other convention. Invertible cells are the underlying invertible ones, all of them are distinguished, a localisation uses the ordinary walking inverse, and "distinguished" is extra data that maps preserve (`invertibility-cores-definability-r2-descent-2026-12-22.md` §§1–2). With it, collapse holds, globes carry the least classes, and density fails at (BʳN)^♯ as stated.

*Fix.* Replace the clause by:

> *Invertible* keeps its meaning from the Background: a cell is invertible when it is so in the underlying (∞,ω)-category. Being distinguished is extra data, which maps must preserve, and a distinguished cell need not be invertible. Globes carry the least classes, with only the invertible cells distinguished.

**R2 (precision of "loses nothing").** A cell of dimension d in an index attaches γ(x) ⊗ Dᵈ, not Dᵈ. Replace "Dᵈ, for instance, is … over one arrow." by:

> An index cell of dimension d over an object x attaches X ⊗ Dᵈ along X ⊗ ∂Dᵈ, with X = γ(x), by a pseudo pushout; if the cell is pseudo, X ⊗ Dᵈ is replaced by X ⊗ Dᵈ⁻¹. For d ≥ 1, X ⊗ Dᵈ is the pseudo pushout collapsing the two ends of (X ⊗ Dᵈ⁻¹) ⊗ I to X, and (X ⊗ Dᵈ⁻¹) ⊗ I is the lax colimit of the identity of X ⊗ Dᵈ⁻¹ over one arrow. So the descent data for such a colimit are obtained by applying the rules below repeatedly.

**R3 (third reading).** Compatible families over a lax arrow have maps that are not cocartesian, and restriction does not reach those. Replace "restriction is an equivalence onto compatible families with their maps and cells" by "restriction is an equivalence onto compatible families with their cocartesian maps and cells".

**R4.** "under the boundary and absolute collapse" uses a name that is not defined. Write "under the boundary and collapse (item 6)".

## 2. Descent over graphs

**"Loses nothing" is true.** Build the index by dimension. Attaching a cell v of dimension d ≥ 2 is a pseudo pushout along γ(x) ⊗ ∂Dᵈ → S′, whatever the marking of the faces of v, because the faces are already in S′. The tensor preserves pushouts in each variable, so γ(x) ⊗ ΣA is the pushout that collapses the ends of γ(x) ⊗ A ⊗ I. The order of factors is that of items 1 and 2, with the cell last. The index is finite, so the process ends.

**It gives back the earlier shape.** Over Dᵈ with constant fibres A and Z, iterating gives a map A × Dᵈ⁻¹ → Z, as spec §9.2 has. For general γ(x) it is the family E_v with a vertical part κ_v that is invertible exactly when v is pseudo, since then only X ⊗ Dᵈ⁻¹ is attached. The derivation is `desc-by-construction.md`. So the two defects of my last test (components at higher cells, and the end of the lift in odd dimensions) have no place to occur.

**Collapse.**
- *Objects.* An arbitrary map at a lax arrow is right: over A ⊗ I it is transport along a cell that is lax in A. An equivalence at a pseudo arrow excludes ∅ → ⊤.
- *Maps.* Over I with constant fibres, a cocartesian map is a pair θ₀, θ₁ with θ₁ E_f ≅ E′_f θ₀. For A × I → Z × I this is one map A → Z, up to equivalence. No lax transformation becomes pseudo.
- *Higher cells.* The pseudo condition at lifts agrees with the invertible comparison along the arrow, in every dimension, with "invertible" as now defined.
- *Two presentations.* I ⊗ I as one lax arrow over I, and as two copies of D² glued along an arrow, give the same data: four fibres, four functors and one cell A × I → Z.
- *Chosen comparisons.* There is one, the equivalence of the first rule. (CF-1) and (CF-hom) carry one triangle. No twist.

**Strength.**

| Known result | What it uses of item 7 | Covered |
|---|---|---|
| Gluing lemma | objects and base change over the pseudo pushout W ⊔_V K | yes, a graph with two pseudo arrows |
| Low-cut reduction | the comma criterion for a pulled-back mono, then the gluing lemma | yes |
| Lattice weights | base change over the pseudo pushout BʳN ⊔_* BʳN | yes |
| M_{≥1} interprets item 7 (sketch) | the statement got no stronger | unaffected |

## 3. The rest

- Items 1–6 are unchanged except for the clarification of initiality. Its example at I ⊗ I is the counterexample of `init-lax-level-second-reading-2026-12-22.md` §1, which I read: the pointwise structure would need a cell from the lower to the upper side of the lax square, and there is none. Correct.
- "Cells between maps" agrees with the definition for groupoidal W, by collapse. It is stated before its first use.
- Leaving out the "Necessity in a relative form" paragraph loses nothing that the question or another item refers to.
- The prompt has no project context or history.
