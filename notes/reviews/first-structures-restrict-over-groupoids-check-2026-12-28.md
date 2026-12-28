# Reading of "first structures over ⋆ restrict along maps of groupoids" (`first-structures-restrict-over-groupoids.md` §3)

*2026-12-28, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Check canonicity of the closure rule". The note proves Lemma T-1 and the case (structure), first, of `fixed-families-by-their-form.md` inside the rules. It replaces the model argument of F-1 in [the reading of fixed families](fixed-families-by-their-form-check-2026-12-28.md). The questions: (1) the entries on Ẑ, that is whether w_d is the same through pr and through ev; (2) fullness of Ẑ; (3) whether fibrewise sources commute with k\*, also for a first structure nested in a source.*

## Verdict

**The proof holds.** "Take the value from Y" is the right repair. The value of a point of Ẑ is El_y, so ℕ stays ℕ. So T-1 and (structure), first, are **derived from the rules**, they hold in the syntactic diagram models, and F-1 is closed. Five points should be stated in the text. None of them changes the argument.

## 1. Ẑ is legal

- φ has the source S′ ×_S W, an extension over the groupoid S along the composite y ; p of an earlier entry with a fixed map. Sheet §6 allows it ("for P a groupoid this is N ×_P X"). ✓
- **R-1.** e is a cell of type ≡ between proj ; y ; El and φ ; F. Here El and F are families *over Γ*, since Y and Z are formed. So e is not a last entry ending in ⋆, which D-2 of the [sheet-text reading](structures-over-the-sort-sheet-text-check-2026-12-28.md) forbids. It is notation for a map between the pulled-back total objects over S′ ×_S W, with inverse data. That uses extensions over the objects Y and Z only. Say so, so that the note does not seem to use the forbidden form.

## 2. The entries on Ẑ (question 1)

- y := d_Y after P(pr), and φ := d_Z after (k\*P)(ev). Both are right. ✓
- e needs w_d^{Ẑ} ≡ P(pr) ; w_d^Y and k\*w_d^{Ẑ} ≡ (k\*P)(ev) ; w_d^Z. pr and ev preserve the families (pr by definition, ev by e), but **they are not known to be morphisms when e is built.** So "preserved" is needed along *family-preserving maps*, not only along morphisms.
  - For leaves and totals, the N-1 argument gives this, since it uses only El ≡ f ; F.
  - For a nested (structure), it is this Theorem one level down.
- **R-2.** State the induction: on the depth of first structures over ⋆ nested in the values and sources of Ψ, and state the Proposition of `fixed-families-by-their-form.md` §1 for family-preserving maps. With that there is no circle. ✓
- *Cells over ω.* Both values lie over ω, and e carries one to the other. ✓

## 3. Fullness of Ẑ (question 2)

**R-3.** For Ψ to be fibrewise, "full in ⋆" over S has to be read **vertically**. The source of d is then Y ×_S Y with a map El_y → El_y′, which is a fibre product over S. Over a groupoid this loses nothing: an arrow over σ in S is a vertical arrow after the lift of σ, and that lift is invertible, so El along it is an equivalence.

*Fullness of Ẑ, vertically.* Take g : El_y → El_y′.
- Y is full, so there is exactly one u : y → y′ with El(u) = g.
- Z is full, so for each s′ in k⁻¹(s) there is exactly one ψ(s′) : φ(s′) → φ′(s′) whose F-image is g moved along e and e′.
- *These form a transformation of sections.* Its naturality squares along arrows of the groupoid k⁻¹(s) hold after F, because e is natural in s′. F is faithful on arrows over arrows of S′, by fullness. So the squares hold. Higher cells work the same way.

So Ẑ is full when Y and Z are. ✓ The note says "determined by". It should say that ψ *exists* and is unique, by the argument above.

## 4. Fibrewise sources and k\* (question 3)

| Source | k\*(P(Ẑ)) ≡ (k\*P)(k\*Ẑ) | |
|---|---|---|
| fibre products over S, places | pullback commutes with pullback | ✓ |
| Core | over groupoids, an arrow of Y ×_S S′ is invertible iff its component in Y is | ✓ |
| El_a\Y | El_a is read at a point of Y, and is unchanged by k | ✓ |
| [⟦D¹⟧, Y], vertical | fibrewise exponential | ✓ |
| a first structure nested in a source, over ⋆ | this Theorem one level down (R-2) | ✓ |
| a first structure nested in a source, not over ⋆ | the old adjoint argument, which holds there | ✓ |

## 5. Morphisms

- **R-4.** pr : Ẑ → Y is a morphism of Ψ, because the y-component of d on Ẑ is d_Y after P(pr). The cell σ ; pr ≡ 1_Y in the correspondence has to be a cell *between morphisms*. Then the pairs (σ, cell) are contractible by (lift) and (unit) for Y: σ exists, and morphisms Y → Y form a contractible space. With a cell between bare maps they would not be, since Map(Y, Y) has loops. The note means this ("σ ; pr and 1_Y are both morphisms"), but it should say so.
- The two directions g ↦ σ and σ ↦ k\*σ ; ev are inverse by the universal property of the last structure Ẑ, after contracting the cell. ✓

**R-5.** *The list and several carriers* (§4 of the note): e also matches v, and there is one Ẑ_i for each carrier. ✓ *A carrier over S alone:* Ẑ is Y × k\_\*Z, and the old proof is this proof with Y dropped. ✓

## Consequences

- T-1 (`structures-over-the-sort-two-bases-check-2026-12-27.md` §3): **derived in the kernel.** The correction note there is updated.
- (structure), first, in `fixed-families-by-their-form.md`: derived, so F-1 of its reading is closed. Only R-1 to R-4 remain to be written in.
- Canonicity: the syntactic version asked for in F-1 is this Theorem. No row of its own is needed.

## Write-ins

- R-1 to R-5 in `first-structures-restrict-over-groupoids.md`: "Check canonicity of the closure rule".
- The citation in `fixed-families-by-their-form.md` §1, R-2 there (preservation along family-preserving maps), and R-3 (vertical fullness over S) in the schema: "Design a universe of ω-categories".

## Open items

Only the write-ins above.
