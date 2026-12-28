# First structures over ⋆ restrict along maps of groupoids: a proof in the kernel

*2026-12-28, ledger S139. Thread "Check canonicity of the closure rule". Argument level, **read** (`reviews/first-structures-restrict-over-groupoids-check-2026-12-28.md`): it holds, and R-1 to R-5 of the reading are written in. It proves Lemma T-1 of `reviews/structures-over-the-sort-two-bases-check-2026-12-27.md` and the case (structure), first, of `fixed-families-by-their-form.md` §1. The first proofs of both were wrong (F-1 of `reviews/fixed-families-by-their-form-check-2026-12-28.md`), and what replaced them is an argument in the model. The proof here uses the rules of the schema only, so it holds in every model of them, the syntactic diagrams included. No row of its own is needed for canonicity.*

## 1. The statement

Let k : S′ → S be a map of groupoids. Let Ψ be a first signature over S with a carrier Y over S and over ⋆, *fibrewise:* every source is a fibre product over S and every entry lies over the projection to S. Its entries d : P(Y) → Y lie over fixed values w_d. "Full in ⋆" is read vertically: its source is Y ×_S Y with a map El_y → El_y′. Over a groupoid this loses nothing, since an arrow over σ in S is a vertical arrow after the lift of σ, which is invertible. Let Y be its first structure, with El.

> **Theorem.** k\*Y, with the family pulled back, is the first structure of k\*Ψ over S′.

For k := s : ⊤ → S this is T-1.

## 2. Why the old proof fails, and the idea

The old proof used the right adjoint k_\*. For a structure Z over S′ the points of k_\*Z are sections φ : k⁻¹(s) → Z, and such a point has no good value in ⋆. A limit of the F(φ s′) is wrong already for the entry ℕ.

*The idea:* **take the value from Y.** Pair a section with a point y of Y whose value El_y is that of the section everywhere. The same step was used for lists, in §5 of `reviews/structures-over-the-sort-canonicity-check-2026-12-27.md`. There the value came from a universe T.

## 3. The proof

Let (Z, F) be a structure of k\*Ψ. Put
```
Ẑ  :=  ∀( W;   y : W → Y,
               φ : S′ ×_S W → Z   over S′,
               e : (S′ ×_S W → W) ; y ; El  ≡  φ ; F )                over S by y,   with the family  pr ; El
```
This is a last structure. The source S′ ×_S W is an extension of the carrier W over the groupoid S, which sheet §6 allows. El and F are families over formed objects here, and no last entry ends in ⋆: e is notation for a map over S′ ×_S W between the two pulled-back total objects, with inverse data. Write pr : Ẑ → Y, and ev : k\*Ẑ → Z for the map given by φ. By e, **both preserve the families**: Ẑ has the family pr ; El, and e says that on k\*Ẑ it is ev ; F.

**What is needed of pr and ev.** When e is built below, pr and ev are not yet known to be morphisms. So "fixed values are preserved" is used along every map f that preserves the families, El ≡ f ; F, and not only along morphisms. For leaves and totals the usual proof uses nothing more. For a first structure over ⋆ nested in a value or in a source, it is this Theorem one level down. *So the proof is an induction on the depth of the first structures over ⋆ nested in the values and sources of Ψ.*

**Ẑ is a structure of Ψ.**
- *An entry d.* The source P(Ẑ) is covariant along maps that preserve the families. So put
  - y := P(pr) followed by d_Y;
  - φ := k\*P(Ẑ) ≡ (k\*P)(k\*Ẑ) → (k\*P)(Z), by ev, followed by d_Z;
  - e := the comparison El at d_Y(P(pr) a) ≡ w_d(a) ≡ F at d_Z(ev a). It exists because w_d is fixed: it is the same computed through pr and through ev.

  The value of d on Ẑ is then w_d, as it has to be.
- *Cells over ω.* A cell r of Ψ is given by its value on Y and its value on Z. Both lie over ω, so they agree along e. *[2026-12-28: after the repair of PR 4263 a directed cell of dimension ≥ 2 is an arrow with the source (P(Y), Dʲ), and there is no fibre product. Over a groupoid, k*(P ⊗ Dʲ) ≡ (k*P) ⊗ Dʲ, since both sides preserve colimits, so the argument is unchanged (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]*
- *Full entries.* Let g : El_y → El_y′ be a map, for two points (y, φ, e) and (y′, φ′, e′) of Ẑ over s.
  - Y is full, so there is exactly one u : y → y′ over g.
  - Z is full, so for each s′ in k⁻¹(s) there is exactly one ψ(s′) : φ(s′) → φ′(s′) over g, moved along e and e′.
  - The ψ(s′) form a map of sections: their naturality squares along k⁻¹(s) hold after F, because e is natural in s′, and F is faithful on arrows since Z is full. Higher cells go the same way.

  So (u, ψ) exists and is unique, and Ẑ is full.
- *Groupoids.* If Y and Z are groupoids, so is Ẑ.

**Morphisms.** A morphism g : k\*Y → Z of structures of k\*Ψ is the same as a morphism σ : Y → Ẑ of structures of Ψ together with a cell σ ; pr ≡ 1_Y *between morphisms*. (pr is a morphism, since the y-part of d on Ẑ is d_Y after P(pr). A cell between bare maps would not do, because Map(Y, Y) can have loops.)
- From g: put σ := (1_Y, g, the cell El ≡ g ; F of g). It preserves the entries because g and 1_Y do.
- From σ: put g := k\*σ ; ev. It preserves the entries because ev does, by the definition of d on Ẑ.
- These are inverse to each other by the universal property of Ẑ.

By (lift) and (unit) for Y, morphisms Y → Ẑ exist and any two are joined, and the same holds for Y → Y. So the pairs (σ, σ ; pr ≡ 1_Y) are contractible: σ is the lift, and σ ; pr and 1_Y are both morphisms Y → Y. Hence there is exactly one g. ∎

(unit) for every type C, with (unit-β), follows by contracting along this equivalence.

## 4. What it uses

| Used | Where |
|---|---|
| S and S′ are groupoids | S′ ×_S W is a legal source for every map k only then. For S directed one needs k to be a fibration, and then sections need more care |
| Fibrewise sources commute with k\* | ✓ for fibre products over S, cores, vertical arrows, and maps out of El_a. For a first structure nested in a source it is this Theorem one level down if it lies over ⋆, and the old proof if not |
| w_d is fixed | in e |
| k\*Ψ at s′ is Ψ at k(s′) | literally, so nothing is transported along paths |
| No universe T, no limit of values, no model | |

*Several carriers.* Use one Ẑ_i for each carrier. *The base as a list* (k : B; W : ⋆; v): e also says that v agrees. *A carrier over S alone:* leave out e. Then Ẑ is the product of Y with k_\*Z, and the old proof is the case where the factor Y is dropped.

## 5. Consequences

- **T-1 holds in the kernel.** Over a groupoid S, the fibre at s of a first structure over S and ⋆ is the first structure at s.
- **(structure), first,** in `fixed-families-by-their-form.md`: with k : S → S′ the map of sources given by a morphism, k\*Y′ ≡ Y. The places agree by the recursion there. So fixed families are preserved, and this is a derivation.
- *Canonicity.* `reviews/fixed-families-by-their-form-check-2026-12-28.md` asks for a syntactic version of the lemma in the row of `structures-over-the-sort-canonicity.md`. This is it. A statement derived from the rules holds in every model where the rules do.
- *No circle.* The proof uses the rules for Ψ at the structure Ẑ, whose entries have the values w_d. That these are the same through pr and ev is "fixed" for the values of Ψ's own entries, which are of smaller depth.

## 6. Open

| | Owner |
|---|---|
| A reading of §3 | **done**, holds (`reviews/first-structures-restrict-over-groupoids-check-2026-12-28.md`) |
| Citing it in `fixed-families-by-their-form.md` §1 and in the canonicity note. In the schema: values are preserved along family-preserving maps, and "full" over S is vertical | "Design a universe of ω-categories" |
