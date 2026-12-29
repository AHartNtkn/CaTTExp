# The Rocq kernel against the kernel summary sheet

*2026-12-28, "Move the formalization to Rocq". Ledger S86. `rocq/Kernel/` was written from `spec/kernel-summary.md` §§1–10 (the sheet) and replaces the earlier kernels. This note says where each rule is, what differs from the text, and what was checked. The earlier version of this note, about `rocq/Core/`, is at commit `ead440351`.*

**In short.** Every rule of §§1–10 is in one table, `rule_tm` in `rocq/Kernel/Rules.v`, and there is no rule beside them. No theorem about the table is proved except that types are unique. What the tests show is that the types that the table writes are types, at the instances listed below.

## Where each rule is

| Sheet | Rule | File : name | Differs from the text |
|---|---|---|---|
| §1 | syntax, contexts, substitutions, multimap types, displayed boundaries | `Syntax.v` : `ty`, `tm`, `tel`, `sg`, `entry`, `value`; `Rules.v` : `j_ctx`, `j_ty`, `j_tm`, `subst_ok` | no |
| §1 | →_A only over types with no ≡; ≡ over any type; gaps | `Rules.v` : `s_gap` | no |
| §§2, 5 | (coh) over globular contexts and planar trees, one rule | `Rules.v`, case `coh`; `Coherence.v` : `coherent` | no |
| §2 | SC: exactly one cell | `Coherence.v` : `the_cell`, `SC` | a cell is given as a chain of generators with the right boundary (Steiner's basis), not as an element of ν(K). See (a) |
| §4 | Θ ⊢ct Θ₀ | `Coherence.v` : `step`, `ct` | entries keep their names, and the rest is reordered by "is a permutation of" |
| §4 | (≡) and (con), (con-β) at it | `contracts_to`, case `ePt`; cases `con`, `conb` | no |
| §4 | (eqv), (eqv°) | case `inv` | no |
| §6 | signatures, first, last, the three-line table, X.N | `Places.v` : `entry_ok`, `between`, `from_carrier` | records of sources are data, as the sheet's "elaborator chooses". See (b) |
| §6 | carriers over an object, cells o | entries `proj`, `over`; `Structures.v` : `part_ty` | see (h) |
| §§6, 8 | carriers over ⋆ in four variances, El as one entry, cells o with inverse data | entries `el`, `over_value`, `over_cell`, `star_cell` | see (c) |
| §8 | the two forms of terms of ⋆; every source and entry of Ψ over Core(Z) | `value`, `family`; `Places.v` : `star_term`, `lies_over`, `sliced` | see (f) |
| §6 | structures, morphisms, S(h), 1_σ | `Structures.v` : `sg_ctx`, `mor_ctx`, `one_mor`; `Morphisms.v` : `source_map` | see (g) |
| §6 | (form), (lift) | cases `gen`, `lft` | no |
| §6 | (con) at (lift) and at (mor), with the condition on C | `contracts_to`, cases `eLift`, `eMor`; `Places.v` : `natural` | see (i) |
| §6 | (arrow), for every j | cases `arr` and `eArr`; `Named.v` : `tens`, `mv` | no |
| §6 | residuals on lists | cases `res` and `eRes` | no |
| §6 | (prod), at no factors and at two | `Operations.v` : symbols 0 to 3 | see (d) |
| §7 | χ, cocartesian, T E, Fib(X), lifts | `Limits.v`, section `Fib`, for each variance and side | no |
| §8 | Core, Img, Q, Cube, S, Lifts, gap, Im; (img), (fill) | `Core.v`, `Operations.v` : symbols 4 to 7 | no |
| §10 | opaque definitions | `Rules.v` : `opaque`, `definitions_ok` | no |
| §§6–9 | notions that no rule mentions | `Notions.v` | see (e) |

(a) A cell of dimension n between a and b is a list z of generators of degree n, with ∂z = b − a. By Steiner a cell of νK is determined by its boundary and this chain. That the lists in `Coherence.v` are these cells is a theorem to be proved (Thms 8–10 of the list for the external team).

(b) A record is a number of entries. The relation asks that the source is typed over that many entries, not that the number is the least.

(c) An entry over ⋆ has one source. A source list S⃗ is written with the tensor S₁ ⊗ … ⊗ Sₙ, which is how the sheet defines a family on a list. A directed cell of dimension k ≥ 2 over ⋆ is written as an arrow with the input ⟦Dᵏ⁻¹⟧, as on the sheet, and the relation refuses the other form.

(d) The sheet says that (prod) inverts the lift of the two projections. The second symbol says that the composite of |c| with m is the composite of the universal multimap of A ⊗ B with can : A ⊗ B → A × B. By (unit) for the first structure this is the same map, up to ≡.

(e) Written: hom objects, function objects, sums, pushouts, the circle, streams, ⟦Θ⟧, C_kC and P_m(C), `grpd_k` with its form over a base, `trunc n` for every n with its form over a base, |W|, maps of fibrations, mix(A|B) for two inputs, and pseudo for cells in the first gap. Not written: pseudo for cells in the last gap, mix for a cut of a longer list, lim_Θ and colim_Θ, the k-th free groupoid for k ≥ 2, a universe that is full over ⋆ as an example, the dual D and the mirror M.

(f) "Fibre product over Core(Z)" is a relation, `lies_over`, that gives the projection of a source. It accepts Core(Z), the carriers, their total objects, terms of ⋆ over Core(Z), each of these with a disk, K ↓ X and X ↓ K for K over Γ, the fibre product of X with a term of ⋆, and first and last structures that are themselves over Core(Z). The projection has to be the one that the relation gives, up to equality of terms and not up to ≡. Apart from a disk every source is one place. A tensor K ⊗ X is not a fibre product, and K × X stands in its stead. A cell r : u → v is given with a cell o : u ; q′ ≡ q and any cell ω from u ; q′ to v ; q′ (`based`). Here v lies over the projection by the composite of ω and o, and then r is over the identity, as the sheet says.

(g) (mor) also takes a signature whose last entry is d without its cell o, or the map of a cone without its cell over the apex. The sheet says that an initial part has all of an entry over ⋆ or none. The type of the component at o uses (con) at the part with d alone. No other part is accepted.

(h) A cell r : u → v is declared over ω : u ; p → v ; p. The sheet first had ω : w_u → w_v and moved r along the cells o of u and v. That is the same datum, but w_u is found by recursion on the body of u, so unfolding an opaque definition in u would have changed the type of o_r. The sheet now has the form of the table, and the other form is notation (S160 (iii)). The tests have r : d → d over a cell ω₀ : w → w moved along o_d, which is accepted, and over ω₀ itself, which is refused.

(i) In the condition on C at (mor), a cell w → w′ of families is a map W → W′ of the total objects with a cell that says that it lies over S. So the condition admits the type of maps W → W′, and types of cells ≡ between maps W → W′ or W → S (`natural_cells`, `natural_over`), and w ≡ w′ with all types of cells ≡ over it (`natural_values`). It does not ask that a map W → W′ in C lies over S. By conjugation with W ≡ w₀, which is Lemma F of `morphisms-by-contraction.md` §8a for the objects alone, this too is derived. The component of a morphism at a cell of a cone does not need this clause: its C is a type of maps from an object over Γ to the total object W′, which is covariant. *Since 2026-12-29 the clause w → w′ is no longer on the sheet (S165), so `natural_cells` can go. `natural_over` stays, for the second part of w ≡ w′.*

A family over Γ is given by the eight terms of Fib(N). They are premises of the rules for signatures and of (con) at (mor) (`entry_premises`, `families_ok`), since the types of the entries mention only the total object and its map.

## What was checked

`rocq/Tests/run.sh` runs a checker extracted from the table. The checker is not proved. Its answer "yes" on a term means that the premises hold at any depth, that every type that is found equals the one that is asked for, and (since 2026-12-28) that the type of the term is a type.

`checker/cross-check.sh` runs the same table on the checks and coherences of the native checker's vignettes, about 6,900 items (`Tests/replay.ml`; `checker/README.md`, "The second check"). It found that the type of mv was ill formed when the free arrow is not the last input, and that X ↓ N had its two legs in the other order than on the sheet. Both are repaired. What is left is in S160.

- **The named terms:** composites and whiskerings in dimensions 0 to 3, cells at the free arrow, mv.
- **Every former:** (arrow) at j = 0 and 1 with (con) along it, residuals on both sides, (eqv) between objects and between multimaps, the types of all eight operation symbols.
- **Signatures over objects:** ℕ, monoids with associativity, cells up to dimension 2, a list source that contains a tensor, a carrier over an object, two commas. For each: all components of 1_υ and of [υ], and the telescopes of (lift) and (mor).
- **Signatures over ⋆:** a point over a family, an arrow between points in each of the four variances, and ≡ between points (with inverse data), between arrows and between cells ≡. Cones with cells → and ≡ between families, and ≡ between those, also between two cells F ≡ G. A carrier beside a carrier over ⋆ with a binary operation. A small universe with a function object, Core(X × X) → X over (a, b) ↦ Hom_⋆(El_a, El_b).
- **The identity morphism at El** (`SelfPull.v`). A morphism has at El an equivalence of the total objects over the base. For 1_σ this is E ≡ E ×_X X, and its term was only described in `rules-typed-at-every-signature.md` §4. It is now written, with (unit) and (nat) for the pullback.
- **The components of [υ] over ⋆** (`Tests/run.sh slow`), for a point, two carriers, an arrow between points, and the small universe. In these tests a term is checked in the shortest context that it needs, so they take weakening for granted.
- **79 judgments that must fail,** among them the interchanger in the wrong direction, two cells f ; g → f′ ; g′, contravariant places, a base in a last signature, "constantly X", a directed 2-cell over ⋆, a wrong record, and the examples of the next section.

## Found by the check

"Review the Rocq port" read the kernel against the sheet and found three side conditions that were too weak. Each one made the rules inconsistent.
1. *A family over Γ was not checked to be a fibration.* Only E and p were typed, so every map p was a pullback of El. The rules now have all eight parts as premises.
2. *A signature could contain a part of El.* With E, p, α alone, (con) at (mor) joins any two maps α, α′. See (g) for what is left.
3. *A term U(Ψ) was not checked to lie over Core(Z).* See (f). The sheet refused one of the two examples and not the other, (W; p : W → Core(Z); p ≡ ! ; c). Its §8 has the condition for entries now (S157, `structures-over-a-base.md` §4a).

A second reading found that a term of ⋆ used as a source inside another one was not checked in the same way. It is now (`lies_value`).

*The sheet against its proofs* (S158) named three more places where the text over ⋆ allowed too much. The kernel has none of them, and there are tests. A value of a cell ≡ between cells of families is θ with the cell that says that θ lies over the source (`over_cell`, `star_cell`). A cell F → G at ⋆⁻ is a map from G to F (`star_ends`). A cell over ⋆ stands in the gap of its side only (`ok_over_cell`).

A third gap was found by the thread that writes the specification for the external team. An entry r : u ≡ v between multimaps into a carrier over ⋆ has a value ω, a map of total objects over the source. The sheet says that F ≡ G is an equivalence over S⃗, but the kernel took any map ω, as it does for u → v. The signature is then inconsistent: with a point whose family is ⊤ and one whose family is ⊤ ⊔ ⊤, both over ⊤, a cell ≡ between them over a map ⊤ → ⊤ ⊔ ⊤ gives ⊤ ≡ ⊤ ⊔ ⊤. The entry `over_cell` now carries inverse data for the map S ×_u E → S ×_v E that ω gives, exchanged for cartesian families, and `inverse_ok` types them. They are terms given with ω and not new variables, which would only assert that ω is invertible. Cells of higher dimension have none, since their values are cells already. The tests accept z ≡ z over the identity of its family with the inverse data of an identity, and refuse it with none and with those of another map.

A fourth gap was found with the runnable checker (S166). In "d over w" the sheet says that w is a term over the entries before d. The kernel did not check it, so z over z ; El, r over its own transport and d over d ; p were accepted, and these say nothing about d. All rules for the value of an entry have the condition now, with the cell c and the inverse data. The cell that an entry of a term U(Ψ) → Core(Z) lies over had the same gap (`right_base`): with r ; 1 over itself, Ψ was the free loop, which pullback does not preserve. The values that the tests used for r : z → z and r ≡ r were of this kind. They are now the projection of S ×_z E to E, and refl with the point of its (con).

Also settled with it: a carrier has one base, apart from Core(Z) in Ψ, and an entry may start from E and not end in it. The condition on C at (mor) does admit a type C that ends in E, which the components at the entries over ⋆ need.

The checker also accepted a coherence for a cell that does not exist, when the search had no generators. The relation was right. The tests contain all of these examples.

**Found on the way.**
1. In a tower over ⋆, U(Ψ) → Core(Z) may use Core(Z) itself as an object, and of the carriers around it only that. A first version of the relation refused Core(Z) inside Ψ when Z contained a carrier, and so refused every function object of a universe.
2. The source of the relation "X.N" needs the carrier in the open place of the comma, so X × I in Core(Y) has to be read as X ↓ I and not as I ↓ X.
