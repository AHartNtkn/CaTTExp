# The Rocq kernel against the kernel summary sheet

*2026-12-23 (§7 row updated the same day for `FibData.v` and PR 3425; updated again for the joined table `Kernel.v` (PR 3441), for PRs 3431, 3442, 3450 and 3478, and for the sheet of PR 3488: (nat) by contraction, (tensor) in place of the clause for arrows into a limit; and for PRs 3485, 3519, 3535 and the sheet of PR 3526: (unit) by contraction), thread "Audit the Agda formalization's honesty", asked by the coordinator. Read against main at 7bbfb65d: `spec/kernel-summary.md` §§1–9 and `rocq/Core/` (each file's header, its rows, and the tables that use them). `rocq/Kernel/` is the earlier kernel with marks. It is not compared rule by rule, since the plan removes it as a whole (`port-scope.md`, "Kernel without marks").*

## What "the kernel" is in Rocq today

`Core/Kernel.v` (PR 3441) is **one table** whose heads are the sum of the formers' names: the coherence rule (plain, via, eqv), the rows of `Structures.v`, descent (`Desc.v`), and opaque definitions. `bare_kernel` is that table with no definitions. `StructuresExamples.v` and the files built on it (`CotensorsExamples.v`, `CoinductiveExamples.v`) run in it.
- `kernel_subst`, `kernel_type` and `kernel_unique` hold for it, because they hold for every table with no hypothesis on the rows (`Typing.v`, `Subst.v`). A former that joins cannot break them.
- The general case (coh′) (`via_name`) puts no limit on the heads in Δ or A, so it applies at types that mention structure terms. Its pattern is plain and operation-free. No example yet runs (coh′) at such a type in this table.
- `kernel_natural` (unfolding definitions) takes `family_natural` for the structure rows as a premise. That is open (`port-scope.md` N20). It is needed: opaque definitions are the kernel's form (sheet §10), and this is the proof that they add no power (`registry_conservative`). `Abbreviations.v` is a statement about expanded terms and does not replace it.

Not in the table yet:
- `ConeCells.v`: since (tensor), its rows are no kernel rules (N24);
- `ImgCells.v`, which keeps its own table;
- `brep_table` (`BrepNatural.v`), and the example tables of `BrepPhi`, `CoreLimit` and `GrpdDatum`.

`KernelCells.v` has the main results about cells of type ≡ (refl, induction, |c|, (eqv), Lemma E, inverses are a property) in this table, with definitions. They need only that the table has the rows of the globular rule at indexes whose coherences hold coherences only (`kernel_globular`). `ContractEvery.v` has the same for `kernel_table` of `ContractTable.v`, which has coherences and definitions only. `KernelContraction.v` has the results about contraction for this table, with planar patterns and definitions: the rule accepts exactly what some order of steps contracts (`kernel_accepts_iff`), all orders agree (`kernel_runs_agree`), and κ is typed (`kernel_kappa_typed`). That Δ and A determine an index (`contraction_unique`), and duality, are proved for `kernel_table` only.

"In kernel" below means "in `Kernel.v`'s table".

No file of `Core/` imports `Kernel/`. `Side.v` imports `DesArity`, `DesIdentity` and `DesComposition`, but only for combinatorial lemmas about disk and composition contexts. The (DES) rows are not imported. Those files are on N5's removal list, so the lemmas have to move before the files go. `Cylinders.v` (used by `BrepPhi`'s β) runs `Naturality/` on the earlier raw syntax.

## Key

- **exact:** the file states the sheet's rule.
- **restricted:** some instances only. The restriction is stated in the file header unless the row says otherwise.
- **older:** the file states an earlier form of the rule, not the sheet's.
- **missing:** no file states the rule.


## The table

| Sheet | Rule | Rocq file : name | Status | In kernel | Not in the header | Owner of what is left |
|---|---|---|---|---|---|---|
| §1 | syntax ⋆, →, ≡; terms x, coh, h[σ] | `Syntax.v` : `Ty`, `Tm` | exact, plus extras: `former k ix s` carries every former, and `tformer` (type formers) is not on the sheet. No table has type rows except through `Definitions.v`, so `tformer` is unused | yes | `tformer` is not justified against the sheet | "Move the formalization to Rocq" |
| §1 | displayed boundaries: coh_{Δ,A}[σ] for (coh), with C displayed only in (coh′) | `Contract.v` : `index`, `d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep …))))` | **exact up to stored values** (updated 2026-12-23). C is not displayed in (coh). Γ₀, A₀ and the order of Γ₀ are stored, because a term is read by recursion on its index, and the row computes them from (Δ, A) and compares. Δ and A determine them (`contraction_unique`) | yes | — | |
| §1 | structural rules, (op), pasting contexts (pss/pse/psd) | `Typing.v`; `Side.v` reuses `Pasting`, `PastingCheck` | exact | yes | — | |
| §1 | Γ ⊢ t : (X⃗ ▸ Z), the multimap judgment | `Multimap.v` : `mm_list` (the list former ⟪S₁…Sₙ⟫ as an object), so a multimap is a map ⟪S⃗⟫ → Z | **older**: the sheet has no list object. Its multimaps are a judgment, read as X₁ ⊗ … ⊗ Xₙ → Z. The nullary list is `mm_nil` (PR 3485). The header says that using the lists only as sources is intent, not enforced | yes (`multimap`) | — | "Settle chapter 8's multimap judgment" |
| §2 | (coh), operation-free premise, SC | `Contract.v` : `plain_name` with `globular_accept`; `Side.v`, `GraySupport` | exact. `mixed_*` refuses via, eqv and every non-plain former at every depth | yes | — | |
| §2 | (coh) over planar trees, same rule | `PlanarRule.v` (`accept` = guarded globular half or `slot_side`); `PlanarTree.v` (`tree_accept`) | restricted: dimension 2, trees without cells or a chain of cells at one vertex, no input word, no gaps | yes: `Kernel.v`'s rule takes `tree_accept` | the guard of the globular half is deep: it descends into the indices of nested plain formers (`ContractDeep.v`) | "Settle chapter 8's multimap judgment" |
| §3 | contexts as bases | `Typing.v` | exact | yes | — | |
| §4 | contraction, Θ ⊢ct Θ₀ | `Contract.v` : `contraction`; `ContractComplete.v`, `ContractOrder.v` | exact for (coh), where every cell of type ≡ goes (updated 2026-12-23): computed from Θ, in a fixed order, and it accepts what some order accepts (`accepts_iff`), with one result (`contraction_unique`). For a displayed set C, as in (coh′), the same fixed order is used, and both statements are proved (`ContractChosen.v` : `chosen_contracts_iff`, `runs_agree`). What is left is found in the order of Θ, and Θ₀ may list it in another one. The row has a premise that κ is a substitution. It holds exactly when Θ₀ is a context and is Θ after contraction (`ContractPremise.v` : `premise_iff`), so it says no more than the sheet's Θ ⊢ct Θ₀. All of these hold in the kernel's one table (`KernelContraction.v`), except `contraction_unique`, which is proved for the globular condition | yes | — | "Move the formalization to Rocq" (N15) |
| §4 | (coh′) with a pattern | `Contract.v` : `via_name` | exact up to the display above | yes | — | |
| §4 | (coh-β) | `Contract.v` : `via_name` with flag | exact | yes | — | |
| §4 | (eqv), eqv° | `Contract.v` : `eqv_name` | restricted: B must be ⋆ or an arrow type (`has_arrows`). Parallel multimaps are covered only as arrows ⟪S⃗⟫ → Z, and "t in any gap" not at all | yes | gaps (Core has none) are not mentioned in `Contract.v` | "Settle chapter 8's multimap judgment" |
| §4 | refl, \|c\|, Inv(t) as notation | `Contract.v` : `refl_`, `arrow_of`; `ContractEvery.v` | exact, in every dimension | yes | — | |
| §4 | derived: induction, Lemma E | `InductionEvery.v`, `SameArrow.v`, `ContractEvery.v` | exact for types of cells. Lemma E⁺ is `ArrowProperty.v`, and `PropertyEvery.v` has Inv(t) as a property at every level. Multimap types are open | yes | — | "Decide whether the kernel needs marks" (S105) |
| §6 | object data `grpd_k` = Inv(ev_k) | `StructuresGrpd.v` (PR 3535): the label (j, inv) on a carrier of a last signature adds c_j : a ≡ b and r_j : \|c_j\| ≡ u at C₁(X_j); the lift's arity includes them. Also `GrpdDatum.v` | restricted: k = 1. `GrpdDatum.v` is over `BrepPhi`'s cotensor. The header now names Inv(ev_1) as the sheet's datum and the section form as the earlier one (PR 3431). The file only checks that both telescopes are well formed | no | — | "Derive groupoid marks from the core" (N11) |
| §6 | `trunc n` | see the §9 row | restricted | yes | — | "Derive groupoid marks from the core" (N18) |
| §10 | opaque definitions as operation symbols | `Definitions.v`, `Registry.v`, `ContractTable.v` : `with_definitions`, `definitions_conservative` | exact | yes | — | |
| §8 | operation symbols (img), (cells) | `ImgCells.v` : `op_rows` (img_c, img_d, cells_c, cells_d) | restricted: the symbols are rows, and they are checked at **stand-in formers**. Core, ι, Img, the fibre product, its diagonal, the factorisation, Cell and Cell(f) are section variables, and in `ImgCellsExamples.v` they are opaque heads with an arity and a type only. So it is not shown that the premise is read at the sheet's diagonal or factorisation map. Validity beyond typing and soundness are open | no (own table) | — | "Derive groupoid marks from the core" (N16, N17) |
| §6 | (prod), (tensor) | see the (prod) row below | (A1) only; the rest missing | no | — | "Encode BREP at general diagrams and its inverse laws" (N23); "Encode limits as last structures in Rocq" (N24) |
| §6 | signatures: carriers, operations (S⃗ ▸ T), cells → and ≡ | `Structures.v` : `signature`, `shape_of` | restricted: one source per operation, S and T a carrier or an object over Γ, cells of dimension ≤ 3 with entry or simple ends, no μΔ′ or ∀Δ′, no N ×_P X, no `grpd_k` datum on a carrier | no (own table) | — | "Prove SUB's binder laws" (stage 2b); "Settle chapter 8's multimap judgment" (dimension 3) |
| §6 | (form), (gen) υ, (lift) [σ], first with a base | `Structures.v` : `st_rows`, `s_form`, `s_gen`, `s_lift`, `s_lift_cell`, `based` | restricted to the signatures above. The unit cell at a 3-cell with composite ends is not built (its row's result fails its check) | yes | the comment above `Gd` in `StructuresExamples.v` says dimension 3 is not in. After PR 3353 that is stale | as above |
| §6 | (unit), (unit-β) | `Structures.v` : `s_unit` | **older**: only [υ] ≡ 1_υ at the carriers. Since PR 3526 the sheet's (unit) is a contraction rule like (nat): a p at h := [τ] gives p⦃h⦄ for every morphism h between τ and υ, with C displayed and no condition on it | yes | — | "Prove SUB's binder laws" (with N25) |
| §6 | (nat), (nat-β) | `Structures.v` : `s_nat`, `s_nat_beta` | **older**: nat_c(h) : c[σ] ; T(h) ≡ S(h) ; c[τ], with the type of a morphism computed. The sheet's (nat) (PR 3488) is by contraction: p : C[σ, 1_σ] gives p⟨h⟩ : C for every h, with C displayed | yes | — | "Prove SUB's binder laws" (N25) |
| §6 | (former clause, replaced by (tensor) on the sheet) arrows into a limit: (lift), (unit) at a cell entry with source X | `ConeCells.v` : `cc_rows` (`cc_name` k = 1, 2, β at operations) | restricted. No kernel rows since (tensor) replaced this clause on the sheet (2026-12-23): they are to be derived from it (`port-scope.md` N24). Not done: (unit) at cells, β at cell entries, k ≥ 3. ConeCells' own guard against sources A × X is not exercised, since `Structures.signature` refuses those contexts first | no | — | "Settle chapter 8's multimap judgment" |
| §6 | inputs beside the carrier: (lift)/(unit) at disks (shape) and at A\C, C/A on a list; diagrams as inputs ⟦Θ⟧ | `ShapeInputs.v` (shape) at every k, (unit) and (unit-β) by contraction, in kernel; `ShapeNatural.v` `shape_natural` (unfolding definitions carries its rows); `MultimapStructures.v` ⟦Θ⟧ and U⊗V; `ConeLists.v` cones of operations on a list (A\C, C/A, ⊤, cotensors, currying) | restricted: α only of type →; k ≤ 2 have instances (⟦D³⟧ needs cells of dimension 4 in `Structures.v`); `ConeLists.v` keeps a local table. Since the sheet's clause was made smaller (PR 3601), (shape) at k = 0 and lists into other cones are **derivable**: `sh_lift 0`, `sh_cell 0`, `sh_unit 0` and `sh_unit_beta 0` stay as rows but are not sheet rules, and a derivation of them from the coherence rule is open | (shape) yes; cones no | — | "Settle chapter 8's multimap judgment" |
| §6 | limits ∀Δ as last structures | `Structures.v` last signatures; `CotensorsExamples.v` (PR 3442): C₁C, C₂C, the object of invertible arrows, lifts and (unit) at C₁C. (`BrepPhi.v`, the cone-with-fillers form, was removed on 2026-12-23) | restricted to the signatures of `Structures.v`. `BrepPhi.v` is **older**, and its header now says SUPERSEDED, kept only until `GrpdDatum.v` moves off it (N21) | yes (Structures) | — | "Encode BREP at general diagrams and its inverse laws" (N21) |
| §6 | initial models μΔ | `Brep.v` (BREP at Φ = X_i, positive contexts), `brep_table` | **older**: the header says so and defers to the first and last structures | no | — | "Encode BREP β on cells and telescopes" |
| §8 | Core(Y) := ∀(X; ι; c : src ≡ tgt, \|c\| ≡ ev) | `StructuresGrpd.v` (PR 3535): Core(Y) := last(W groupoid; e : W → Y), where the label (j, inv) adds the datum c_j, r_j as entries | restricted: k = 1; (nat) only without labels; lift cells only at the entries of E, not at the datum; the rows are `Kernel.v`'s with one line changed, and `Kernel.v` itself still uses `st_rows` | no (own table) | — | "Derive groupoid marks from the core" (N19) |
| §8 | (the same, earlier form) | `CoreLimit.v` : `sig`, `sig_ok`, `core_cone` | **older**, and data only: Core as ∀(e : \|W\| → Y) with \|W\| an initial model over the apex (`core-and-points-operations.md` §2C). Its linear test admits A × – and – ×_G A, a different class from the sheet's linear sources. No former | no | that this is not the sheet's definition of Core | "Move the formalization to Rocq" (the header names it for the former) |
| §6 | coinductive objects | `CoinductiveExamples.v` (PR 3450): streams ∀(h : X → A, t : X → X), corecursor, its two cells, (unit) | restricted: one example, (unit) at f = 1 only | yes | — | "Encode BREP at general diagrams and its inverse laws" (N23) |
| §8 | Img, Cell(X), D as formers | — | missing. `ImgCells.v` uses stand-ins for them and for Core ((img), (cells) row above); Core is now `StructuresGrpd.v` | no | — | "Derive groupoid marks from the core" (N16, N17, N19) |
| §7 | Fib(X) as notation, (effective) | `FibData.v` : `fib` (Fib(X) with "ℓ is cocartesian", a closed context); `Desc.v` : `desc_rows` (PR 3425, merged) | restricted: cocartesian families only, as on the sheet. The rows are assumptions; (universal), transport and the cartesian rule are derived and not in Rocq; that the cylinder is the universal multimap is not shown | yes | — | "Decide whether the kernel needs marks" |
| §5 | planar substitution f ∘ ⟪L, g, R⟫ as a coherence of a two-vertex tree | `Multimap.v` : `mm_psub` (a head); `PlanarTree.v` : `value` reads coherences of trees | **older** alongside exact: psub is still a head, and `PlanarRule`/`PlanarTree` let it through as `extra`. `PlanarTree.v` also has the composite as a coherence | yes | that psub should go, now that the composite is a coherence | "Settle chapter 8's multimap judgment" |
| §5 | no separate rule for multimaps | `PlanarRule.v`, `PlanarTree.v`; `Multimap.v` : `slot_side` | exact since PR 3519: the `slot_coh` row and `PlanarCoh.v` are gone, and `slot_side` is only the check that `PlanarRule.v` uses inside the one rule. Two refusals of the old row were not restated (`mixed_refused`, a list object used as one input; `agree_typed`) | yes, with `PlanarTree.v`'s condition | — | "Settle chapter 8's multimap judgment" |
| §§5, 6 | gaps, shape inputs, mix(P\|Q) | `ShapeInputs.v` (shape inputs, above); `Mix.v` the square □ and mix as (eqv) data; `PlanarTree.v` `vertex_case` (a globular pasting at one vertex) and `leaf_case` (shapes standing together at the leaves of a root: the Gray total cell) | restricted: no gaps (Core has none); mix for one-object blocks only; shapes together across several vertices in general missing | `PlanarTree.v` yes; `Mix.v` local table | — | "Settle chapter 8's multimap judgment" (N9) |
| §6 | (prod), with (A1) and (C1′); (tensor) | `Products.v` : `prod_rows` (pr_eqv 0, pr_cell 0) | (A1) only: e : I ≡ ⊤ and d : \|e\| ≡ !, checked in `ProductsExamples.v`. (C1′) waits on mix(P\|Q); (tensor) waits on cells at several vertices of a planar tree | no (own table; joins `Kernel.v` after PR 3577) | — | N23, N24 |
| §5 | derived: rigidity of planar trees | `PlanarRigid.v` : `rigid`, `rigid_cells` | restricted. Root to root is a hypothesis, and coverage is checked on the examples only | no | coverage (review of PR 3324) | "Settle chapter 8's multimap judgment" |
| §9 | `trunc n` datum | `CarrierData.v`, `StructuresGrpd.v` (PRs 3584, 3587) | restricted: n = −2 … 1, displayed after a carrier of a **first** signature only (‖A‖_n). On a last carrier it is refused, as §6 says (S120: accepting it was unsound) | yes | — | "Derive groupoid marks from the core" (N18) |
| §10 | "What is implemented" | — | the sheet's table follows this note | — | — | "Rewrite the kernel summary sheet" |

## Mismatches without an owner

None now. The rules that had no owner at the first reading are on `port-scope.md`'s list:
- (effective) and Fib(X): N22, "Decide whether the kernel needs marks" (`Desc.v`, `FibData.v`, merged);
- (img), (cells), Img: N16 and N17, "Derive groupoid marks from the core" (symbols in `ImgCells.v`);
- `trunc n`: N18, the same thread;
- (prod) and coinductive objects: N23, "Encode BREP at general diagrams and its inverse laws";
- (tensor): N24, "Encode limits as last structures in Rocq";
- (nat) by contraction: N25, "Prove SUB's binder laws";
- the joined table: N20 (`Kernel.v`), "Move the formalization to Rocq";
- which form of limits stays: N21, last signatures, `BrepPhi.v` removed (PR 3489 moved `GrpdDatum.v` off it).

The sheet's "What is implemented" (§10) follows this note.

## Older forms the kernel still depends on

- `Side.v` → `DesArity.v`, `DesIdentity.v`, `DesComposition.v`: lemmas only. Move them before N5 deletes the files.
- `ConeCells.v` and `Structures.v` → `Brep.v`: they use only helpers (comp, sort tests) from it, not its rows.
