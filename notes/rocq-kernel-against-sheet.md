# The Rocq kernel against the kernel summary sheet

*2026-12-23 (§7 row updated the same day for `FibData.v` and PR 3425), thread "Audit the Agda formalization's honesty", asked by the coordinator. Read against main at 7bbfb65d: `spec/kernel-summary.md` §§1–9 and `rocq/Core/` (each file's header, its rows, and the tables that use them). `rocq/Kernel/` is the earlier kernel with marks. It is not compared rule by rule, since the plan removes it as a whole (`port-scope.md`, "Kernel without marks").*

## What "the kernel" is in Rocq today

`rocq/Core/` has **no table that holds the whole kernel.** `ContractTable.v`'s `kernel_table` has the coherence rule's rows (plain, via, eqv) and opaque definitions, and nothing else. Each other former has its own table, which is used only by its own examples:
- `brep_table` (`BrepNatural.v`);
- the table of `ConeCellsExamples.v`, which holds Structures and ConeCells;
- `planar_table` (`PlanarRule.v`) and `tree_table` (`PlanarTree.v`);
- the example tables of `Multimap`, `BrepPhi`, `CoreLimit` and `GrpdDatum`.

So every theorem "for the kernel's table" (`ContractEvery.v`) is about coherences and definitions only. A theorem about any other former is about that former's own table. No file checks that two formers can live in one table: that their names stay apart, and that `mixed_*` and the side condition read each other's heads correctly.

No file of `Core/` imports `Kernel/`. `Side.v` imports `DesArity`, `DesIdentity` and `DesComposition`, but only for combinatorial lemmas about disk and composition contexts. The (DES) rows are not imported. Those files are on N5's removal list, so the lemmas have to move before the files go. `Cylinders.v` (used by `BrepPhi`'s β) runs `Naturality/` on the earlier raw syntax.

## Key

- **exact:** the file states the sheet's rule.
- **restricted:** some instances only. The restriction is stated in the file header unless the row says otherwise.
- **older:** the file states an earlier form of the rule, not the sheet's.
- **missing:** no file states the rule.

"In kernel" means that the rule is in `kernel_table`.

## The table

| Sheet | Rule | Rocq file : name | Status | In kernel | Not in the header | Owner of what is left |
|---|---|---|---|---|---|---|
| §1 | syntax ⋆, →, ≡; terms x, coh, h[σ] | `Syntax.v` : `Ty`, `Tm` | exact, plus extras: `former k ix s` carries every former, and `tformer` (type formers) is not on the sheet. No table has type rows except through `Definitions.v`, so `tformer` is unused | yes | `tformer` is not justified against the sheet | "Move the formalization to Rocq" |
| §1 | displayed boundaries: coh_{Δ,A}[σ] for (coh), with C displayed only in (coh′) | `Contract.v` : `index`, `d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep …))))` | **exact up to stored values** (updated 2026-12-23). C is not displayed in (coh). Γ₀, A₀ and the order of Γ₀ are stored, because a term is read by recursion on its index, and the row computes them from (Δ, A) and compares. Δ and A determine them (`contraction_unique`) | yes | — | |
| §1 | structural rules, (op), pasting contexts (pss/pse/psd) | `Typing.v`; `Side.v` reuses `Pasting`, `PastingCheck` | exact | yes | — | |
| §1 | Γ ⊢ t : (X⃗ ▸ Z), the multimap judgment | `Multimap.v` : `mm_list` (the list former ⟪S₁…Sₙ⟫ as an object), so a multimap is a map ⟪S⃗⟫ → Z | **older**: the sheet has no list object. Its multimaps are a judgment, read as X₁ ⊗ … ⊗ Xₙ → Z. The nullary list (needs ⊤) is missing | no | that ⟪…⟫ is an extra object, not the sheet's judgment | "Settle chapter 8's multimap judgment" |
| §2 | (coh), operation-free premise, SC | `Contract.v` : `plain_name` with `globular_accept`; `Side.v`, `GraySupport` | exact. `mixed_*` refuses via, eqv and every non-plain former at every depth | yes | — | |
| §2 | (coh) over planar trees, same rule | `PlanarRule.v` (`accept` = guarded globular half or `slot_side`); `PlanarTree.v` (`tree_accept`) | restricted: dimension 2, trees without cells or a chain of cells at one vertex, no input word, no gaps | no (own tables) | the guard of the globular half does not descend into the indices of nested plain formers (review of PR 3035, open) | "Settle chapter 8's multimap judgment" |
| §3 | contexts as bases | `Typing.v` | exact | yes | — | |
| §4 | contraction, Θ ⊢ct Θ₀ | `Contract.v` : `contraction`; `ContractComplete.v`, `ContractOrder.v` | exact (updated 2026-12-23): computed from Θ, in a fixed order, and it accepts what some order accepts (`accepts_iff`). What is left is found in the order of Θ, and Θ₀ may list it in another one. The row has a premise that κ is a substitution, which is derivable on paper (`contraction-without-display.md` §5) | yes | — | "Move the formalization to Rocq" (N15) |
| §4 | (coh′) with a pattern | `Contract.v` : `via_name` | exact up to the display above | yes | — | |
| §4 | (coh-β) | `Contract.v` : `via_name` with flag | exact | yes | — | |
| §4 | (eqv), eqv° | `Contract.v` : `eqv_name` | restricted: B must be ⋆ or an arrow type (`has_arrows`). Parallel multimaps are covered only as arrows ⟪S⃗⟫ → Z, and "t in any gap" not at all | yes | gaps (Core has none) are not mentioned in `Contract.v` | "Settle chapter 8's multimap judgment" |
| §4 | refl, \|c\|, Inv(t) as notation | `Contract.v` : `refl_`, `arrow_of`; `ContractEvery.v` | exact, in every dimension | yes | — | |
| §4 | derived: induction, Lemma E | `InductionEvery.v`, `SameArrow.v`, `ContractEvery.v` | exact for types of cells. Lemma E⁺ is `ArrowProperty.v`, and `PropertyEvery.v` has Inv(t) as a property at every level. Multimap types are open | yes | — | "Decide whether the kernel needs marks" (S105) |
| §4 | object data `grpd_k` = Inv(ev_k) | `GrpdDatum.v` | **older label**: the header calls s : C₁C → C, ε : s ∗₀ d ≡ 1 "the sheet's" form. The sheet now has Inv(ev_k) as the datum (§4 table), which is the file's *second* telescope. The file only checks that both telescopes are well formed, at k = 1, over `BrepPhi`'s cotensor | no | which form is the sheet's | "Derive groupoid marks from the core" (N11) |
| §4 | `trunc n` | — | missing | no | — | unowned (see below) |
| §5 | opaque definitions as operation symbols | `Definitions.v`, `Registry.v`, `ContractTable.v` : `with_definitions`, `definitions_conservative` | exact | yes | — | |
| §5 | operation symbols (img), (cells), (prod); (effective) is under §7 | — | missing | no | — | unowned (see below) |
| §6 | signatures: carriers, operations (S⃗ ▸ T), cells → and ≡ | `Structures.v` : `signature`, `shape_of` | restricted: one source per operation, S and T a carrier or an object over Γ, cells of dimension ≤ 3 with entry or simple ends, no μΔ′ or ∀Δ′, no N ×_P X, no `grpd_k` datum on a carrier | no (own table) | — | "Prove SUB's binder laws" (stage 2b); "Settle chapter 8's multimap judgment" (dimension 3) |
| §6 | (form), (gen) υ, (lift) [σ], (unit) f = 1, (nat), (nat-β), first with a base | `Structures.v` : `st_rows`, `s_form`, `s_gen`, `s_lift`, `s_lift_cell`, `s_unit`, `s_nat`, `s_nat_beta`, `based` | restricted to the signatures above. (unit) has f = 1 only, which is the sheet's rule outside multimap structures. The unit cell at a 3-cell with composite ends is not built (its row's result fails its check) | no | the comment above `Gd` in `StructuresExamples.v` says dimension 3 is not in. After PR 3353 that is stale | as above |
| §6 | arrows into a limit: (lift), (unit) at a cell entry with source X | `ConeCells.v` : `cc_rows` (`cc_name` k = 1, 2, β at operations) | restricted. No kernel rows since (tensor) replaced this clause on the sheet (2026-12-23): they are to be derived from it (`port-scope.md` N24). Not done: (unit) at cells, β at cell entries, k ≥ 3. ConeCells' own guard against sources A × X is not exercised, since `Structures.signature` refuses those contexts first | no | — | "Settle chapter 8's multimap judgment" |
| §6 | structures in multimaps, (shape), diagrams as inputs ⟦Θ⟧ | — | missing | no | — | "Settle chapter 8's multimap judgment" (listed in `Structures.v` "Not yet") |
| §6 | limits ∀Δ as last structures | `BrepPhi.v` : ∀, legs, Λ, β (type ≡), η, over a cone context computed by `Cones.v` with filler tables (`Fillers.v`) and cylinders (`Cylinders.v`) | **older**: the cone-with-fillers form (BREP at general Φ). It is a second encoding of limits beside `Structures.v`'s last signatures. Its header says that naturality (sheet §6.2) is not stated | no | that it is superseded by the last-structure form of `Structures.v` | "Encode BREP at general diagrams and its inverse laws" |
| §6 | initial models μΔ | `Brep.v` (BREP at Φ = X_i, positive contexts), `brep_table` | **older**: the header says so and defers to the first and last structures | no | — | "Encode BREP β on cells and telescopes" |
| §6 | Core(Y) := ∀(X; ι; c : src ≡ tgt, \|c\| ≡ ev) | `CoreLimit.v` : `sig`, `sig_ok`, `core_cone` | **older**, and data only: Core as ∀(e : \|W\| → Y) with \|W\| an initial model over the apex (`core-and-points-operations.md` §2C). Its linear test admits A × – and – ×_G A, a different class from the sheet's linear sources. No former | no | that this is not the sheet's definition of Core | "Move the formalization to Rocq" (the header names it for the former) |
| §6 | coinductive objects | — | missing | no | — | unowned (see below) |
| §6 | Img, (img), (cells) | — | missing (`Kernel/` has the former FULL) | no | — | unowned (see below) |
| §7 | Fib(X) as notation, (effective) | `FibData.v` : `fib` (Fib(X) by lifts, a closed context; its Q uses stand-in rows in `FibDataExamples.v`); `Desc.v` : `desc_rows` (PR 3425, passed review, waiting on a notes conflict) | restricted: cocartesian families only, as on the sheet. The rows are assumptions; (universal), transport and the cartesian rule are derived and not in Rocq; that the cylinder is the universal multimap is not shown | no (own table) | — | "Decide whether the kernel needs marks" |
| §8 | planar substitution f ∘ ⟪L, g, R⟫ as a coherence of a two-vertex tree | `Multimap.v` : `mm_psub` (a head); `PlanarTree.v` : `value` reads coherences of trees | **older** alongside exact: psub is still a head, and `PlanarRule`/`PlanarTree` let it through as `extra`. `PlanarTree.v` also has the composite as a coherence | no | that psub should go, now that the composite is a coherence | "Settle chapter 8's multimap judgment" |
| §8 | no separate rule for multimaps | `Multimap.v` : `slot_coh`; `PlanarCoh.v` : `planar_rows` | **older**: (SLOT-coh) is still a row of `mm_rows`, and `PlanarCoh.v` is a separate planar rule that refuses ≡ between objects (P4), which the sheet now allows. `PlanarRule.v` drops the row (`mmh slot_coh => None`) | no | `Multimap.v`'s header still presents (SLOT-coh) as the rule | "Settle chapter 8's multimap judgment" |
| §8 | gaps, shape inputs, mix(P\|Q) | — | missing | no | — | "Settle chapter 8's multimap judgment" (N9) |
| §8 | (prod), with (A1) and (C1′) | — | missing | no | — | unowned (see below) |
| §8 | derived: rigidity of planar trees | `PlanarRigid.v` : `rigid`, `rigid_cells` | restricted. Root to root is a hypothesis, and coverage is checked on the examples only | no | coverage (review of PR 3324) | "Settle chapter 8's multimap judgment" |
| §9 | `trunc n` datum | — | missing | no | — | unowned (see below) |
| §10 | "What is implemented" | — | the sheet's table follows this note | — | — | "Rewrite the kernel summary sheet" |

## Mismatches without an owner

The rules below are on the sheet and have no Rocq owner. They are not on `port-scope.md`'s N list, and no thread's work covers them:
- (effective) and Fib(X): **owned since 2026-12-23** by "Decide whether the kernel needs marks" (`Desc.v`, `FibData.v`);
- (prod);
- (img), (cells) and Img: **owned since 2026-12-23** by "Derive groupoid marks from the core", as N16 and N17 of `port-scope.md`;
- `trunc n`: **owned since 2026-12-23** by the same thread, as N18;
- coinductive objects.

S94 ("No checker implements the kernel of the spec") names "Move the formalization to Rocq" for the Rocq side, but its work list is N1–N14, and these rules are not in it.

The question of which form of limits Rocq keeps also has no owner. `BrepPhi.v` (cones with fillers) and `Structures.v` (last signatures) are two encodings of the sheet's one rule, owned by two different threads.

So is the integrated table, one table with every former of `Core/` in it. R9 ("Build one integrated Agda kernel") was about the earlier kernel.

## Older forms the kernel still depends on

- `Side.v` → `DesArity.v`, `DesIdentity.v`, `DesComposition.v`: lemmas only. Move them before N5 deletes the files.
- `BrepPhi.v` → `Cylinders.v` → `Naturality/` on the earlier syntax. This is not used by `kernel_table`.
- `GrpdDatum.v` → `BrepPhi.v`: the datum is checked over the older limit former.
- `ConeCells.v` and `Structures.v` → `Brep.v`: they use only helpers (comp, sort tests) from it, not its rows.
