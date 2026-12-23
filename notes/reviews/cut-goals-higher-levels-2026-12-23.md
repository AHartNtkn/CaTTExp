# Cut goals at levels ≥ 1, from the present rules

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. Argument level. **Read** (`cut-goals-higher-levels-check-2026-12-23.md`): right, with G-1 (a goal gap before the apex, at a cone with a cell entry: use the clause's rewriting into a cotensor) and G-2 (the sphere in Step 3 at n ≥ 2). Read against `spec/kernel-summary.md` on main after PR 3387. It concerns the item that `chapter8-brep.md` §§3.3 and 7 and `reviews/multimap-interpretation-2026-12-22.md` §2 call S52(b). In the ledger that item now sits inside **S40(e1)**, "goals at levels ≥ 1", owned by "Settle chapter 8's multimap judgment". S52 itself is closed (`closed-issues.md`), and its formal remainder is Rocq R2, R3 and N8.*

## 0. Result

**The (GB-cut) and (GB-dcut) goals at every level n ≥ 1 and in every gap outside the replaced block are the level-0 goals at longer lists.** So they are derived as far as the level-0 goals are, with no higher clause. The two old dependencies are both gone:
- *BREP's higher clauses (S52(b)).* These were "Λ on cells", proved at level 0 and sketched above it. The sheet has no such clause. A cell at a shape input is a multimap with one more input, and the rule for structures in multimaps takes any list of objects.
- *The slot laws acting on cells (S40(e1)).* Composition of multimaps is a coherence over planar trees, at every level and in every gap (sheet §8; `one-pasting-rule.md`, checked in `reviews/one-pasting-context-check-2026-12-23.md`). No slot law is a separate rule that has to be extended to cells.

## 1. The reduction

Fix a row with universal object U, given by a structure in multimaps (sheet §6, *Structures in multimaps*):
- *case 1:* U = μΔ, with Δ first, one carrier, unbased, every target X (⊗, I, P(A₁, …, Aₙ));
- *case 2:* U = ∀Δ, a cone (A\C, C/A, the limits of chapter 6).

A level-n goal is a cell with a shape input ⟦Dⁿ⟧ in some gap g.

**Step 1: a cell is a multimap.** By the sheet's reading of shape inputs (§6, *Diagrams as inputs*: "a Θ-diagram in the multimaps (L, –, R ▸ A) is the same as a multimap (L, ⟦Θ⟧, R ▸ A)"), a cell of level n in gap g between multimaps (L, U, R ▸ Z) is a multimap whose input list has ⟦Dⁿ⟧ inserted at g. The cut rule never moves a shape input past the bound object (sheet §11, *Multimaps*). So for g outside U's block, the goal is a multimap (L′, U, R′ ▸ Z), where L′ or R′ is L or R with ⟦Dⁿ⟧ inserted.

**Step 2: the level-0 goal at (L′, R′).**
- *Case 1.* L′ and R′ are lists of objects over Γ, and ⟦Dⁿ⟧ is one. So (lift) in the multimaps (L′, –, R′ ▸ Z) gives [σ] : (L′, U, R′ ▸ Z) for the structure σ given by the goal's data, and (unit) gives [υ ; f] ≡ f.
- *Case 2.* The rule takes a structure on any list W₁, …, Wₙ. With the shape in the gap after the apex the list is (W, ⟦Dⁿ⟧). For A\C = ∀(e : (A, W ▸ C)) the entry becomes (A, W, ⟦Dⁿ⟧ ▸ C), and the shape stays where it was.
- *Cones with a cell entry* r : u → v, such as the cotensors behind κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C), are where the list case alone is not enough. A structure on (W, ⟦D¹⟧) has to give a cell between multimaps out of (W, ⟦D¹⟧), and that cell is the filler m of the square of κ and r. This is (lift) and (unit) at an arrow into a limit (sheet §6). Higher n follows from n = 1 by the induction of `cells-of-structures.md` §5, checked in `reviews/cells-of-structures-check-2026-12-23.md` §5 (A1–A3: k = 1 is enough, read as statements about multimap data, with moves along spheres of ≡-cells).
- *A goal in the gap before the apex, at a cone whose cell entry r has its shape after X* (G-1 of the reading). Here the shapes stand on opposite sides, so the clause for arrows does not apply as written. Use the clause's own rewriting: replace r by an operation X → [⟦Dʲ⟧, T] and entries of type ≡ for its ends. The new limit is equivalent to U by the cotensor's universal property, so the goal transfers along that equivalence. The operation is covered in every gap. Each end entry has a ≡-shape J, and X ⊗ J ≃ X ≃ J ⊗ X, so it can be written with its shape before X. Then it stands with the goal's shape before W.

**Step 3: the boundary of a directed cut.** A (GB-dcut) goal prescribes the faces u^± of the cell. The lift d₀ := [σ] has faces [σ^±], where σ^± are the faces of σ. By (unit) at level n − 1, these are ≡ to u^±, since u^± restrict to σ^±. Moving d₀ along that sphere of ≡-cells gives d with the faces u^± on the nose. The move is the generic mv coherence. At n ≥ 2 the cells [σ^±] ≡ u^± must agree on their common boundary, so that they form a sphere. They do, by induction on n: their restrictions to the (n − 2)-faces are both the (unit) cells at level n − 2, since (unit) is one term family and is stable under faces, by (nat) at the face maps (G-2 of the reading). This replaces the collars `glue` of `chapter8-brep.md` (M3), and needs no level-0 cut to identify the faces.

**Step 4: uniqueness at every level.** Two solutions f, f′ of a goal with the same restriction σ give f ≡ [υ ; f] ≡ [σ] ≡ [υ ; f′] ≡ f′. These are (unit) twice, and (ind) for the congruence of [–] at the cell υ ; f ≡ σ. A cell between two solutions over a cell of structures is again a multimap with one more shape input. So the same argument applies to it, and the space of solutions is contractible, level by level. This is what `kernel-soundness.md` §6 asked of chapter 8's goals, now as derivations, not only in the model (`reviews/multimap-interpretation-2026-12-22.md` §2 gives the model side).

**Gaps inside the replaced block** are not cut goals. There the cell is governed by the gap condition of (cut) and (MIX-intro), which is a separate rule of §11 and is not touched here.

## 2. What this closes, and what it does not

| Item | Status |
|---|---|
| S40(e1), "goals at levels ≥ 1": the cut goals at n ≥ 1 rest on S52(b) | **closed at argument level** by §1, relative to the level-0 rows |
| S40(e1), the slot laws' action on cells | **not needed**: composition is a coherence over planar trees |
| `chapter8-brep.md` §3.3 and l. 147, 297; `residuals-unary.md` l. 109, 151; `reviews/cen-check-2026-12-22.md` l. 72 | these still cite S52(b) and should cite this note. That is for the owner of each to change |
| The level-0 rows themselves | as on the sheet (§11, *Multimaps*): derived from §§6 and 8 |
| Rocq: the reduction as a lemma over `Kernel/Lift.v` and `LiftCone.v` | N8's owner, "Settle chapter 8's multimap judgment" |
| An independent reading of §1 | to be arranged by the owner of S40(e1) |

*What could go wrong.* Step 1 assumes that the gap of a cut goal is always outside U's block. That is the sheet's statement, "a cut never moves it past the bound object". If some row's goal had its shape inside the block, it would be a mixed-cell question for (MIX-intro), not a cut.
