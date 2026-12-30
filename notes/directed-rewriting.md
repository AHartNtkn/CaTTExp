# Directed rewriting and the goal display in `checker/` (ledger S75)

> **The checker reads no marks now.** Invertibility is written as entries `Inv`, `Ps`, `Mix`, `Grpd(C, k)`, `Trunc(C, n)` (`checker/README.md`). The tables below were measured with an earlier form of the vignettes, and the option `--rw-auto-inverse` does not exist now.

*Thread "Build directed rewriting and a hole inspector", 2026-12-16. Takes blind spots 2 and 3 of the external "blind spot" review (Anthony, 2026-12-16): a directed `rw`/`calc` producer that applies a non-coherence cell deep inside a composite and builds the whiskerings, functoriality cells and boundary corrections around it, and a goal display for holes. Both are untrusted producers in the sense of `trust-policy.md`, beside T₁ (`insert.rs`) and the hole filler (`fill.rs`, `surface-producers.md`): what they return is an ordinary kernel term that the kernel re-checks with `infer` and the item's type comparison. No kernel rule changed; `check.rs` gained one counter.*

## 1. What was built

| piece | where | what it does |
|---|---|---|
| `rw(c₁, …, cₙ)` | `src/rewrite.rs`, `src/elab/rw.rs` | at a goal u → v, applies each cell cᵢ : a → b (β, η, a cone, Λ on cells, a lemma, a cell variable) at an occurrence inside an end, in order, and closes what is left with the hole filler (one coherence head, β on paths) |
| lemma names | `elab/rw.rs` (`lemma_of`) | a `let` named without arguments (`rw(add_s)`) has its parameters as pattern variables, solved by first-order matching against the occurrence (and the occurrence's type, for implicit objects); a coherence head named without arguments (`rw(Ibg, Iag, Iab)`) has its whole context as pattern variables. Instances print folded (`add_s(n)`) |
| congruence heads | `insert.rs` (`cong_head`, `cong_head_in`) | C[c] : C[a] → C[b] as one operation-case head coh_Δ(C̃[x] → C̃[y]), Δ the anti-unification of C plus x, y and μ : x → y, applied to σ, a, b, c. The kernel's side condition decides it, so this is where Gray direction is checked |
| layer by layer | `rewrite.rs` (`cong_nested`) | when no single head covers the context, one congruence head per layer of the term, from the occurrence up; at a vertical composite the factors and their boundaries are kept whole (whiskering in the hom) |
| subpaths | `rewrite.rs` (`rw_cands`, `vpath`) | an occurrence modulo bracketing and units: for 2-cells between maps, a subpath of the map's strict normal form (a re-bracketing head, then the cell whiskered by the rest of the path); for higher cells, a run of factors of the flattened vertical composite (a re-bracketing head, then the cell's congruence over the composite) |
| unit insertion | `rw_cands` | a cell out of an identity (gen_id′ : id(N) → gen) is inserted where the path passes through its object |
| sides and directions | `rw_search` | per cell, in order: forward at the source end; forward into the target end; backward (`inv_l`) at the source; backward into the target. The backward modes are used only when the mark judgment makes the cell invertible; the choices (side, direction, occurrence) are searched depth-first with backtracking (budget 400 nodes) and the first complete chain wins |
| source-only `rw` | `rewrite_from`, `elab/rw.rs` (`rw_end_hole`) | an `rw` in an argument whose target is not fixed yet, e.g. `vcomp(rw(add_s(n)), ?)`: forward rewriting from the known source, the target is where the rewrites end. The hole after it then has a full type |
| `--goals` | `elab/rw.rs` (`goal_report`), `elab.rs` | for every hole (and every `rw` that fails): the folded source and target, the kind of cell, the context with its marks, the object marks at the bottom and whether every cell of the goal's type is `inv` (OBJ-k), the strict normal forms, whether one coherence head fills the goal (coherence or operation case), whether one fills the reverse and whether its inverse is accepted, whether β on paths fills it, the cells in scope that rewrite either end (with their instances), and what finally filled it. For every `rw`, its trace as a calc block, with a note where the order of two steps chose a layering |
| `--rw-sweep` | `elab/rw.rs` (`rw_sweep_item`) | §3 |
| `vignettes/21-rewrite.ktt` | | 77 items: 05-nat's proofs with no whiskering or associator written, the lax-interchange cases, higher cells, the Gray hexagon, repeated atoms, direction, negative controls |

The verdicts of vignettes 01–17 are byte-identical to `main` (b77ecfc) apart from timings. `cross-check.sh` (whose glob now includes `21-rewrite`) exports the congruence heads with every other head; the Agda run's result is in §7.

## 2. Examples (`21-rewrite.ktt`; every verdict is the kernel's)

05-nat's one-step computation `vcomp3(assoc(zero, succ, add(m)), whiskL(zero, add_s(m)), assoc'(zero, add(m), succ))` is `rw(add_s(m))`, or `rw(add_s)` with the instance found by matching. `kcheck --goals` prints

```
  comp(comp(zero, succ), add(m))
⇒ comp(zero, comp(add(m), succ))    [add_s(m): source side, forward, at atoms 2–3 of 3 (whiskered with the rest of the path)]
⇒ comp(comp(zero, add(m)), succ)    [gap filled by the filler]
```

The rest of 05-nat's step 4:

```
let h_z (m n : top -> N) : comp(zero, comp(add(n), add(m))) -> plus(m, n) := rw(add_z)
let h_s (m n : top -> N) : comp(succ, comp(add(n), add(m))) -> comp(comp(add(n), add(m)), succ) := rw(add_s, add_s)
let assoc_maps (m n : top -> N) : comp(add(n), add(m)) -> add(plus(m, n))
  := rw(gen_id', cone(N; N, zero, succ; N, plus(m, n), succ; comp(add(n), add(m)); h_z(m, n), h_s(m, n)))
let plus_assoc (m n k : top -> N) : plus(m, plus(n, k)) -> plus(plus(m, n), k) := rw(assoc_maps)
```

`rw(add_s, add_s)` solves the parameter twice, to n and then to m. In `assoc_maps`, gen_id′ : id(N) → gen is inserted at the front of the path; the search tries the other two positions only if the cone does not then apply. `gen_id` is `rw(eta'(N; gen), LamC(…cone…), LamC(N; N; lu'(…)), eta(N; id(N)))`, four whole-term steps. The produced terms are 0–23 % larger as trees than the hand-written ones (they re-bracket through a different path) and have the same DAG sizes up to one node.

Higher cells: `rw(m)` with m : a ⇛ a′ rewrites a factor of a vertical composite, a cell inside a whiskering inside a composite, and a factor of a re-associated chain (the re-association is then the filler's). The hexagon of 03-gray-cube-eh is `rw(Ibg, Iag, Iab)` at its declared type, its three interchangers found by matching their whole contexts.

## 3. Measurement: every cell proof of the vignettes by `rw`

`kcheck --rw-sweep FILE` takes each item whose proof is a composite of non-coherence cells (a `check`, or a `let` with or without a type, at dimension ≥ 2), collects those cells left to right (the arguments of named heads at positions of the head's own dimension, recursively: vcomp's factors, a whiskering's cell; coherences contribute nothing) and re-proves the item as `rw(cells…)`, then with each `let` instance replaced by the bare lemma name.

| file | items | by `rw(cells)` | by lemma names |
|---|---|---|---|
| 02 lax naturality | 3 | 3 | 3 |
| 03 Gray cube, EH | 2 | 2 | 2 |
| 04 limits | 2 | 2 | 2 |
| 05 ℕ | 8 | 8 | 8 |
| 06 ℤ | 1 | 1 | 1 |
| 08 marks | 5 | 5 | 5 |
| 09 (LAM-inv) | 2 | 2 | 2 |
| 10 surface | 3 | 3 | 3 |
| 11 insertion | 4 | 4 | 4 |
| 12 ℕ with insertion | 8 | 8 | 8 |
| 13 trees | 1 | 1 | 1 |
| 17 producers | 3 | 3 | 3 |
| **total** | **42** | **42** | **42** |

After main gained 18-trunc-defined, 19-opaque and 20-opaque-refactor (S74, S76), the same sweep (S75(g), 2026-12-16):

| file | items | by `rw(cells)` | by lemma names |
|---|---|---|---|
| 18 truncation defined | 6 | 3 → **6** | 2 → **5** |
| 19 opaque | 7 | 7 | 7 |
| 20 opaque refactor | 9 | 9 | 9 |
| 21 rewrite | 2 | 2 | 2 |

The three cell failures in 18 were two gaps in `rw`, both fixed: a cell out of an identity 2-cell (`id2(f)`, e.g. inv_l(inv_ρ(t)) or inv_l(inv_λ(F(…)))) was inserted only along 1-cell paths, never between the factors of a vertical composite; and the final gap `vcomp(id2(u), x) → x` was refused when the factors' boundaries are composites (the fine support is not a pasting context), so it is now retried with the factors and their boundaries kept whole, as the step heads already were. The remaining name failure (`fill-unique` by `rw(canon, …)`) is correct behaviour: `canon`'s parameter `fl` does not occur in its source `p`, so no match can determine it. A lemma whose source is a bare parameter is now matched against the whole current side (before: never), and when that leaves parameters open the error names them ("does not determine fl: give the arguments"). `21-rewrite` has an item for each (the composite-boundary one is rejected by the previous build).

01, 07, 14, 15 and 16 have no such item. Items whose cells include a hole are skipped (a hole has no type of its own). What the sweep shows and what it does not: given the proof's cells in the proof's order, `rw` always finds the occurrences, the whiskerings, the re-bracketings and the unit insertions (06's `pred_lr` inserts inv_l(inv_ρ(succ)) after predl, found by backtracking past position 0). It does not show that a user finds the cells; that is what the goal display's "rw with" line is for (§5, F8).

## 4. Cross-check

The congruence heads are pure heads, so `kcheck --agda` exports them like every other head and `cross-check.sh` has Agda prove the native verdict on each (`SV.sideG` and `CheckWith ∅ SV.sideG`, `kernel-checker.md` §4). Agda 2.6.3 was installed in the container for this run. Result in §7.

## 5. UX findings

**F1. In a lax theory the order of `rw` steps is data.** `rw(a, b)` and `rw(b, a)` at comp(f, g) → comp(f′, g′) both check, at the same type, and produce the two layerings alpha_first (left factor first) and beta_first. The interchanger goes from right-first to left-first only (02-lax-naturality's `ich`; its reverse is refused unless the later factor is `ps` or `inv`, (PS-fac)/(INV-fac)). In Lean the order of `rw [a, b]` changes nothing that a later step can see; here it changes which statements the result can be used to prove, and the goal display alone cannot show it, because both have the same type. The trace therefore marks every pair of consecutive steps on disjoint factors with the layering they chose and the direction of the interchanger. Open (S75(a)): whether `rw` should normalise the order (left-first is where every other order maps to, so a proof built left-first loses nothing it could get from right-first, except where a later step needs the right-first form).

**F2. Rewriting backwards is a question about marks, and the display answers it.** `rw ← h` is free in Lean. Here a cell rewrites backwards only through `inv_l`, which the mark judgment accepts when the cell is marked, is a coherence, or lands in an object with `grpd k` at the right height (OBJ-k). Into ℕ every 2-cell is `inv` (ℕ is a set), so `rw(add_z(m))` proves m → comp(zero, add(m)); over a lax cell the same request is refused, and the message names both occurrences and says "(DES) needs m inv". The display's `marks:` line ("every cell of this type is inv (OBJ-k)") tells the user before trying. As first built, `rw` used a cell backwards on its own when the forward direction did not apply and the marks allowed it (now `rev(c)`, §6(b)). Lean requires `←`. Comparison (S75(b)): automatic inversion lets `rw(add_z(m))` prove both m ⇒ 0 + m and 0 + m ⇒ m, so a user writes no direction where it costs nothing; an explicit marker makes the term say where an inverse was inserted, which matters when the proof is later moved to a non-set where the inverse disappears (the item then fails at the `rw`, with the reason, in either design).

**F3. Direction failures are named, not silent.** The review worried that "directions can fail silently or flip". In this producer every refusal carries the kernel's reason: a backward step without an `inv` cell; a congruence head refused by the side condition; a remaining gap that needs the reverse interchanger ("side condition fails … The reversed type is accepted"). A flip happened only through F2's automatic inverse, which the trace labelled "backward (inverse)"; since §6(b) it happens only where `rev` is written.

**F4. A single congruence head is refused beside a cell across an object, and one head per layer is accepted.** Rewriting a inside beta_first(a, b) = vcomp(whiskL(f, b), whiskR(a, g′)) with m : a ⇛ a₂ as one head fails the side condition ("neither the coherence nor the operation clause holds in 𝔉"): its context puts a 3-cell beside b across y, where interchange is directed. Built layer by layer (whiskR(m, g′), then the congruence over the vertical composite with its factors kept whole) it is accepted, and the interchanger closes the rest to alpha_first(a₂, b). Against the interchanger (from alpha_first(a, b) to beta_first(a₂, b)) the remaining gap is refused, and with b `ps` it is accepted. This is T₁'s "gap below the top boundary" (Theorem B's whiskering recursion, which `insert.rs` does not attempt) in the one place a rewrite needs it.

**F5. β steps need not be written.** After `rw(add_s(n))` in h_s, the rest, comp(comp(add(n), succ), add(m)) ⇒ comp(comp(add(n), add(m)), succ), is filled by β on paths: `vcomp(rw(add_s(n)), ?)` checks, and so does `rw(add_s(n))` alone at h_s's type. Over initial models a user writes the cells that are not β (cones, η, Λ on cells, lemma instances), and `rw` plus the filler write the rest. Where β alone would close the goal, the display says so (`β paths: yes`).

**F6. A chain needs its middle boundary, and forward rewriting supplies it.** A hole needs its whole type; in `vcomp(?, b)` the middle boundary is fixed by b, but in `vcomp(rw(c), ?)` nothing fixes it. `rw` in such a position rewrites forward from the known source, so its target is computed and the hole after it gets a full type. This is the incremental loop the review asked about: write the first step, leave `?` for the rest, and read the rest's goal with `--goals`. In batch mode a hole that does not fill fails the item, so "leave it open and look" works only for holes the filler cannot close; the display is printed either way.

**F7. Identity insertion is ambiguous, and the search resolves it only when a later step does.** A cell out of id(N) can go at every position of the path that passes through N. The search tries them left to right and backtracks when a later cell does not apply (06's `pred_lr` needs position 1). When the inserted cell is the last step, the leftmost position wins whether or not it was meant. Open (S75(c)): a position or context syntax (as Lean's `nth_rewrite` or `conv`).

**F8. The goal display: what helped and what is missing.** On 05-nat-style goals the `rw with:` line was the useful part: it names the lemmas whose source occurs at the source end or whose target occurs at the target end, with the instance (`add_s(n) at the source`), and which ones occur only backwards. The strict normal forms say whether the gap is coherence-shaped (then `?` closes it) or needs a non-coherence cell. Missing: (i) strict normal forms of 3-cells whose atoms have composite boundaries (`add_s(m)` as an atom) are not defined, so the line says "none" there (`surface-producers.md` §5 item 4); (ii) the candidates are `let`s and cell variables, not coherence heads (those are what the filler inserts anyway) and not former instances (β, η, cones), which a user must name; (iii) the display is batch output, printed beside the item. An editor loop (a hole query over a running checker, as Agda's `C-c C-,`) is not built (S75(d)).

**F9. Pattern variables behave like Lean's.** A bare parameter as a whole side is never matched (Lean's "motive is not type correct"/metavariable pattern): it would match every subterm. The error says so. Implicit object parameters are solved from the types of the matched atoms.

**F10. On blind spot 4 (head-freeness × T₁).** The congruence heads anti-unify BREP and DES atoms (rec, Λ, β, cones, inv_l) into variables of Δ exactly as T₁ does, and every mixed BREP + DES goal of 05, 06, 09 and 13 went through, including the repeated `rec` atoms of h_s and assoc_maps (occurrences get their own variables, identified only by typing and by the pairing of locally maximal leaves). The review's predicted trouble, one atom at several positions, was then tested directly (`21-rewrite`, "Repeated atoms"): rec(N; N, m, succ) twice on the loop N → N, one β-redex twice, a cell variable at both positions of comp(f, f) with f : x → x, and a cell at two non-parallel positions of a 3-cell goal vcomp(c, vcomp(d, c)). Rewriting every occurrence with one head would make Δ contain the loop, which is not a pasting context; the producer then rewrites one occurrence per head, and all four check. Asking for both positions at once with one cell (`rw(a)` at comp(f, f) → comp(g, g)) is correctly refused: it would be a horizontal composite a ∗₀ a, which two-tier L does not have. So the review's point holds (naive abstraction fails ⊢ps) and the cost is one head per occurrence, which the producer pays without help.

## 6. The open items S75(a)–(e), worked through (2026-12-16)

**(a) Order of independent steps: kept as written, decided by the vignette.** Normalising the order (say, always left-first) would make `rw(b, a)` produce alpha_first, so `right_first` and `left_first` in `21-rewrite` would be one term. The check "right-first maps to left-first" would become an identity, and the negative control "left-first does not map back" would be accepted: normalisation changes which statements a proof proves, silently. The order is data the user chose; `rw` keeps it, and the trace's note (F1) says which layering was chosen and which way the interchanger goes. Closed.

**(b) Explicit inversion: `rev(c)`, decided by measurement.** With automatic inversion off (`--rw-auto-inverse` absent, the default now), all 44 cell proofs of vignettes 01–18 still re-prove under `--rw-sweep`, and in `21-rewrite` exactly the two items written to test backwards rewriting needed a change, to `rw(rev(m))` and `rw(rev(add_z(m)))`. So automatic inversion bought nothing in practice, while `rev` makes every inserted inverse visible in the term, which is what fails when a proof moves from a set to a non-set. When a cell applies only backwards and the marks allow it, the error says "write rev(c)". The file pragma `-- kcheck: rw-auto-inverse` and the flag `--rw-auto-inverse`, which restored the old behaviour, were removed on 2026-12-29. Closed.

**(c) Positions: `at(k; c)`.** The k-th candidate, counted in the order `rw` tries them: each place at the source end (every single occurrence, then subpaths, then under binders), then into the target end. Duplicates (the same step found as a subterm and as a subpath) count once. `rw(at(2; a))` at comp(f, f) → comp(f, g) rewrites the second f; `at(1; a)` gives comp(g, f) and the item fails; `at(4; a)` names a place that does not exist and the error says how many there are. Closed.

**(d) A goal query loop: `kcheck --serve`.** Reads `FILE:LINE` per line on stdin, re-checks the file from disk with the goal display on, and prints the item containing LINE (its verdict, message, goal displays and rw traces), then `--END--`; `FILE` alone lists every failed item and every goal. An editor binds a key to "send FILE:LINE, show the answer" (Agda's `C-c C-,`). It re-checks from scratch each time (milliseconds on the vignettes); incremental re-checking is not built, and is not needed at this size. Closed.

**(e) Under binders: Λ bodies of initial models.** An occurrence inside the body of Λ(B; W; c) over an initial model is rewritten by opening the body at the generic model, rewriting it there (recursively, so nested Λs work), closing the step and applying Λ on cells (`LamC`); a congruence head then puts LamC where the Λ was. `21-rewrite`: add_z(m) inside Λ(N; top; comp(comp(zero, add(m)), rec(N; X, z, s))), alone and inside a composite. Not covered: Λ over a limit (its cone is a list of legs, and `LamC` there takes a cell per leg) and the bodies of `rec` models and cones. These have no use in the vignettes yet. Recorded as S75(e′) in the ledger, open.

**(e′) Limit cones and `rec` models: done (2026-12-16).** Both are in `rewrite.rs` and are untrusted. The kernel re-checks every term, and its rules decide every direction.

- *Λ over a limit (1-dimensional diagram).* An occurrence in leg k gives Λ on cells (`LamC`) with identity components at the other object legs. At the arrow legs, the components are coherences, or `rw` places the step itself when k is an arrow leg. A 3-cell can therefore rewrite a 2-cell leg inside a map. Because the cone is lax (an arrow j : x → y has leg c_j : c_y ⇒ c_x ▹ θ_j), a step in an object leg must also move the arrow legs at that object. With the source known, an arrow out of the object is extended at its target, c_j ; (s ▹ θ_j). With the target known, an arrow into it is extended at its source, s ; c_j. If only the other kind of arrow touches the object, `rw` builds the cell for inv_l(s) and inverts it, so this works only when s is invertible and the kernel accepts `LamC` as inv. A whiskered identity component is first normalised by the coherence whiskR(id2(c_x), θ_j) ⇒ id2(c_x ; θ_j). Otherwise the unit law over legs with composite boundaries is not one head.
- *Inside the model of `rec(B; σ)`.* An occurrence in structure map k gives `cone(B; σ; τ; id)`, a strong model morphism. Its structure cells are coherences except at k, where `rw` places the step. Then comes the unit law rec(σ) ⇒ rec(σ) ; id. The cone rule asks every structure cell to be inv, so a lax step in a model is refused by the kernel ("structure cell 2 must be inv"). That is the right verdict: no rule gives a cell between folds along a lax model map.
- `21-rewrite` has items for a product leg, a product leg inside a composite, a comma leg forward, a comma leg through the inverse, a cell inside an arrow leg, rec models forward, backward (`rev`) and at a structure map, and the refusals. The refusals are a lax step into the target cone (the gap left over is not a coherence), the middle object of a lax chain, and a lax structure-map step.

**(e″): done (2026-12-16).**

- *An object with arrows both ways (the middle of a chain): done for invertible steps.* With the source known, an arrow into the object gets the leg inv_r(s) ; c_j. Its component is placed by `rw` from the (DES) cell inv_l(inv_ρ(s)) : id ⇛ s · inv_r(s), which lands by the unit insertion between 2-cells. With the target known, `rw` builds the cell for the inverse step and inverts it, so the source cone carries inv_r(inv_l(s)), and a goal must be written with that leg. A lax step is refused by (DES).
- *Models with cell variables: done.* `rw` computes the component at a cell variable from the cone rule's formula, (σ_l ▹ id) ; c_y ⇛ c_x ; τ_l, and places a step in a cell entry there, so a 3-cell can rewrite the loop of a circle model.
- *Moving a point that a cell variable depends on: done.* The cell variables at the point move with it, as the arrow legs of a limit do. With the source model known, a cell variable ending at the point becomes l ; s, and its component is a coherence. One starting there becomes inv_r(s) ; l. Its component comes from the inverse law, after the coherence unit ; s ⇛ c_k has turned the point's structure cell back into the bare step. With the target known, `rw` uses the inverse step and inverts the result. A lax step is refused by the cone rule.
- *Bodies of `cone` terms* still have no kernel rule, because model morphisms at dimension ≥ 3 are outside this slice. This is not a producer gap.

**Inverses the filler adds.** `rev(c)` is the only way a user's cell is used backwards. The gap filler may still close a coherence gap with inv_l of a reversed coherence fill (fill.rs). That inverse is never the user's cell, the marks gate it, and the kernel re-checks it.

## 7. Cross-check result

`cross-check.sh` at this PR's head (802110b; vignettes 01–18 and the two bench files), Agda 2.6.3, exit code 0: **530 heads (513 accepted, 17 rejected) and 493 mark claims (60 checks skipped, context not pure); every claim proved by `refl`.** 52 of the heads come from `21-rewrite`'s run, among them its congruence heads (one-head and layer-by-layer) and the re-bracketing heads around whiskered steps. So the native side condition agrees with `SupportG ∅ ccV`'s `sideG` and with `CheckWith ∅ sideG` on every head `rw` produced in the vignette.

After merging main (opacity, defined truncation) the vignette became `21-rewrite`. `cross-check.sh` selected only `vignettes/[01]*.ktt`, which would have dropped it (and already dropped `20-opaque-refactor`), so the glob is now `vignettes/[0-9]*.ktt`. Re-run on the merged tree, exit code 0: **612 heads (594 accepted) and 493 mark claims (75 checks skipped, context not pure); every claim proved.**

S75 follow-up PR ((a)–(e), (g)), cross-check on its head: exit code 0, **616 heads (598 accepted) and 531 mark claims (77 checks skipped, context not pure); every claim proved.**

S75(e′)/(e″) PR, cross-check on its head (after main gained 19-insert-mixed and 22-trunc): exit code 0, **701 heads (682 accepted) and 537 mark claims (113 checks skipped, context not pure); every claim proved.**

Review notes on PR 1054, addressed: (N1) the item's "coherence heads inserted" line now counts only the heads inserted during that `rw` call that occur in its final term (the search inserts speculatively, and heads of reused definitions were counted by their own items), and no producer line is printed for a rejected item; (N2) the calc line of a leg or model step says which other legs or entries it moved and whether it was built for the inverse step and inverted.
