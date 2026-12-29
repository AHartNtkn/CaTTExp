# The ≡ layer in the native checker

*2026-12-23. By "Build a runnable kernel checker and dogfood proofs". Item 1 of the rebuild list (`/mnt/project-files/reviews/checker-rebuild-list-2026-12-23.md`), against `spec/kernel-summary.md` §4 and `invertible-cells-by-coherence.md` §2. It replaces the earlier refl/ind/path slice (S101), which is removed. The marks are still there. They go as items 2, 4 and 5 supply the other sources of invertible cells (§3).*

## 1. What is built

| Rule | Checker | Surface |
|---|---|---|
| t ≡_B u, for any type B | `Ty::Eqv(B, t, u)` | `t == u` |
| refl_a, a definition | the coherence over the generic cell of a's shape, at x ≡ x (`refl`) | `refl(a)` |
| \|c\|, a definition | the coherence over (x, y, c : x ≡ y), at x → y (`coh_abs`) | `abs(c)` |
| contraction (E) | `contract_head` (patterns) | — |
| (coh), the pattern case | a head whose context or type has ≡ is contracted, and SC is asked of the contracted type. For ≡, only its coherence case counts | `coh h (Δ) : A` |
| (con) at (≡), with (con-β) (2026-12-28, in place of (coh′) and `via`) | `con J (Γ) (y : B) (c : u == y) : C := p` registers J[σ, e] : C[σ, e] and J_beta over Γ : J[Γ, u, refl u] ≡ p | as left |
| (eqv), two inverses | `eqv(t, s, l, s′, r)` : x ≡ y, `eqvo(…)` : \|eqv(…)\| ≡ t | as left |
| values in SC | every term of type ≡ and every \|c\| has the value of an identity. A mixed coherence has the value of its contraction (`eqv_value`, and gray's supports) | — |

**Contraction.** For an entry c : u ≡ y or y ≡ u, with y a variable, the step is y := u, c := refl_u.
- "u does not depend on y" is read transitively over the supports of u and B, and c may not occur in u or B.
- The contraction is **displayed in the head** (`Head::disp`, spec §4 "Displayed boundaries"): the steps in order, each with its ≡-entry and the end it removes, then the order of the entries left. The kernel verifies the display and chooses nothing. The surface may write it (`contract [c y, …] order [x, …]`). When it is omitted, the elaborator writes it: each ≡-entry in turn, removing the later variable, in the inherited order when that is a context and in dependency order otherwise.
- What is left keeps the order it inherits. (The old `via` form could permute it; (con) contracts only its last pair, so nothing is permuted.)
- A listed cell that cannot be contracted is an error. In a pattern every ≡-entry is contracted.

**(coh′).** p(ρ) is read over Γ₀, and p must be a pattern: a checked head of variables and coherences only. A[κ] = A₀[ρ] is compared as nodes, so the comparison is syntactic. G and G_beta are primitive heads (`OpqDef` with `prim`): they have no body and are never unfolded.

**Planar.** A head over a planar context goes to the planar case.
- ≡-entries are contracted as above, also against a composite and between objects (`one-pasting-rule.md` §5).
- Cells are read by the input word (`one-pasting-rule.md` §1, `slotcell.rs`). The tree must paste to a cell, which means its shapes stand together. The type is read into the chain ΣΘ₁ ∨ … ∨ ΣΘ_m in the order of the word, and chapter 2's SC is asked there.
- Cell types carry no gap yet, so only the last gap is decided. The gap index comes with item 3. (Since 2026-12-29 (eqv) also takes t between maps in the first gap, vignettes 123 and 127. The sheet concludes x ≡ y in the gap of t, and the checker in the last gap. So this is a derived rule: (eqv) of the sheet, then (con) along c : x ≡ y in the first gap, with refl at the point. The export to Rocq writes the derivation, and the table accepts it, S173.)

**Vignettes.**
- 51: contraction, the refused cases, interchange with one invertible factor, displayed contractions (both ends, a reorder, refused displays), and operation-freeness (a (coh′) head inside a pattern is refused).
- 52: (coh′) and (coh-β), including §2's q and §4's J into a motive with an opaque head, together with the refusals.
- 53: (eqv).
- 54: planar ≡-entries.
- 55: planar cells. It is cross-checked with `tools/planar-pasting/reading_word.py`. All 129 one-shape trees with ≤ 3 vertices and arity ≤ 2 agree, and all 117 two-shape trees agree, with the reverse interchanger refused in every case.

## 2. Invertibility is decided by the rule

The checker no longer reads the mark judgment for variables and coherences. `has_mark(t, inv)` is now "Inv(t) is built": `inv_coh` returns the two cells (c, d) or fails.
- A variable labelled `inv` carries its two entries c_x : a ≡ b and d_x : |c_x| ≡ x.
- A coherence gets c and d as coherences over its context, extended by the entries of its invertible top cells (§1).
- A former that the rebuild has not reached yet keeps its label. Its two entries are taken as given. (The `--old-inv` switch, which restored the mark judgment for comparison, and `--fold-inv`, which kept the old (DES) nodes, were removed on 2026-12-29: no old code kept behind a switch.)

All vignettes pass under the rule. Inv is built by the rule first, for variables and coherences, and a label is read only where the rule does not build it. A failed attempt is remembered. After the change that made inv_l a definition (below), `--cohinv-audit` counts the elements of Inv taken from labels, summed over the vignettes. Each count is of distinct terms. The audit's own "built" count now sees only the judgments asked through `has_mark`, so it is not comparable with the earlier 1698.

| source still read from a label | count | replaced by |
|---|---|---|
| cells into an object with grpd_k | 345 | item 2: grpd_k as Inv(ev_k) |
| β cells of initial models (Beta, BetaC, BetaCL) | 183 | item 4: signatures and cones as contexts |
| Λ on cells (LamC, LamCU, Lam) | 61 | item 4 |
| opaque heads | 15 | opaque definitions exporting their Inv entries |
| cones and limit legs (Cone, Pi) | 16 | item 4 |
| (PS-fac) and (OBJ-seg) coherences, only where the old judgment fails with those two clauses off | 10 | item 2, with ps as Inv(□) |
| descent, FULL and lift cells (MM, Cm) | 13 | items 5–6 |
| evidence nodes | 7 | retired with the evidence layer |

inv_l, inv_r, λ and ρ no longer appear: they are definitions now.

Three marks are not built and not needed: the judgment is no longer asked for them.

### Labels in contexts are entries

`(x : a -> b)^inv` in the context of a `check` or `let` now elaborates to three entries: x, c_x : a ≡ b and d_x : |c_x| ≡ x. The last two are implicit. At each use of a `let`, they are filled by Inv of the argument, built by the rule. A coherence head's context still reads the label. For a former that the rebuild has not reached, Inv is the pair c⟨t⟩, d⟨t⟩ (`DesKind::GivC`, `GivD`). This is a term node, so substitution acts on it, and its type is checked against the former's label.

### inv_l as |c⁻¹|

inv_l(t) and inv_r(t) are the definition |c_t⁻¹|, and λ(t) and ρ(t) are coherences over (x, c, d), with heads `sym`, `inv_lam` and `inv_rho`. Inv(|e|) is (e, refl). In the hole filler, coherences over ≡ entries are atoms, as the (DES) nodes were. A (DES) node now remains only where Inv(t) is not built at all.

**The failure at first, and its cause.** Under the unfolding, one item failed at first: `core` in vignette 39, and through it 23 items of 40 and 41. One hole's generalized context held two different inverses of the same cell Uf. One was |c⁻¹| with c built by the rule. The other was |c⟨Uf⟩⁻¹| with c read from a label, because it came through the `let` insR. Its body had been elaborated where U's Inv could only be read from the grpd label of its object. So one cell had two Inv, and the support was not a pasting context. Two repairs fix it:
- Inv is built by the rule first, so a cell gets the same Inv wherever it is asked.
- After a `let` is substituted, the definitions in its body that read Inv are read again at the substituted argument (`renorm`, memoized).

**The cost, and its cause.** With the rule tried first, an attempt that fails was redone at every use, because only successes were memoized. One expected failure (`ich2 is directed`, vignette 39) took 12 s. Memoizing failures brings it back. The corpus runs in 33 s with or without the unfolding, as before. The coordinator suggested two causes, missing sharing and comparing unfoldings. Neither was it: terms are hash-consed, and vignette 40 has 6.1 million distinct nodes unfolded against 6.2 million folded. The 21 million nodes seen earlier came only from raising the hole search's budget.

Two changes to the search are kept. Coherences over ≡ entries are not collected as common subterms. Leaves that occur unequally often on the two sides are paired by every choice of occurrences.

## 3. The audit before the switch

`--cohinv-audit` builds, for each `inv` mark the mark judgment finds, one element (c, d) of Inv(t) by the rule:
- c : S ≡ T is one coherence over h's context, extended by the entries of the invertible top cells;
- d : |c| ≡ t is another such coherence.

Over all 41 vignettes it builds 2266 of 2506 marks. 623 of these are given directly by comparison cells, lifts and inverses (§5 of the rules note). The largest witness DAG has 5360 nodes, and there are no aborts. No mark that the old ind/path procedure built is lost (`/mnt/project-files/eqv-audit/coherence-rule-trial.md`).

## 4. Not built yet

The 240 marks that are not built come from sources that the other rebuild items replace:
- Λ on cells and the BREP labels (about 90), in item 4;
- opaque heads (43), which will export their Inv entries;
- objects with grpd_k (48) and ps factors (about 50), in item 2 and the planar gap index;
- evidence nodes (5).

The mark judgment, `has_mark`, the evidence layer and inv_l/inv_r as primitives are retired when those land. The vignettes are then rewritten so that the labels inv, ps and mix are abbreviations for entries.
