# Spec chapters against the kernel sheet, after the changes of 2026-12-23

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. Chapters 0–9 were read against `spec/kernel-summary.md` on main, rule by rule, for the parts that changed today: the coherence term, signatures and (lift) at arrows, Fib(X), descent, (prod), (img), (cells) and the core. Descent's variance and (universal) are skipped, as asked. The edits are for "Rewrite the kernel summary sheet".*

*Status: all 18 edits are made in the chapters (2026-12-23, "Rewrite the kernel summary sheet"). Two differ from the table. In 2 the cells into a residual come from the rule for maps and (shape), since an operation needs no clause at arrows. In 15, R-cot⁺ is now a last structure with source U ×_I X, so it needs no proof to redo; R-U and sequential colimits do (S108).*

## Already in step with the sheet

- the coherence term and ⊢ct (ch. 1 §1.2 grammar and table, ch. 3 §3.2, with the set C);
- arrows into a limit (ch. 9 §9.3, including the mv in the conclusions and the "other sources" paragraph);
- signatures, linear sources and the carrier datum (ch. 9 §9.3);
- (prod) (ch. 8 §8.0 item 2);
- (img), (cells) and Img(g) (ch. 6 §6.8);
- Core(Y) and |W| (ch. 6 §6.9);
- Fib(X) and descent (ch. 9 §9.2 points to sheet §7);
- the shape-pair row from (lift) at an arrow (ch. 8 §8.0 item 3 (iv)).

## Places that state an older version

| # | Where | What it says | What the sheet says now | Edit |
|---|---|---|---|---|
| 1 | ch. 9 §9.3, "(higher), Λ on cells (derived)" | (higher) as a derived rule, with a k-cell of cones read as a cone on W ⊗ ⟦Dᵏ⟧ | no (higher). Arrows into a limit are (lift) and (unit) at an arrow; k ≥ 2 follows from k = 1 (`cells-of-structures.md` §5.3, design check §1.2, read) | replace the block by a pointer to "Arrows into a limit", with one sentence: the old description at the apex (W, ⟦Dᵏ⟧) agrees with it, and k-cells follow by iteration |
| 2 | ch. 9 §9.3, "Structures in multimaps", *No added strength* | "curry σ … its cells by (higher) below" | (higher) is gone | "its cells by (lift) at arrows (and its iterate for k ≥ 2)" |
| 3 | ch. 9 §9.3, *Multimaps*, Soundness | "Derivability of the cut goals at levels ≥ 1 is as far as (higher) reaches (S52(b))" | (lift) at arrows reaches every level | reword. S52(b) may now be closable; that is worth asking its owner |
| 4 | ch. 9 §9.3, "The carrier datum", *Use* | "otherwise at the last gap only (chapter 8, (CONN))" | (CONN) was dropped (ch. 8 §8.0 item 4). Connections follow from (lift) at arrows | drop "(CONN)". Say what gives the last gap now |
| 5 | ch. 6 §6.1, "As a last structure" | "(lift) and the derived uniqueness and (higher) of §9.3 are the horn-form filler of §6.2" | (higher) is gone; the horn form at n ≥ 1 is (lift) at arrows, iterated | "… and (lift) at arrows into the limit, iterated, are the horn-form filler". Horn_n stays as the elaborator's shape (sheet §11, algorithms) |
| 6 | ch. 7 §7.1, *Rows* | "the lifts are Λ, u and Λ on cells with their comparisons" | Λ on cells is [κ, m] of (lift) at arrows | name [κ, m] |
| 7 | ch. 1, after the grammar ("A use such as uni^w_{Γ,n}[σ] … is h[σ′]"), and ch. 0 l. 53 ("operation symbols … over … Horn_n(Γ)") | uni at level n as an operation symbol over Horn_n | the fillers are terms of §6 (ch. 1 l. 184 says so too) | make the two sentences agree with l. 184: uni^w_{Γ,n} is notation for a term of (lift) at arrows, iterated |
| 8 | ch. 6 §6.8, (cells), first bullet | "the fibre over n + 1 … is the suspension of Dⁿ" | "The disks here are built with ⊗. By (lift) at an arrow they are the disks ⟦Dᵏ⟧" | add the sheet's sentence. Without (lift) at arrows the tensor disks need not be ⟦Dᵏ⟧ (`cells-of-structures.md` §2) |
| 9 | ch. 6 §6.8, (cells), Cell(X) bullet | "The source D ×_ℕ W is linear, since every map to a groupoid is a fibration" | linear sources display their fibration data | add: the datum is the library term triv of `fibrations-by-lifts.md` §4 (checked) |
| 10 | ch. 6 §6.9, *Uses* | "(O-init-g) is **not derived** since the removal of the fibration types" | ch. 9's table (l. 56) and sheet §11: (O-init-g) at k = 1 is derived again from (DESC) and INIT, read | "(O-init-g) at k = 1 is derived again (ch. 9 §9.1); above k = 1 written, unread" |
| 11 | ch. 9 §9.1, Status, first bullet | "T-coprod, T-init, (T-hom-pt), (O-pd) …: **not derived** since the removal of the fibration types" | the same section's l. 116 and the §9.0 table: these are derived again and read | keep only T-hom⁻ at n ≥ 1, T-graph and T-loc as not derived |
| 12 | ch. 9 §9.1, *Example* | "Bool, ℕ, ℤ and rose trees were shown to be sets by (T-coprod) and (T-init) … None of these is derived now" | derived again (as 11) | say they are derived again, and keep "⟦L⟧ trunc 1 by (T-graph)" as not derived |
| 13 | ch. 9 §9.4 | directed J (DJ_L), the Grothendieck construction and encode–decode for graphs are "**not derived** since 2026-12-23" | §9.2 and sheet §11: the free fibration a ↓ C → C and directed path induction (DJ-cocart_L) are terms from Fib(X) and (lift) at arrows; sheet §7: descent gives the Grothendieck construction over graphs | re-sort: DJ and G over graphs derived (with pointers); state what is still open |
| 14 | ch. 9 §9.5 | (EX) and ℤ ≃ Hom(x, x) "**not derived** since the removal of descent" | the §9.0 table (l. 16, 67, 68) and sheet §7: derived from descent, read | say derived, with the pointers of the table |
| 15 | ch. 9 §9.7 | colimits indexed by an object: "With the fibration types removed this has no statement in the kernel". R-U and R-cot⁺ "used descent over a set and are not derived now" | Fib(X) is a context again, and descent is in the kernel | the statement exists again. Mark the items "statement restored, proof to redo" and check them against the triage (`notes/lost-results-triage.md`) rather than "no statement" |
| 16 | ch. 8 §8.7, the mirror | only K ∈ {odd, even}, with (X ⊗ Y)^K ≅ Y^K ⊗ X^K | the duality used on the sheet (§7, *The two variances*) is the total one: (X ⊗ Y)° ≅ X° ⊗ Y° with the order kept (Ara–Maltsiniotis Prop. A.20) | add K = all: order kept, a shape input stays in its gap, lax stays lax (ch. 2's table, J = {2, 3, …}) |
| 17 | ch. 3 §3.2, *The duality* | D(t ≡ u) := (Dt ≡ Du), with eqv inverted | `kernel-soundness.md` S.3 and its check (D2) use D(t ≡ u) := (Du ≡ Dt) | choose one convention for both texts. Either works; the two texts disagree only in where the inverse is put |
| 18 | ch. 1, status table, "With binders: substitution and decidability" | the binder interface of BREP | the kernel has no binder; the formers of §6 bind only the entries of their signature | mark the row as about the archived binder, or point it to decidability-new-kernel.md (S110) |

## Not changed, but to watch

- *(PW)* in ch. 9 §9.3, *Initial models*, is a condition of the derived higher clause for first signatures, not a rule. It is consistent with "first signatures follow by maps into cotensors" (`cells-of-structures.md` §5.3). Nothing to edit unless that derivation changes.
- ch. 6 §6.3 "Why not by duality" is right: it is about the dualities that reverse maps (J ∋ 1), which are not symmetries. If 16 is added, a cross-reference from there may help.
