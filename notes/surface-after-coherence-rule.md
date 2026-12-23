# The surface after the coherence rule for invertible cells

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Ledger S66, S99, S101, S105. This reads `invertible-cells-by-coherence.md` (PR 2789; "the new rule" below) for its consequences in the surface. **The spec is unchanged.** The note is argued. §2 contains a counterexample and should be read first. **§2 read 2026-12-23** by "Verify coherence for homwise Steiner diagrams" (`reviews/surface-after-coherence-rule-check-2026-12-23.md`): correct, with precisions. §§3 and 5 are corrected from that reading.*

## 0. In short

1. **f⁻¹ needs no hidden reason any more, except for reasons that come from lemmas.** An invertible cell is now a term c : x ≡ y, and f⁻¹ for f = |c| is |c⁻¹|, a coherence in c. Composites, whiskers, inverses of composites and the comparison cells of formers give their reason in their syntax. Where two such reasons meet, the joining cell is **one coherence** (§1).
2. **Contraction must not be used to decide when two terms look the same.** If ≈ compared terms after contraction, interchange with an invertible factor would become strict. That would identify the self-braiding of a 2-loop with the identity, and the self-braiding of the generator of π₂(S²) is η ≠ 0 (§2). Contraction decides **which types have a coherence**. It does not decide **which terms are equal**.
3. **What does get simpler** is clause (ii). Every coherence of the new rule whose ends are ≈ over its own context, with no contraction, is ≈ refl, and its arrow is ≈ 1. ind, comp and the old witnesses are coherences now, so they leave the list of atoms (§3).
4. **Claim 3 and Theorem 4** are needed only to hide a reason that comes from a lemma. If they are kept, H-1 and (g) drop out, and step 4 has to be restated for contraction (§4).
5. **What rests on the old rules** in `surface-faithfulness.md` and (NF′) is listed in §5. The main new obligation is (P) for the signature with ≡, together with the coherences of the new rule. That obligation was already named in §7 there. The bound on dimensions that the collapse lemma used fails under the new rule, but the lemma does not need it (corrected 2026-12-23).

## 1. f⁻¹ and reasons

Q0.3 now has four cases: one named inverse, no named inverse (box), two reasons meeting (joining cell), and two named inverses (ambiguity). Under the new rule they become the following.

| Case | Now (Q0.3) | Under the new rule |
|---|---|---|
| f = \|c\| for a term c : x ≡ y | – (no ≡ in the kernel) | f⁻¹ := \|c⁻¹\|, where c⁻¹ is the coherence over (x, y, c) at y ≡ x. It depends on c only, and nothing is hidden |
| f a word in arrows \|cᵢ\| (composite, whisker) | box(f), hidden reason | the elaborator reads a reason r(f) off the syntax, e.g. r(\|c\| ; \|d\|) = c · d, with the coherence \|c · d\| ≡ \|c\| ; \|d\| |
| f = \|β\|, β a comparison cell of a former (β_σ, ε_h, E_α, …) | box(f) | β has type ≡ itself (§5 of the new note), so r(f) = β |
| f a variable with an entry e : Inv(f) | the named inverse | unchanged: r(f) = e |
| two reasons meet, e.g. (\|c\| ; \|d\|)⁻¹ against \|d\|⁻¹ ; \|c\|⁻¹ | joining cell from ind, Theorems 1–3 of `marks-to-equiv.md` | **one coherence**: \|(c · d)⁻¹\| ≡ \|d⁻¹\| ; \|c⁻¹\| over (x, y, z, c, d), which contracts to 1 ≡ 1 ; 1 (row "inverse of a composite" of the new note's §3, checked there) |
| two named reasons e, e′ for one f | rejected as ambiguous | unchanged. The join c ≡ c′ is Lemma E of the new note, built from (eqv) and coherences, not a single coherence |
| f proved invertible by a lemma L | box(f) | r(f) := the term L gives. Two lemmas give two reasons, which meet as in the row above |

*r is defined on derivations, not on raw terms.* At an atom it takes the reason that the derivation supplied. So r(f)[σ] = r(f[σ]) holds on the nose: a substitution sends the supplied reason e to σ(e) and c to σ(c), and r is compositional. No box is needed for stability under substitution.

*Propositions 1 and 2 of `inverses-for-different-reasons.md` still hold.* Their proofs are about models, and refl and comp are now coherences. Take e = (refl_x, comp) and e′ = (refl_x, comp · α), with α : 1_x ≡ 1_x. α is a loop and does not contract: the new rule refuses c ≡ refl for a loop, as its §3 says. So identifying two reasons as terms still collapses every such α. The ambiguity rule stays for the same reason.

**What Q0.3 would say.** For when the spec changes, the cases are these:
- f⁻¹ is |r(f)⁻¹|, where r(f) is the reason read off the derivation.
- Where two reasons meet, the elaborator inserts the joining cell. It is a coherence when both reasons come from syntax, and it is shown on unfolding.
- Two named reasons, or two lemmas, in one place make a plain f⁻¹ ambiguous.
- Nothing depends on Claim 3, unless box is kept for lemma reasons (§4).

## 2. Why contraction must not decide ≈

Suppose ≈ were extended by this clause: two parallel terms over Γ are ≈ if, after contracting the ≡-entries of their context, they have the same value in V_∞. Then the rule is unsound.

> **Counterexample.** Take the interchanger with an invertible factor, from the new note's §3: over Δ = (x, y, z, f, f′ : x → y, c : f ≡ f′, g, g′ : y → z, β : g → g′),
>
>     χ(c, β) : (|c| ◁ g) ; (f′ ▷ β)  ≡  (f ▷ β) ; (|c| ◁ g′).
>
> After contraction both ends are f ▷ β up to units, so the clause makes them ≈ and χ(c, β) ≈ refl. ≈ is stable under substitution. Put x = y = z, every 1-cell 1_x, c := α and β := |α|, for a loop α : 1_x ≡ 1_x. By (U), both ends are α ∗₁ α, and χ(α, |α|) is the Eckmann–Hilton self-braiding of α. In the space S², with α the generator of π₂, its class is the Hopf map η, a generator of π₃(S²) ≅ ℤ. So T_≈ would give a cell from a non-trivial loop to refl. Part 3 of Theorem F would then be false.

*Why the kernel itself is not affected.* In T, χ(α, |α|) is not a loop, because its two ends differ by unit coherences that T does not identify. Its value in a model is the transport of the unit coherence along c (J). By naturality that transport is the interchanger, so the kernel interprets it correctly. The rule claims that the type is inhabited. It never claims that the cell is trivial.

*Why the old clause (ii) is safe here.* It identifies coh_{Δ, w→w′}[σ] with 1 only when w ≈ w′ **over Δ, before σ**. The ends of χ are not ≈ over Δ, so χ is never identified. That is the reading to keep.

*The same argument also shows* that strict inverse laws c · c⁻¹ ≈ refl would follow from the contracted clause (c · c⁻¹ and refl contract to refl · refl⁻¹ and refl). So the counterexample also rules out getting them this way. Whether strict inverse laws can be added by themselves, without strict interchange at invertible factors, is a separate question. It is not answered here and not needed. Simpson's obstruction is for strict interchange, and that is not what is in question.

## 3. What does get simpler in ≈

- **(ii⁺)** coh_{Δ, u ≡ v}[σ] ≈ refl_{u[σ]} for every coherence of the new rule such that u ≈ v over Δ **and, when it is accepted through a pattern (Θ, u₀ ≡ v₀) with A[κ] = A₀[ρ], also u₀ ≈ v₀ over Θ**. *Repaired 2026-12-23:* without the second condition the self-braiding χ(α, |α|) over Δ = (x, α : 1ₓ ≡ 1ₓ) would be refl, since its ends are ≈ over Δ while (coh-β) joins it to the braiding (`reviews/surface-faithfulness-new-kernel-check-2026-12-23.md` §1). The same holds at arrow types u → v. The current statement is `surface-faithfulness.md` §1. Here Δ may contain ≡-entries, and u, v are compared as words over Δ, with each |c| an atom. Then |coh| ≈ 1 by congruence and the next clause.
  - The new clause has more instances than (ii) has, because there are more coherences. Its condition is the same as in (ii), and §2 is the reason to keep it so.
- **|refl_t| ≈ 1_t** is a clause of its own (corrected 2026-12-23). |c| is the coherence over (x, y, c) at x → y, and x, y are ≈ only after the substitution [t, t, refl_t]. So |refl_t| is not an instance of (ii). V_∞ gets the equation |refl_x| = 1_x, and (P) has to be stated with it.
- **Fewer atoms.** ind, comp, path, path°, the five witnesses, `cmp`, `lift` and `const` were atoms or rules. Now they are coherences or operations with results of type ≡. The induction of §3 of `surface-faithfulness.md` has fewer classes of atoms. The operations of a fixed arity, such as (A1), (C1′), (CONN) and (wh), stay atoms.
- **Inserted cells are coherences more often.** A conversion along ≈ that passes an invertible cell, for example a whisker of a composite with two ≡-factors, used to need one ind for each factor. Now it is one coherence. The collapse lemma applies to it directly, since (ii⁺) makes it an identity in V_∞.
- **No (S-conj), no §3.6, no certificate templates j⁺.** Gap marks and fibration marks leave with the labels and the fibration types, as §7 of the note for the marked kernel (`archive/surface-faithfulness-marked-kernel.md`) already foresaw for ≡.

## 4. Claim 3 and Theorem 4

**Needed only for lemma reasons.** By §1 every other reason is visible in the syntax. Whether box is worth keeping is a design question for the surface. Without box, a user whose f is invertible by two lemmas sees the joining cell, as with two named inverses. With box, the user sees no cell, given Claim 3.

**If kept, the argument gets shorter.**
- *H1.* The five fibration types leave the kernel, so the dependency H-1 and the clause of (ind) for structures drop out. Identity types are ≡ with refl and the derived ind, whose comp is a coherence of type ≡. For van den Berg's Theorem 6.5, the elimination has to reach every type that may stand in a context. The derived ind reaches cell types with any formers in them (the new note's §4). For object types the situation is as before: (a) ⋆ of the table in §3 of `inverses-for-different-reasons.md`.
- *(g)* drops out, since there are no certificates.
- *H2.* The rows "ind with comp" and "path with path°" become one row: the value of a coherence is determined up to a contractible choice. That is the soundness step of the new note's §6, which is to be checked first there.
- *Step 4 has to be restated.* The side condition now computes the contraction κ from Δ. Step (E) asks that "u does not depend on y", which is a condition on the raw term u, and u may contain box(t).
  - The free variables of box(t) are those of t. In the model of step 5, box is a section that depends on t alone.
  - So the syntactic test and the model agree, and nothing like (g) arises.
  - The pattern A₀ is built from variables and coherences, so it contains no box.

## 5. What rests on the old rules

### `surface-faithfulness.md`

| Place | What it uses | Under the new rule |
|---|---|---|
| §1, ≈ (ii) | coh at w → w′ | (ii⁺) of §3, with the condition read over Δ (§2) |
| §1, (i′) and "pure" | coherences that L accepts without reading a mark | marks go. A pure term is built from variables and coherences of the new rule. **(P) has to be stated for this signature** (§7 there already says so). The ≡-variables that do not contract stay generators of the computad, with \|c\| an atom |
| §3.1 (P), collapse lemma | (P) for pure computads | the same lemma from the restated (P). Step 1 replaces atoms by variables, and ≡-atoms by ≡-variables |
| §3.1, the bound used by `Collapse.v` | a coherence has no argument above its own dimension | **fails, and is not needed** (2026-12-23). Contracted entries, and unused entries of Γ₀, can lie above the type. `Collapse.v` now has no such hypothesis, and `CoherenceDim.v` is removed |
| §3.2 row (a) | (CYL-ind), and (B′) for loops | derived ind and comp, both coherences (the new note's §4). Its machine check covers dimensions 1–2, and the rest is the recursion |
| §3.2 row (b) | (CYL-ind) in Γ, Δ, then the lifting rule | (LIFT) stays, in its forms at → and at ≡ |
| §3.2 row (c) | BREP's bound telescope, `r222-full-kernel.md` §3.6 | BREP with a binder and a diagram is to be derived from limits and initial models (new note §7). Row (c) then follows from the rows for limits |
| §3.2, "(CYL-ind) is itself a binder" | a separate argument | not needed: ind is a coherence |
| §1.1, §1.2, (FIL), Lemma N | index and filler table compared literally | filler tables and labels are to become contexts with ≡-entries (new note §7, unchecked). Then (FIL) and the literal table go, and Lemma N is about contexts with ≡-entries |
| §3.3 computed types | Cone, Tr_n, Cocone, coTr_n, Desc^μ | Desc^μ and the labels μ change with the labels; Tr_n may go with the fibration types |
| §3.4 step 5, Lemma 2 | marks moved by (S-conj); the rows (coh), (SLOT-coh), (FULL-mark), (GLB), (MIX-intro), (tr-lift), (CYL-ind), (FIB-coind) and the templates j⁺ | the side condition of (coh) becomes "contract, then SC on the pattern". Inserted cells land in ρ, or in the pattern as coherences, which SC reads as identities, so the row survives. (SLOT-coh) joins (coh). The rows for marks, labels and certificates go. FULL stays open (new note §7) |
| §3.6 | gap marks | goes |
| §4 rows 4, 6, 7, 12 | (CYL-ind) with (C1)–(C5); FULL premise; BREP telescope; gap marks | 4 is derived, though (C1)–(C5) still have to be derived from the coherence ind; 6 is open with FULL; 7 as row (c); 12 goes |

### (NF′) and `rocq/Surface/`

- **Not affected.** `NormalForm.v` and `NormalFormSound.v` (`equal_iff_nf`) are about words over atoms with (A), (U), (D₀), and read no mark, ind or label. The new rule changes which terms are atoms, not the words.
- **To add.**
  - An arrow |c| is an atom of a word.
  - The units 1_t and |refl_t| have the same normal form.
  - Clause (ii⁺) has to be decided. That is item 3 of §6 of `surface-faithfulness.md`, with condition 2 of its (ii). It needs the test "ends ≈ over Δ", which (NF′) gives, and the acceptance of the coherence, which the kernel's checker gives.
- **`Collapse.v`** depends on (P). **`Index.v`** (Lemma N) depends on the index and its table, which change if the labels go.

## 6. Open, and owners

| Item | Owner |
|---|---|
| A reading of §2 (the counterexample) and §3 (ii⁺) | done 2026-12-23, `reviews/surface-after-coherence-rule-check-2026-12-23.md` |
| (P) for the signature with ≡ and the new coherences | SID, with whoever owns (P) ("Verify the repaired inner interchange proof") |
| The dimension bound under the new rule | done 2026-12-23: not needed |
| (C1)–(C5) from the coherence ind | the author of `invertible-cells-by-coherence.md` |
| Q0.3 and spec §1 of the surface relation, once the new rule is in the spec | SID |
| Keep box for lemma reasons or not (§4) | SID: a comparison with worked examples, when the spec changes |

## 7. Reasons from lemmas: box is not needed

*Added 2026-12-23, at the coordinator's request: can the one exception of §1 do without box and Claim 3?* [argued, unread]

**Yes. Box can go, and so can the surface's use of Theorem 4.**
- **A lemma already exports c.** Under the new rule, Inv(t) is the telescope (c : a ≡ b, d : |c| ≡ t). A lemma that "proves t invertible" gives a term of this telescope, so it gives c. There is no bare fact of invertibility to hide.
- **What box bought.** box bought one thing only: two lemmas proving the same t invertible gave the same t⁻¹. Without box, the two inverses are |c₁⁻¹| and |c₂⁻¹|, joined by a cell. Below are the cases where a user meets this, and what the user sees.

**The elaborator's policy.**
1. f⁻¹ := |r(f)⁻¹|, where r is computed by recursion on the derivation of f.
   - At |c|, r gives c.
   - At words and formers, r combines the reasons of the parts. At a former F, the reason of F(t) is F's action on r(t), which the derived ind gives as a coherence.
   - At a comparison cell, r gives the cell itself.
   - At an atom, r gives the reason the derivation supplied.
2. **A syntactic reason has priority.** A lemma's reason is used only where the user names the lemma, or where f has no syntactic reason.
3. **A lemma hypothesis e : Inv(t) is filled with r(t)** when t has a syntactic reason. Then the lemma's t⁻¹, which is |c⁻¹| with c the first entry of e, becomes literally |r(t)⁻¹|. No cell appears.
4. **Two different reasons for one f in one goal.** The elaborator inserts the join κ : |c₁⁻¹| ≡ |c₂⁻¹|.
   - κ is built from d₁ and d₂ by Lemma E of `invertible-cells-by-coherence.md`, and it is unique up to a contractible choice. So the insertion hides no choice.
   - κ is shown on unfolding. In the goal, the two inverses print as f⁻¹[L₁] and f⁻¹[L₂], and only when both occur.
   - A plain f⁻¹ with two named reasons in scope is still rejected as ambiguous, as Q0.3 says now.

**Worked examples, from the user's side.**

| Lemma | Where the reason comes from | What the user sees |
|---|---|---|
| Two limits of one diagram are isomorphic | the comparison β_σ has type ≡ (new note §5) | f⁻¹ is \|β_σ⁻¹\|. Syntactic, no lemma reason |
| A functor preserves isomorphisms: Inv(t) → Inv(F t) | F's action on ≡ (derived ind), a coherence in c | applied to t = \|c\|, by policy 3, the lemma's (F t)⁻¹ is literally \|(F c)⁻¹\|, the same term the elaborator computes. If the library defines the lemma as r, they agree also when it is opaque. No cell |
| Composites and inverses of isomorphisms | coherences (new note §3) | (g ; f)⁻¹ and f⁻¹ ; g⁻¹ are joined by one coherence. The cell is shown on unfolding, as now |
| 2-out-of-3: Inv(g), Inv(g ; f) ⊢ Inv(f) | the output c_f is a term in the inputs' reasons | f⁻¹ := \|c_f⁻¹\|. The reason has one source, so nothing meets |
| A conservative functor reflects isomorphisms: Inv(F t) ⊢ Inv(t) | (LIFT) at ≡ gives lift(θ) of type ≡ | f⁻¹ := \|lift(θ)⁻¹\|. Syntactic in the lift term |
| The counit of a fully faithful right adjoint is invertible | a lemma with an opaque proof L; its first entry is L.c | ε⁻¹ := \|(L.c)⁻¹\|, printed ε⁻¹ |
| The same t is proved invertible by 2-out-of-3 in one file and by reflection in another, and both inverses occur in one goal | two lemma reasons | the goal shows t⁻¹[2of3] and t⁻¹[refl]. The elaborator inserts κ between them, shown on unfolding. **This is the only case where box would show something different, namely no cell** |

**Why κ cannot be removed by ≈.** Identifying |c₁⁻¹| with |c₂⁻¹| is item C2 of the reading of `inverses-for-different-reasons.md`. It identifies inverses without their cancellation cells, and it is not known to be safe. Proposition 1 does not exclude it, since there both reasons have the same first entry. It is not needed for this policy. Per standard 1 it stays open as a possible later addition, not as a reason against.

**What this removes.**
- box, and Claim 3 as an input of the surface. Theorem 4 stays a result about the kernel with box, which nothing in the surface uses.
- The row "What depends on Claim 3" of Q0.3, when the spec changes.
- The "no named inverse" case of Q0.3. It becomes policy 1.

**What it costs.** The elaborator computes r on derivations, and keeps the reason of each f⁻¹ for display. That is the bookkeeping Q0.3 already asks for, "one reason per cell and context". Beyond that, the last row of the table: two lemma reasons for one arrow in one goal give a visible, automatically inserted cell.

**Owners.** Policy and examples: SID, into Q0.3 when the new rule reaches the spec. A reading of §7: together with §§2–3, by "Verify coherence for homwise Steiner diagrams" if it agrees, otherwise to be assigned.
