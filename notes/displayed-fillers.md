# Displayed fillers: kernel rules that choose nothing (S99)

*2026-12-23, thread "Settle what the surface may identify", ledger S99, from `reviews/kernel-smuggling-review-2026-12-22.md` item 8. [argued; checked by the author of Theorem G, `reviews/displayed-fillers-check-2026-12-23.md`, PR 2496: holds with conditions D1–D6, now in spec §5.4.2]*

## 0. The problem and the proposal

For computed shapes, the kernel currently picks some cells itself:
- Cone(Θ; c) and its fillers Π(Q, B), spec §5.4.2;
- Tr_n's N fillers, and coTr_n's decorations H_{Q,B,l}, §5.4.3;
- Desc^μ's composite faces, "read as the pasting of its data" (chapter 9, §9.2, convention (C)).

So the algorithms of chapter 5 are in the trusted base, against §0.5 ("every bracketing is written out").

**Proposal.** The fillers become part of the rule's **index**, and the kernel only type-checks them, as `rocq/Kernel/Cones.v` already does. The convention (LF) moves to the elaborator.

## 1. The rules with displayed fillers

**Filler tables.** A *filler table* Φ is a finite list of entries ((Q, B) ↦ Π). Each entry is keyed by a coherence head coh_{Q,B}.

**Well-formedness (FIL).** The kernel checks the table Φ for Θ by the ordinary typing judgement. There are three conditions:
1. *Typing.* Each Π is a term over Cone(Q; c) of the prescribed type P_Φ(τc₀) → T_{c₀}, for c₀ = coh_{Q,B}[id]. Here P_Φ is the recursion of §5.4.2, run with Φ in place of RC:

     P_Φ(coh_{Q,B}[γ]) := Φ(Q, B)[Cone(γ)].
2. *Closure.* Every head that occurs in the boundaries of Θ has an entry. So does every head that occurs in the boundaries of an entry's own type. The second clause is what the recursion through P_Φ(τc₀) needs.
3. *Function.* No two entries have the same key. `Cones.v` currently takes the first match. The spec should require distinct keys, so that the table is a function of the head.

**The rules.** Each shape rule takes Φ as an extra index argument and computes its type with P_Φ:
- Cone_Φ(Θ; c);
- Tr_{n,Φ} and coTr_{n,Φ}, whose tables also carry the N fillers and the H_{Q,B,l};
- Desc^μ_Φ, where Φ also lists, for each composite face, the pasting term that is to be read as that face, checked against the face's type.

A missing or ill-typed entry makes the rule's premise fail. Nothing is searched for and nothing is chosen. The kernel contains no algorithm of chapter 5, and §0.5 holds as written.

**Stable under substitution, for free.** Substitution along γ never changes (Q, B), so Φ(Q, B) is looked up by the same key before and after. P_Φ(t[γ]) = P_Φ(t)[Cone(γ)] then holds by the same induction as now, with Φ in place of the RC call.

**Different tables (corrected after the check, D6).** Φ(Q, B) and Φ′(Q, B) are **not** parallel in general: the type P_Φ(τc₀) uses Φ at the heads in B. Instead there is a map of shapes τ : S_Φ(Γ) → S_Φ′(Γ), with comparisons θ_w : P_Φ(w) ⇝ P_Φ′(w)[τ]. Both are built by recursion on dimension from pure comparisons over S(Q), which HSS gives (check §3). They are ordinary terms, and the kernel needs no new rule.

## 2. What the faithfulness argument then assumes

The surface argument (Proposition C, (G), Lemma T and (Red)) uses only three properties of the fillers:
- **(F1) One filler per head.** The same head gets the same filler at every occurrence.
- **(F2) Shape.** Every entry satisfies (LF), inside one hom, and (N′) of `reviews/desc-cocone-route-check-2026-12-22.md` §4.5. Across an object, each interchanger stands as late as possible, by the position rule (LF-χ) of spec §5.4.2 (PR 2474).
- **(F3) Substitution stability.**

With displayed fillers:
- (F3) is automatic, as shown above.
- (F1) is kernel-checked **within one term**, by condition 3 of (FIL). Across a development it becomes an **elaborator invariant**: the elaborator keeps one global table, memoized by (Q, B), and emits its restriction in every index. A linter can check it, by testing that all tables in a development agree on common keys.
- (F2) is a syntactic property of each entry. The elaborator produces it with the construction Π(h) := ι_S ; F_LF ; ι_T (§11), and the syntactic check in spec §5.4.2 can verify it.

**(G) survives** when the elaborator picks the convention and the kernel only checks it. (G), Lemma T and (Red) read the value P(w) through the recursion P(coh_{Q,B}[γ]) = Π(Q, B)[Cone(γ)], and use only (F1)–(F3) about Π. None of them uses the fact that Π was computed inside the kernel. So each proof goes through verbatim with Φ in place of RC.

**Mixed tables (corrected after the check).** The argument first given here assumed one comparison cell per head. It is replaced by Proposition M of the check: if both tables satisfy D1, (F1), (F1≈) and (F2), every loop of index conversions, word conversions and comparisons θ is null, and comparisons may stand anywhere in a chain. A table that fails (F2) must be **opaque to ≈** inside its values (D5). Skipping it in the elaborator is not enough.

**What the check added (D1–D6).** These are now in spec §5.4.2:
- D1: entries are pure;
- D2: (F1≈), with the tie-break T-1;
- D3: descent faces are read through entries for heads;
- D4: exact keys;
- D5: above;
- D6: above.

**(Fill) (2026-12-23, PR 2516).** (F1)–(F2) are stated together as (Fill) in spec §5.4.2. The filler for coh_{Q,B} is a function of (Q, B) alone, never chosen per occurrence, with (LF), (Late) and (T-1) inside it. The dimension-3 search supports late over early, and finds that a per-occurrence choice produces Example X.

## 3. Costs and what changes in the spec

- **Larger indices.** The table holds one entry per head that occurs, closed under boundaries. The elaborator can bind entries as transparent abbreviations, so the printed size stays small.
- **Spec changes (made 2026-12-23 after the check, spec §5.4.2 and §0.5):**
  - §0.5 becomes true again: the kernel chooses nothing.
  - §5.4.2, §5.4.3 and chapter 9 §9.2 (C): the shape rules take Φ, with premise (FIL).
  - (LF) and (LF-P) move to the elaborator's section, with (F1)–(F3).
  - `Cones.v`: require distinct and exact keys (done 2026-12-23, with the typing of each entry).
- **Kernel summary (§10 (LF)):** the kernel sheet's (LF) line becomes "(FIL): the displayed fillers are type-checked". The convention leaves the trusted base.

## 4. What a check should test

1. That the closure condition 2 of (FIL) is finite and computable: the heads in boundaries of entries' types are of lower dimension, so the closure terminates.
2. That Tr_n's N fillers and Desc^μ's composite faces fit the same table format, keyed by data that substitution does not change.
3. That (G), Lemma T and (Red) use nothing about Π beyond (F1)–(F3).
4. The mixed-table reduction of §2, against (N1)–(N3).
