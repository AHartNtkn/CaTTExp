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


## Appendix A. Former conditions on tables (moved from spec ch. 5 §5.4.2, 2026-12-23)

*No longer required. With indexes in normal form and written forms (spec ch. 0, Q0.3; `surface-faithfulness.md` §§1.1–1.2), the faithfulness theorem asks nothing of a table beyond (FIL). The text below was needed only for Theorem G, under the older reading of ≈ on indexes. It is one admissible way of choosing fillers, and the record of that argument.*

 With indexes in normal form and written forms (ch. 0, Q0.3; `notes/surface-faithfulness.md` §§1.1–1.2), the faithfulness theorem asks nothing of a table beyond (FIL). The conditions below were needed only for Theorem G, under the older reading of ≈ on indexes. They are kept as one admissible way of choosing fillers, and as the record of that argument.

**(Fill), for either chooser** (`notes/reviews/g-loops-all-shapes-2026-12-22.md` §8, PR 2516). Every filler inserted for coh_{Q,B}, whether by the elaborator into a table or by any other producer, is a **function of (Q, B) alone**. It is used by substitution and never chosen per occurrence. Within it:
- (LF): intra-hom side-by-side pastings are left-first;
- (Late) = (LF-χ): each across-object interchanger stands after every layer it can pass;
- (T-1): interchangers tied for last are ordered inside-out, then left-first.

Cocone, which is defined by O, reads these through O. With displayed fillers, (Fill) is a syntactic check on the elaborated index.
- *Evidence (dimension-3 search, `tools/label_collision_dim3.py`, depth 4, 30,818 words).* Late with T-1 gives 0 label mismatches. Early, chosen per scheme, gives mismatches whose labels contain legs, so Proposition C would also need (A) for whiskers by leg composites. A per-occurrence choice gives 704 collisions, which are Example X. So **late is the right choice, not just an admissible one**, and per-occurrence choice is excluded.
- *Why per scheme suffices in the current ≈.* Aligned heads of w and w′ share a scheme, since ≈ relates distinct atoms only through clause (ii), to 1. The position rule keeps the labels index-only wherever the choice is not made per scheme.

**Surface conditions on tables.** The surface's faithfulness argument (Theorem G, `notes/reviews/desc-cocone-route-check-2026-12-22.md` §4.6) uses these, about the elaborator's one global table:
- (F1) one entry per head;
- (F1≈, D2), as corrected: for B ≈ B′ the entries Φ(Q, B) and Φ(Q, B′) need not be joined by a decorated comparison, since their faces can differ by (D₀). What is required is (CL) in (F2);
- (F2) every entry has the form (N′), with B-3′, and the table satisfies **(CL)**: coherence heads in one ≈-class share one middle part, and their outer parts are the splitting comparisons of their faces (`notes/matching-of-chosen-cells.md` §2, read correct in `notes/reviews/mc.md`, PR 2559). (CL) fixes a canonical normal form, so the pieces compose literally. The elaborator therefore chooses fillers **by ≈-class**. (LF) with (LF-χ) and T-1 is kept as one admissible way to choose the middle part. *Status:* this replaces (LF)/(LF-χ)/T-1 as the requirement; the dimension-3 search by "Review the conservativity reduction proof" is still to confirm it. Before (CL), the requirement was (LF) with (LF-χ) and T-1, (N′), and B-3′ (M-2 of `notes/reviews/displayed-fillers-second-reading-2026-12-23.md`, PR 2508). B-3′ is a separate clause: a table can meet (N′) and still fail it;
- (D5) the surface uses ≈ inside the values of a shape **only if** its table passes the syntactic check for (F2). Otherwise those values are opaque to ≈, and they are used only through the comparison τ.

- (M-1) **G1 holds for S_Φ(Γ) for every Φ meeting (FIL), by transport along τ.** τ is an equivalence: the two shapes attach the same generators along attaching maps that are joined by `inv` cells, in the left-proper raw model structure. Theorem G and Proposition M apply G1 to the shape of each table.

Mixed tables meeting these conditions give only null loops (Proposition M of the check, argued; second reading in PR 2508, which holds with M-1 to M-3).


*Not required since 2026-12-23 (see above): (LF) and its clauses are one admissible choice.*

**Whiskering convention (LF)** (ledger S66; `notes/reviews/g-loops-lemma-o-2026-12-22.md` Proposition C and Example X; `notes/conservativity-reduction.md` §11).
- *Cells of Cone(Q; c).* (Red) needs only the weaker description (N′) of `notes/reviews/desc-cocone-route-check-2026-12-22.md` §4.5: in Π(h), the leg p_X occurs once, whiskered, and the other factors before and after it depend only on h. **Condition (B-3′)** (`notes/reviews/g-loops-structure-check-2026-12-22.md` B-3, as weakened in `notes/reviews/g-loops-all-shapes-2026-12-22.md` §5.2): each factor of Π(h) other than p_X is either *h-local*, a coherence over the scheme of h determined by the instance of h alone, or has its partner's leg among its arguments. The left-first choice of §11 meets B-3′ but not B-3 as first worded. Its boundary coherences ι_S and ι_T are h-local, and in index dimension ≥ 3 they can have only index cells as arguments. The same condition, with shape generators as tags, is (N′_S) for Tr_n and coTr_n (same note, §5.3). That convention can always be met, and it is compatible with (LF) (`notes/conservativity-reduction.md` §11). So (LF) itself is not strengthened. *An admissible instance, not required: the compositional clauses (LF-P).* One choice of Π that meets (N′), with an empty prefix and a one-factor suffix, is this composite over the generic scheme, in every dimension j ≥ 0 of the whisker:
  - P(X ∗ₖ Y) := P(Y) ∗ₖ P(X), for vertical composition at the top dimension;
  - P(X ▹ⱼ v) := P(X) ▹ⱼ v, a right whisker, which adds no factor;
  - P(u ◃ⱼ X) := (u ◃ⱼ P(X)) ; I_j(p_u, X), a left whisker, which adds **exactly one** factor, the interchanger atom I_j(p_u, X), standing **directly after** the whiskered block;
  - P(1) := 1.

  Here I_j(p_u, X) is the coherence of its type over the generic whisker scheme. RC supplies it, since the join context is coherent in every dimension (ledger B19), and its direction is the lax orientation, which the crossing-aware check accepts.
  - *Survives substitution.* Π is substituted literally, and I_j(…)[Cone(γ)] is again one coherence head with a substitution, so one atom.
  - *What it gives.* Each whiskering adds at most one extra factor, directly after its block, which is (N). With the intra-hom clause below, it also fixes the order of side-by-side factors.
  - *To check:* the typing of I_j for j ≥ 1 (index dimension ≥ 3), and that the lax orientation puts the factor after the block in every dimension. If it is before, use the mirror clause, but then on one fixed side throughout.
- *Scope.* (LF) applies to side-by-side pastings **inside one hom**, where interchange is an equation in 𝔉 and coherences are accepted in both directions. Across an object, interchange is directed (§2). The type then fixes which crossings occur, but **not where an interchanger χ stands** relative to the whiskered layers it can pass by naturality, which is an equation in 𝔉 (`notes/reviews/g-loops-all-shapes-2026-12-22.md` §7, PR 2474). Hence the position rule:
  - **(LF-χ)** Every across-object interchanger stands **as late as possible**, after every whiskered layer it can pass by naturality. Equivalently, those layers are whiskered by the source form of the crossing.
  - **(T-1) Tie-break.** Two across-object interchangers that can each pass the other by naturality are ordered **inside-out**, by the nesting of their crossings in the tree, and **left-first** among crossings that are not nested (`notes/reviews/tr-actual-choice-and-late-rule-check-2026-12-23.md` §2).
  - (LF-χ) with (T-1) is deterministic on the chosen cell's tree and stable under putting P(X) in for p_X, so Proposition C applies.
  - It is met by **choosing** the filler with each χ late, which RC can do since the composite is a filler of the same type. No conjugation is needed.

  *Achievability:* take RC's filler F_LF : S_LF → T_LF, and compose it with intra-hom interchange coherences ι_S : S → S_LF and ι_T : T_LF → T, which are accepted both ways. Choose F_LF with each χ late, in the order of (T-1) (`notes/conservativity-reduction.md` §11, argued; checked with a typing fix in PR 2450).
- *What it says.* Every chosen cell of every shape (Π(Q, B) here; Tr_n's N fillers and coTr_n's decorations H_{Q,B,l} of §5.4.3, both chosen directly; Desc^μ's chosen pastings, chapter 9 §9.2 convention (C)) writes each whisker by an intra-hom pasting of side-by-side cells in one canonical form: the **left-first linearization**. Cocone := O(Cone(O–)) is defined by duality, so its chosen cells are the **O-images** of left-first cells, which are right-first in the odd directions (`notes/reviews/g-loops-all-shapes-2026-12-22.md` §2). coTr_n is not: in L it is a decoration whose H's are chosen directly (§5.4.3), so (LF) applies to them left-first (same note, §5.3). Proposition C needs only one deterministic convention for each shape, so this changes nothing else. The top cells of the pasting are listed in the order of the leftmost-first traversal of the pasting tree. For example, for α : f ⇒ f′ and β : g ⇒ g′ side by side, the form is (α ▹ g) ∗₁ (f′ ◃ β), never (f ◃ β) ∗₁ (α ▹ g′).
- *Why it costs the user nothing.*
  - Π is computed by the elaborator (RC on Cone(Q; c), once per pair (Q, B)), and so are the H's and Desc^μ's pastings. It writes them into the table. A user never supplies one, so nothing a user writes changes.
  - The convention is a deterministic rule on the pasting tree of Q, which is finite, so the algorithm can always follow it.
  - Under substitution, chosen cells are substituted literally, so the convention is preserved.
  - In the images of ≈, related heads (Q, B) ≈ (Q, B′) have the same Q and the same class in 𝔉. The linearization depends only on that class, so related heads get the same whiskers.
- *What it gives.* With (LF), each whisker in a P-value is a function of the 𝔉-class of the index subterm it whiskers by. That is Proposition C's determinism, so aligned whiskers of P(w) and P(w′) agree for w ≈ w′, and Example X cannot arise.
- *A table from elsewhere.* The kernel accepts any table that meets (FIL). The surface tests (LF) syntactically before it uses ≈ inside the table's values (D5), comparing each whisker with the left-first linearization of its pasting. The test is decidable, because pasting trees are finite.

