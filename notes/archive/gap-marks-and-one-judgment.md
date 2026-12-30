# E32 (5) and (7): gap marks as one `inv` square, and one `inv` judgment with evidence

*2026-12-23, "Settle the kernel mark judgment", for `kernel-shortcuts.md` rows 5 and 7. Argument level, unchecked. Both changes are independent of whether the kernel keeps marks ("Decide whether the kernel needs marks"). Under an evidence-only kernel (`kernel-soundness.md` §55.1), (7) is already its shape, and (5) needs only §1.1.*

## 1. Gap marks: `mix` as notation

### 1.1 The smallest way to declare that a term is `inv`

**No new mechanism is needed.** A hypothesis "u is `inv`", for a term u : a → b over earlier entries, is notation for one of two telescopes of ordinary entries:

- **(D-bi)** bi-inverse data: (s : b → a)(s′ : b → a)(l : s ; u ⇒ 1)^{inv}(r : u ; s′ ⇒ 1)^{inv}. Its evidence for u is inv(u; s, s′, l, r; l, r), spec §3.7.
- **(D-conj)** a marked stand-in: (y : a → b)^{inv}(θ : y ⇒ u)^{inv}. Its evidence for u is conj along θ, an instance of ind. This is the form noted by "Decide whether the kernel needs marks".

Both mark only new variables, which BREP entries and hypotheses already allow. Both are properties. For (D-bi) the space of left inverses with an invertible cell, and of right inverses, is contractible when u is invertible. For (D-conj) it is the based path space at u. So substituting into either has the same meaning as "u inv". I recommend **(D-conj)**, because it uses one marked variable of u's type and one marked cell, and needs no inverse data from the user. A substitution σ meets it with (y ↦ u[σ], θ ↦ 1) and the evidence of u[σ], or with any marked stand-in. (D-bi) is met through the projections of u[σ]'s evidence.

### 1.2 The change

- **Definition.** t mix(P|Q) := □_t `inv`, where □_t := sq(t; ev_A, ev_W) for the curried form (A, W ▸ L\(Z/R)), A := ⊗P, W := ⊗Q (`object-mark-certificates.md` §5). On a k-cell at a shape input, □ is read on the cell as a multimap into its curried target.
- **Declared clause → (D-conj)** at □_x.
- **(MIX-intro) → derived:** its premise instantiated at X := A/⟦D¹⟧, a := ev_A, Y := ⟦D¹⟧\W, b := ev_W is evidence for □_t (O3 of `object-mark-certificates-check-2026-12-22.md`).
- **(source) → derived** from an input's datum (use_1, then (INV-fac)); **(closure) → derived:** cuts into L or R act on □_t as cuts, and a multi-input cut into P or Q goes through Lemma M (⇒). **conj → (S-conj)** at □. **cut → closure.**
- **(target) at p = q = 1 → derived** from (MIX-intro). **At higher (p, q) it stays** as the one primitive: the evidence form `tgt(d_Z; d_P; d_Q)` of `object-marks-as-data.md` §2.4, concluding □_t `inv`.
- **(C1′)** restated: μ(X, m : (A, W ▸ X), (y, θ) for □_m by (D-conj)) → A × W is `inv`. Its soundness is the present one (Theorem 1.3 with C1′'s citation), because the entries mean the same.
- **(×-out)** takes evidence for □_t.
- **A\ᵐC and the marked cotensor of ch. 9:** their marked entries become (D-conj) at □.

### 1.3 Spec text

1. **§8.1, Gap marks.** Replace the mark judgment and its six clauses by: "t mix(P|Q) is notation for □_t `inv` (Lemma M, `object-mark-certificates.md` §5, checked). A hypothesis with a gap mark is notation for the entries (y)^{inv}(θ : y ⇒ □_x)^{inv}. The former clauses are derived: (MIX-intro) by instantiating its premise at the evaluations; (source) from an input's `grpd_1` datum; (closure) by cuts and Lemma M; conj by (S-conj). (target) at p = q = 1 is derived. At higher (p, q) it is the evidence form tgt(d_Z; d_P; d_Q) for □_t, sound by Theorem 1.3."
2. **§8.1, evidence at mix premises.** Delete the grammar m ::= ! | intro(e) | conj | cut. A mix premise asks for `inv` evidence for □_t.
3. **§8.3 (C1′), (×-out); ch. 9 marked cotensor; A\ᵐC:** as in §1.2.
4. **§3.9 (CYL-ind):** the gap-mark exception goes. A gap-marked entry is two ordinary entries (`object-mark-certificates-check-2026-12-22.md` §8).

### 1.4 What breaks if it fails

The change rests on Lemma M in both directions, checked (§8 of that review), and on (target) at higher (p, q). If Lemma M (⇐) fails, which would mean (MIX-intro) is unsound, the old judgment fails with it, so nothing is lost by the change. If (target) at higher (p, q) cannot be stated as evidence for □_t, it stays a clause of a residual mix judgment, and mix is notation everywhere else. The cost is one judgment with one clause.

## 2. One `inv` judgment with evidence

### 2.1 What is stated twice

The bare judgment `!` has clauses: the marked variable, (COH-inv), (OP-inv), (INV-fac), (INV-obj), (DES-inv), (INV⇒PS) for `ps`, (OP-ps), (PS-fac), and the decided clauses (LIFT-inv), (SLOT-coh), `rel`. The evidence layer restates them: `can` with every argument `!` is (OP-inv) and its kin, `inv(e)` is (INV⇒PS), and `dinv(e)` is (DES-inv).

### 2.2 The merged judgment

> **Γ ⊢ t P by e**, for P ∈ {inv, ps}, with one form per clause:
>
>     e ::= x                        a marked variable (or the projection head of an evidence entry, S92)
>         | coh(γ; e⃗; {g ↦ e_g})      (COH-inv), (OP-inv), (OP-ps), (INV-fac), (INV-obj), (PS-fac), for coh[γ], with evidence for its arguments and its keyed top generators
>         | ps(e)                     (INV⇒PS), hd(t) ≥ 1
>         | inv(t; s, s′, l, r; e_l, e_r)
>         | d(e)                      (DES-inv) at linv(e), rinv(e)
>         | ind(…), lift(…), slot(…), tgt(…)   the rules that conclude a mark with an evidence head
>
> Each clause is stated once, with evidence for its premises. Checking is structural: each form names the clause, and its premises are typed and checked recursively.

- **`!` becomes notation**, for the evidence that the syntax-directed search over subterms finds. The search is today's decision procedure, so it terminates. It runs in the elaborator. The kernel never searches.
- **Side conditions.** F(Δ, μ_γ) in (COH) takes μ_γ from the evidence list e⃗ (and the keyed generators, D2 of `object-marks-as-data-check-2026-12-22.md`), as `can` does now.
- **Substitution.** Evidence substitutes by the grammar. Today's judge_subst becomes "the substituted evidence checks", which is the lemma `can` already needs.
- **Saturation (spec §3.7)** becomes a theorem about the search: the search finds evidence whenever some evidence exists that uses only the decided clauses.

### 2.3 Spec text

1. **§3.3.** State each clause once, as an evidence form of "t P by e", with premises met by evidence. Delete "the judgment `Γ ⊢ t inv`" as a separate decided judgment, and say: "`t inv` means that some e with t inv by e is given. `!` is the elaborator's notation for the evidence its search finds."
2. **§3.7.** The evidence grammar is that of §2.2. Delete `can`, `inv(e)` and `dinv(e)` as separate forms: they are coh, ps and d.
3. **Rules with a mark premise** ask for evidence. Most already accept it (§3.7, "everything that asks for a mark").
4. **Sheet §4** the same.

### 2.4 What breaks if it fails

- *Negative uses.* No rule asks that a term **not** be `inv`. (PAR)'s "not marked inv or grpd_k" reads declared marks of a signature's sorts, which is syntax, and it is unchanged.
- *Rules that decide a mark on a generic term*, such as FULL's test and certificates' `by_kernel` members: they become "evidence is given" (FULL at an instance) or a coh/variable form (members). A FULL test that must *decide* membership on a generic term keeps using the search, which is still decidable, but in the kernel. I found none. FULL's θ̂ test reads the mark of the generic body, which is a variable or a coh form, so it is evidence.
- *Size.* Terms carry evidence trees where they now carry `!`. That is elaborator output and not a kernel cost.
- If a rule turns up that needs a decided mark inside the kernel, the kernel keeps the search for that rule only, and the merged judgment is otherwise unchanged.

## 3. Consequence for Rocq

Kernel/Marks.v computes verdicts by search (kernel_judge) and joins in evidence from the kit (`evidence`). After (7) the verdict is computed from an evidence term, with checking per form. This changes the shape of Marks.v, Evidence.v and Certificates.v together, so it waits for the marks decision, as the coordinator asked.
