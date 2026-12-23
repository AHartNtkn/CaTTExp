# Check of the plan to narrow SUB to the k-cores

*2026-12-22, ledger S64(c⁗)(ix). By "Verify coherence for homwise Steiner diagrams". Subject: `groupoid-core.md` §§1.24–1.26 (PRs 2177, 2186, 2219). By hand, argument level, against spec §§3.2, 3.9, 6.8, 6.9, 9.1, 9.3 and `grpd-datum.md` §7.1.*

## Verdict

**The plan does not pass as written. A smaller version does, in my view, and it is simpler than both the plan and the present kernel (§4). The smaller version is my own proposal and needs a check by someone else.**

| Question | Answer |
|---|---|
| Circular use of SUB | None found beyond the plain core. My lemmas included (§1) |
| (OBJ-low) | Sound. Not a new principle: it can be derived (§2) |
| (LINV-intro-rel) | Sound, with its hypothesis written as a telescope. It brings back a primitive mark (§2) |
| Core_def for `grpd_1` | **Two problems.** It needs two clauses the spec does not have, and it breaks `grpd_1` on INIT sorts (§3) |
| Is the result simpler? | **No.** Rules and primitive marks go up (§3) |

## 1. Circularity

I looked at what each proof uses, not only at what it names.
- *Low cores* (`low-cores-higher-cuts.md`, §1.18). SUB occurs only as SUB-uni into Core(Y), and through `grpd_1`. No k-core with k ≥ 2, no low-level profile, no `linv_p`.
- *(T-hom-pt)* (`rule-replacements.md` Part B). It uses V := Core(W) in the detection lemma, Core(C) × Core(C) for (G-abs), and SUB-uni at 1_C with profile (∅, …, ∅; inv) for the final `grpd_{n+1}` datum. **So for n ≥ 1 it uses a k-core with k = n + 1 ≥ 2.** The plan keeps these, so there is no circle. But it is a use beyond the plain core, and §1.24's table lists it only as "through (G-abs) or grpd marks".
- *(DESC-tr)* (`archive/truncation-descent-derivation.md`). It uses SUB-uni and SUB-cons into Core(T), at k = 1 only. A `trunc n` witness carries `grpd_{max(n+1, 1)}`, but here the objects are groupoids, so k = 1 suffices.
- *(O-colim), (O-init-g)* (spec §9.1). They compute the `grpd_k` datum by SUB-uni into the k-core, for every k. This matters for any later removal of the k-cores (§5).
- *The product row.* (×-out) has no premise, and C1′ does not mention `linv_p` or `grpd_k`. So building Core_def from it is not circular.

## 2. The two new rules

**(OBJ-low)** is sound, for the reason given in §1.26: it is the meaning of `linv_p`. The restriction to 𝒦(⊤, C) is needed. It is the case T = ⊤ of the relative reader rel(p; e), so the plan states the same reader twice.

**(LINV-intro-rel)** is sound: at each instantiation, its premise is its conclusion read at the generic cell. Two remarks.
- "β : (α ▹ p)^{inv}" marks a composite, and the kernel marks only variables. It has to be the telescope of (GRPD-intro-rel): β inv, and γ : α ▹ p ⇛ β inv.
- *It changes the status of the mark.* Since S82, `linv_p` on a sort is notation for (OP) and (CELL) entries, and spec §9.3 says that no object mark but relative `grpd_k` has a primitive use left. With the rule in place of the entries, relative `linv_p` on a sort is a second primitive mark. The transfer in Proposition B.1 and (BREP-mark) then have to be redone for it.

**Staging** (o₁, then `linv_p`, then o₂) is not circular. But it makes the *definition* of `linv_p` depend on the low-core lifting rule, that is, on DESC^v and on a chain of sketches. Today the definition needs SUB alone.

## 3. Core_def, and the count

**(a) Core_def needs (MIX-refl) and (MIX-iso).** §1.24 says that the core's lifting rule is proved without SUB. That holds for SUB-form and SUB-uni. By §1.6 of the same note, SUB-η needs (MIX-iso), and SUB-tail, "cells into the core are inv", needs both. Neither clause is in the spec, and the plan's list of additions omits them.

**(b) `grpd_1` on an INIT sort breaks.** The mark on a sort X unfolds to an (OP) s_X : X → Sub(X; ; inv) (spec §9.3, "The carrier datum"). Its target must be `lim`, and `lim` lists Sub. The target Core_def(X) = X ×_{[I, X ⊗ I]} [I, X ⊗ I]^♮ contains X ⊗ I, and `lim` excludes ⊗ of a sort. So S¹ and every set-level quotient would lose their signature. §1.24's Cost 2 sees this for the low cores but not for the core.

*Possible repair of (b):* the cotensor datum of `grpd-datum.md` §7.1.4 at k = 1, s : [D¹, X] → X with d ∘ s ≅ 1. Its target is `lim`.

**(c) Count.** "Now" is the present spec.

| | Now | The plan | §4 below |
|---|---|---|---|
| SUB's rules | 6 | 5 (SUB-mark becomes empty) | 5 |
| SUB's profiles | any inv profile | k-cores, k ≥ 2 | k-cores, k ≥ 1 |
| New rules | – | (OBJ-low), (LINV-intro-rel), (MIX-refl), (MIX-iso), one case of `rel` | none |
| Object marks with a primitive use | 1 (relative `grpd_k`) | 2 (and relative `linv_p`) | 1 |
| `lim` clause | Sub(F; π) | Sub(F; k-core); Core_def(F) needs a repair | Sub(F; k-core), Full([⟦Dᵈ⟧, F]; θ. θ inv) |
| Canonicity rows | SUB (all profiles), FULL, INIT | SUB (fewer profiles), FULL, INIT with a relative `linv_p` sort, and the two gap-mark clauses | SUB (fewer profiles), FULL, INIT |
| `linv_p` depends on | SUB | SUB-free, but on DESC^v, INIT and the low-core sketches | FULL |

So the plan trades one rule for four and a case.

## 4. A smaller change: `linv_p` from FULL [proposal, unchecked]

`linv_p` speaks about cells of 𝒦(⊤, C) one level at a time. Those are the points of the lax cotensors [⟦Dᵈ⟧, C], and FULL is comprehension at points. So put

    V_d(C) := Full([⟦Dᵈ⟧, C]; θ. (the d-cell named by θ) inv),      ι_d : V_d(C) → [⟦Dᵈ⟧, C]

and read `C linv_p` as the finite datum, for 1 ≤ d < p,

    s_d : [⟦Dᵈ⟧, C] → V_d(C),      (ε_d : ι_d ∘ s_d ⇒ 1)^{inv}.

*Over a base*, for q : X → B:

    s_d : [⟦Dᵈ⟧, X] ×_{[⟦Dᵈ⟧, B]} V_d(B) → V_d(X),      (ε_d : ι_d ∘ s_d ⇒ π₁)^{inv}.

- *Meaning.* ι_d is a full mono, so s_d exists, uniquely, exactly when every point of the source goes to an invertible d-cell. Over ⊤ that is "every d-cell of C is invertible". Over B the points are pairs of a d-cell u with an invertible cell isomorphic to q(u), so it says "u is inv as soon as q(u) is". This is the reading of spec §9.3, level by level.
- *Intro.* FULL-uni. Its premise is that a generic point, that is, a generic d-cell, is inv, bare or by evidence. This is (LINV-intro-rel)'s premise, so that rule is a substitution.
- *Reader.* For a d-cell u with q(u) inv, FULL-uni at ⊤ gives a point w of the source. By (FULL-mark) at points, the cell named by ι_d s_d w is inv. The component of ε_d at w is an inv cylinder from it to u, so u is inv by (S-conj). So (OBJ-low) and the `linv` case of `rel` are derived in the evidence layer, as (OBJ-k) is.
- *Entailments.* `linv_p ⇒ linv_{p′}` forgets entries. `grpd_1 ⇒ linv_p` is FULL-uni with its premise by (OBJ-1).
- *On INIT sorts.* The source is a finite limit of cotensors by fixed globes and a fixed object, so it is `acc`. The target V_d(X) needs one `lim` clause, in place of the one for Sub at finite-level profiles. V_d is covariant, since maps preserve inv cells. It preserves limits, since a cell of a limit is invertible when its components are. It is accessible, since Dᵈ and its localisation at the top cell are compact. The base part is π₂, and that of ε_d is the pullback's own cell, as now. In Proposition B.1, strength of rec at s_d is (FULL-lift) at an inv cell in place of (SUB-cons).
- *What does not improve.* The scope note for (INIT-lax) stays, for the reason in §1.26 item 3.

**What it gives.**
- No use of a finite-level profile of SUB is left. So SUB can be cut to the k-cores Sub(L; [], …, []; inv), **k ≥ 1, the groupoid core included**. The side condition becomes one number, and SUB-mark goes.
- `grpd_k` and `grpd_1` stay as they are. So Core_def, (MIX-refl) and (MIX-iso) are not needed, and §3's problems do not arise.
- No staging, no low cores and no DESC^v enter the definition of a mark.
- *What is lost:* the p-low cores as objects of the kernel with SUB's rules, Sub(L; [inv]; ∅) included. No use of them is left in the spec. They remain definable terms, at sketch level.

## 5. Later: removing the k-cores for k ≥ 2

This is not part of the plan, but it bears on it.
- *The marks do not need them.* `grpd-datum.md` §7.1.4 has a datum for `grpd_k` by the lax cotensor alone: s : [Dᵏ, X] → [Dᵏ⁻¹, X] with d ∘ s ≅ 1. Its use rule above level k is argued and checked there, relative to Lemma F. (GRPD-intro) and the last step of (T-hom-pt) meet it directly: the generic level-k cell at X := [Dᵏ, C] is what they show to be inv. So these do **not** wait for density.
- *What still needs them* is (O-colim) and (O-init-g) at k ≥ 2, which lift a cocone into the k-core. That is the closure of the k-test, which is reduced to the (k − 1)-core (`k-test-closure.md`).
- So the question for r6 is no longer "can `grpd_k` be defined without SUB?" but "can (O-colim) at every k be proved without the k-core?" I have not looked for a use of (O-colim) at k ≥ 2.

## 6. Items and owners

1. An independent check of §4, above all the `lim` clause for V_d and the transfer in Proposition B.1: coordinator to assign.
2. The spec change, after that check: "Get the groupoid core by comprehension". §§1.24–1.26 should then be marked as superseded.
3. Whether (O-colim) and (O-init-g) are used at k ≥ 2 (§5): the same thread, when it returns to the k-cores.
