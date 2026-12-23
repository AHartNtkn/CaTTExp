# Reading of the rewritten spec chapters

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. I read `spec/README.md` and chapters 0 to 10 in order, as a reader who knows CaTT. I checked them against the sheet on main after PR 3488 (and PRs 3497, 3502, which touched chapter 9 and the sheet since). I compared each chapter with its version before the rewrite: PR 3453 for chapters 0–4, 3471 for 5–7, 3483 for 8 and 3497 for 9. I also checked every citation into `notes/`.*

## Verdict

**The chapters are right, and they read well on their own.** Every rule and claim that I checked against the sheet agrees with it, with no contradictions. The structure follows the README: each chapter gives the reason, the decision, examples and the meaning, and the statuses and sources go to `notes/spec-status.md`. I checked that the statuses of the old chapters 0–4 did move there (Proposition W, the homotopicality results, Chanavat, `Lim/WeakBase.agda` and others).

**What was lost** was one paragraph, overwritten by a later PR, and a handful of reasons and sources in chapter 9 that went neither to spec-status nor to the sheet. All of them are restored in this PR. **Every citation into `notes/` exists**: each file, and each numbered section, theorem and proposition that is cited.

## Fixed in this PR

| Place | Problem | Fix |
|---|---|---|
| ch. 6 §6.8, (cells) | "No derivation of it from the other rules is known." That is stale. PR 3473 had added an *Independence* paragraph (both (img) and (cells) are independent, with their models), and the rewrite PR 3488 or 3497 overwrote it | the paragraph is restored, citing the marked-cells model as read (`reviews/marked-cells-model-check-2026-12-23.md`), and the sentence points to it |
| ch. 9 §9.3 | reasons and sources dropped, none of them in spec-status: Adian–Rabin for the undecidability of first structures; the source of the lax universal property, and why strict initiality among lax maps is wrong; higher inductive objects as cell complexes with a dependent eliminator; why the System F encoding needs naturality (Awodey–Frey–Speight); the soundness citations and why the class of targets is the widest uniform one; **why the rule is assumed** (it does not follow from finite limits, colimits and descent, by a verified model) | one sentence each, with the citation |
| ch. 9 §9.8 | the section speaks of lax functors and then defines normalised *oplax* functors. The convention (Gagna's) and the agreement with the classical notion through dimension 3 were dropped | restored in one sentence |
| ch. 10, Q2.2 | cites chapter 2 §2.1 for the layering ∂⁻. It is the example at the start of chapter 2 | fixed |
| ch. 3 §3.3, *Lifts* | cites chapter 7 §7.1 for "the lift of an invertible cell into a limit is invertible". That section is the general scheme. The statement is (higher) of sheet §11 | both cited |
| `notes/shape-form-metatheory.md` | said that it applies "once the sheet changes", but the sheet adopted (tensor) in PR 3488 | marked in force, for (tensor) at lists, with the one extra step for Theorem S |

## Left as it is, for the owners

*All four are written in. In chapter 3 only (C2) is named, since (C1) is gone (`kernel-without-marks-conservativity-check-2026-12-23.md`).*

- **ch. 6 has no §6.7** (§6.6 is followed by §6.8). §§6.8 and 6.9 are cited across `notes/`, so renumbering would break links. A one-line §6.7 "(removed)" or a note in the README would do. Owner: "Rewrite the kernel summary sheet".
- **ch. 0 §0.3** lists "one judgment that is not in CaTT, for maps out of a list". ⊢ct of chapter 3 is a second one, although it falls under "judgments on syntax by induction" in the same list. One word would make this exact.
- **ch. 3 §3.7** says that the forms compared "prove the same" for statements that do not mention invertibility. `notes/kernel-without-marks-rules.md` Theorem 5.1 holds under two more conditions (C1), (C2). These could be named.
- **"The usual op"** is the set J = {1, 3, 5, …} in chapter 2 §2.7, which acts on 𝒦, and the set K of odd dimensions in chapter 8 §8.7, which acts on objects. Both are right, since K = J − 1 on homs, but a reader may stumble over it. One clause in §8.7 would help.

## What I checked, by chapter

- **0.** The principles against the sheet's §1 (no β/η, decidability, opaque definitions) and the project standards. The four principles of §0.7 are standard 14.
- **1.** The grammar and judgments against sheet §1, CaTT's side condition, and the list of five operation symbols against sheet §5: (img), (cells), (prod), (tensor) and (effective).
- **2.** SC against sheet §2 and 𝔉's homs. I checked the duality table against Ara–Maltsiniotis's rules for the Gray tensor: odd and even duals reverse the factors, the total dual keeps them, and 1 ∈ J adds a reversal. All eight listed J come out as stated.
- **3.** Contraction, patterns, (coh′), (coh-β) and (eqv) against sheet §4; use_k against sheet §11 (open at gaps for k ≥ 2, as both say); (GRPD-intro), (TRUNC-intro).
- **4.** The weak reading, Proposition W and the test above the kernel, against the old text and spec-status.
- **5.** Formulas for cones and cocones (the leg p_f : p_y → p_x ∗₀ f, the cocone leg q_f : q_x → f ∗₀ q_y), and that the chapter adds no rule.
- **6.** Limits, the arrows clause as (lift→)/(unit→) derived from (tensor), colimits, the full image, (img), (cells), the derived rules and the core, against sheet §6 and §11.
- **7.** Free objects as first structures, against sheet §6 "Diagrams as inputs".
- **8.** Multimaps, planar trees, gaps, mix, (prod) with (A1) and (C1′), and (tensor), against sheet §8. The rows of §8.3, and the example of §8.1, which gives the interchanger in gap 2.
- **9.** h-levels against sheet §9. Fib(X) and (effective) at both types against sheet §7. Signatures, the first and last conditions, morphisms, (nat), (nat-β) and the inputs beside the carrier against sheet §6. "Every map to a groupoid is a fibration" holds (an isofibration to a Kan complex is cartesian and cocartesian).
- **10.** The surface table, and that ≈ is defined in `notes/surface-faithfulness.md`, with the non-strictness of interchange in `notes/surface-conservativity.md` Proposition 4.6.
