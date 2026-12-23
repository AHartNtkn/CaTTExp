# Canonicity for the kernel without marks: one statement and every input

*2026-12-23, updated the same day after Lemma P_𝒞 was checked. Assembled by "Build comparison cells for closed binders" (CCB) at the coordinator's request, from the notes cited. Nothing here is new mathematics: it is the statement, and a ledger of what it rests on. Ledger: S104. For the kernel we are moving to, see `canonicity-new-kernel-assembled.md` (S107).*

> **Status (2026-12-23): proved at argument level, and independently checked in every part, for the kernel of §1.**
>
> *Which kernel.* It is the kernel without marks as on main before the fibration types are removed (PR 2848):
> - `kernel-without-marks.md` §§1.1–1.2 and `kernel-without-marks-rules.md` §3;
> - invertibility by t ≡ u, with refl, (path), (ind) and comp;
> - labels `inv`, `ps` and `mix` in signatures only;
> - fibration types, FULL and (G-abs) in their present forms.
>
> It does **not** cover the kernel with the coherence rule and (coh-β); for that, see S107. "At argument level" means proofs by hand, each read by a thread other than its author. Nothing is machine-checked.

## 1. The statement

The kernel is the one without marks: `kernel-without-marks.md` (N) §§1.1–1.2 as revised, with the rule sheet `kernel-without-marks-rules.md` (R) §3. Invertibility is the type t ≡ u, with refl, (path), (ind) and comp. There is no mark judgment. The labels `inv`, `ps` and `mix` occur only in signatures.

> **Theorem (homotopy canonicity at free shapes, kernel without marks).** Let Θ be a pasting context, η its generic diagram, and e_Θ the substitution of η.
> 1. *(C5⁺.)* The comparison F(Θ) → N⟦Θ⟧, from the free model on Θ to the nerve of the closed syntax at ⟦Θ⟧, is an ω-weak equivalence (`kernel-soundness.md` §§24–27, §40).
> 2. *(Arrows.)* Every closed a : e_Θ w → e_Θ w′ is ≡ to e_Θ v, for a CaTT term v : w → w′.
> 3. *(≡.)* Every closed c : e_Θ w ≡ e_Θ w′ is ≡ to path(κ; coh)[η], for a coherence κ : w → w′. In particular w and w′ have the same strict value. So the kernel proves nothing invertible in ⟦Θ⟧ beyond the coherences.
>
> Items 2–3 are Theorem 5 of `canonicity-without-marks.md` §7.

**Proof outline.** The proof glues along G = E_D(⊤, –) (Gl = C ↓ G, a plain comma, with no right maps by Proposition 6 there):
- interpret every rule in Gl^J for J in □_Λ, by Theorem R in its relative form, with the span translation on the syntactic side;
- read the free shape as (P, ⟦Θ⟧, e_P);
- read off items 2–3 from fullness at probe objects and Lemma 1.

## 2. Inputs and their status

Status labels:
- **proved/checked**: argued, and checked independently with its repairs applied;
- **argued**: written out, with the check still pending;
- **open**: not yet written.

### 2.1 The semantic and syntactic frame

| # | Input | Where | Status | Owner |
|---|---|---|---|---|
| F1 | 𝒱 = C presents Cat_ω (coinductive), presentable and biclosed under Campion's Gray tensor | `semantics-gaps.md` §1; Campion arXiv:2311.00205 | literature | — |
| F2 | The core presentation E_D of the syntax, and Lemma 1 (syntactic paths are terms; saturation via (path) at `data`) | `canonicity-without-marks.md` §1 | proved/checked | "Find unbiased rules" |
| F3 | (G-pres′): Gl fibrantly presented, with evaluation a fibration and cube diagrams over the syntax | `kernel-soundness.md` §§48–48.1 | proved/checked (PR 2307; Lemmas A, B second-read) | "Prove the whole kernel sound" |
| F4 | Theorem R, relative form in Gl^J, with (Core_J) | `theorem-r-proof.md` rev. 4; `kernel-soundness.md` §§46.4, 47.1 | proved/checked (PR 2355, §47 check PR 2344) | "Prove the whole kernel sound" |
| F5 | No right maps (Gl = C ↓ G) | `canonicity-without-marks.md` §7.1, Prop. 6 | proved/checked | "Find unbiased rules" |

### 2.2 The syntactic side at cube shapes: the span translation

| # | Input | Where | Status | Owner |
|---|---|---|---|---|
| T1 | Span translation t^J of every former | `kernel-soundness.md` §§32–32.3 | proved/checked (with repairs) | "Prove the whole kernel sound" |
| T2 | (HR) cells of (SLOT-coh) heads at [1], [1]ⁿ, Λ and [2], built from bare and combined-form heads, (CYL-ind) with comp, and `coh`. (SLOT-coh⊗) is not needed | `hr-without-a-rule.md` §§2.2–2.7 | proved/checked: `reviews/hr-without-a-rule-check-2026-12-23.md` §§5–7. W-1, W-2 and X-1 are written in as §2.7, and their reviewer read the write-in in §8 of the same review | "Settle chapter 8's multimap judgment" |
| T3 | Theorem R row for (ind) at motives with (SLOT-coh) heads | `cyl-ind-row-slot-heads.md` (S102), §5 | proved/checked (PR 2686, Q1–Q4 applied). Q4 rests on clause 1 (G1 below) | CCB |

### 2.3 The rows

| # | Rule | Row | Status |
|---|---|---|---|
| R1 | Structural rules, (coh), contexts as bases, operation symbols | `kernel-soundness.md` §40 rows 1–3, 16 | proved/checked |
| R2 | t ≡ u, refl | `canonicity-without-marks.md` §2 | proved/checked |
| R3 | (path), at all six witnesses, (coh≡) included | same, §3 | proved/checked |
| R4 | (ind) and comp, at a point, at cubes and under binders | same, §4; `kernel-soundness.md` §46.3 step 5 | proved/checked (H6b no longer needed) |
| R5 | Fibration types, (fib), πᵢ, inst; (FIB-coind) | same, §5; `kernel-soundness.md` §56 | proved/checked |
| R6 | FULL; marked entries and labels in signatures | same, §6 | proved/checked |
| R7 | BREP (form, leg, intro, β, Λ on cells, cone), INIT, positive contexts, nested sources, V_d targets | `kernel-soundness.md` §40 rows 21–32, as revised by Prop. 6 | proved/checked |
| R8 | DESC, Desc^μ, glue^μ, (LOC-fib), Fib(X) | §40 rows 19, 35–39; Part III of the marked-gluing answer, without the reflections (Prop. 6) | proved/checked |
| R9 | Multimaps, shape inputs, planar substitution; (A1), (C1′), (CEN) | §40 rows 40, 42; (CEN) per spec §8.0 item 3 | proved/checked ((CEN) checked as adopted) |
| R10 | (SLOT-coh) heads in Gl, bare and combined | `kernel-soundness.md` §§52 item 3, 57, 57.1 | proved/checked, through G1-b |
| R11 | Derived formers (truncation, (T-hom-pt), (DESC-tr), opaque definitions unfolded) | §40 rows 17–18, 20, 38, 44 | proved/checked, as their derivations |
| R12 | Additions after the check: Proposition 3 at multimap and fibration types; motives mentioning `mix` through A\ᵐC | `canonicity-without-marks.md` §8 | proved/checked (`reviews/canonicity-without-marks-check-2026-12-23.md` §6, remarks applied) |

### 2.4 The one open step: (Syn-Pair) clause 1

R10, and through it T3's Q4, need Gl to carry the slot structure coherently. There are two routes. Either one suffices.

| # | Input | Where | Status | Owner |
|---|---|---|---|---|
| G1-a | *Rectification:* E_D is an object of Pair, as an algebra over the contractible operad of planar pasting contexts | `kernel-soundness.md` §57.1; `archive/conjectures/retired/contractible-planar-pair-operads.md` (retired 2026-12-23, never sent) | **not needed**: clause 1 is closed by G1-b, since Lemma P_𝒞 is checked (`syn-pair-algebraic-gluing.md` §10.14, PR 2859). The rectification route is kept only as an alternative. The undirected part is argued (Proposition U), and the directed part is reduced to (R1)–(R3), which stay unproved | — |
| G1-b | *Algebraic gluing:* Gl as a T_slot-model over E_D, with no Pair target. This reduces to Lemma L, and then to **Lemma P_𝒞(Π)**, probe coherence for a fragment 𝒞 that contains its own comparisons | `syn-pair-algebraic-gluing.md` §§1–3, 10–10.14; `probe-fragment.md` §§1–5 | **proved/checked at argument level.** §9's Lemma P was withdrawn as circular (PRs 2731, 2734). Every part of §10 was read by a thread other than its author: PRs 2773, 2791, 2797, 2826, 2798, 2808, 2850; the fragment in `reviews/probe-fragment-check-2026-12-23.md` | CCB; "Prove the whole kernel sound" |
| G1-b.1 | RC for strong Steiner contexts, used by Lemma P | `relative-coherence.md` §7.15; ledger D3 (r8 Response 18, r9 Response 15) | proved/checked | — |
| G1-b.2 | (CEN): the residual by a probe is the lax cotensor | spec §8.0 item 3; `residual-beta-gap.md` §§3.2–3.4 | proved/checked | — |
| G1-b.3 | Naturality of terms over (X, f) along rec maps | `reviews/conservativity-reduction-check-2026-12-22.md` §6 | proved/checked | — |
| G1-b.4 | Campion: monoidally suitable site, Day convolution and reflection | arXiv:2311.00205, Def. 3.1, Ex. 3.2, Thms 3.3–3.4, Cor. 3.5 | literature, with the argument of `reviews/syn-pair-lemma-p-second-reading-2026-12-23.md` §5, since S_Θ is not closed under subcomplexes | — |

## 3. What can be said today

- **Proved at argument level, and independently checked in every part:** the theorem of §1, for the kernel named in the status box.
  - G1 holds by route b. Lemma P_𝒞(Π) is §10 of `syn-pair-algebraic-gluing.md` with `probe-fragment.md` §5.
  - The (HR) write-in T2 has been read.
  - R12 has been read (`reviews/canonicity-without-marks-check-2026-12-23.md` §6).
- **Route a** (rectification) is not needed. Its outbox prompt was retired, unsent, on 2026-12-23, after Lemma P_𝒞 was checked.
- **Not machine-checked.** The only machine support is the critical-pair script, `scripts/lemma-p/critical_pairs.py`, which tests the list of clashes and not the fillers.

**What the theorem does not cover:**
- opaque definitions without unfolding (their corollary unfolds them, §40.2 (e));
- the surface language, which is judged against the kernel separately (standard 5);
- the Agda and Rocq formalizations, which are tools and not inputs.

## 4. Checks still needed

None for the theorem of §1, at argument level. For the kernel we are moving to, the open rows are listed in `canonicity-new-kernel-assembled.md`.
