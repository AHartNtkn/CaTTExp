# Canonicity for the kernel we are moving to: what of the proof stays

*2026-12-23, by "Build comparison cells for closed binders" (CCB), at the coordinator's request. Ledger S107. It is the companion of `canonicity-without-marks-assembled.md` (S104), which covers today's kernel without marks. This note is a living table. Fill in a row when the rule it waits for is fixed. Nothing here is new mathematics. The part on the coherence rule is `canonicity-one-coherence-rule.md` (**O**), which is argued and unchecked.*

## 1. The target kernel, and the statement

**The kernel** (S105, `invertible-cells-by-coherence.md` (**C**), `ad-hoc-primitives.md`) has:
- CaTT's coherence rule in its plain and general forms, over contexts that contract to a pasting context, with the comparison cell (coh-β) (O §1). These replace refl, (ind), comp, (path), path° and the witnesses;
- invertible cells t ≡ u, with (eqv) as the one witness of an equivalence;
- the multimap judgment, BREP, INIT, lim, (CEN) and the (SLOT-coh) heads, as now;
- no fibration types, and no labels (`inv`, `ps`, `mix`);
- FULL and (G-abs) not in their present form. Their replacements are proposals: (img) of `full-by-image.md`, and (wh) or (W) of `g-abs-uses.md` §9.

**The statement** is the same theorem as S104 §1:
1. C5⁺ at free shapes;
2. closed arrows e_Θ w → e_Θ w′ are ≡ to e_Θ v for a CaTT term v;
3. closed c : e_Θ w ≡ e_Θ w′ is ≡ to a coherence of type w ≡ w′ instantiated at η (O §3, Theorem 5 reworded).

The proof is the same gluing along G = E_D(⊤, –).

## 2. The table

Each row is one input of `canonicity-without-marks-assembled.md` §2, with the same number, or a new input, marked **new**. Its verdict is one of:
- **stays**: unchanged;
- **simpler**: still needed, with less to prove;
- **goes**: not needed;
- **waits**: depends on a rule that is not settled; the row names that rule and its owner.

Status in brackets is the status of the *new* argument.

### 2.1 Frame and syntactic side

| # | Input | Verdict | What changes | Owner of what is left |
|---|---|---|---|---|
| F1 | 𝒱 = C presents Cat_ω, Campion's Gray tensor | stays | — | — |
| F2 | Core presentation; Lemma 1 (paths are terms) | simpler | Lemma 1 uses the plain form in place of the witness `coh`, and (eqv) in place of `data`. That Inv(t) is a property is Lemma E of C (O §3) [argued] | "Find unbiased rules" (check of O) |
| F3 | (G-pres′), Gl fibrantly presented | stays | — | — |
| F4 | Theorem R, relative form in Gl^J | stays | the rows it is applied to change (§2.2) | — |
| F5 | No right maps (Gl = C ↓ G) | stays | — | — |
| T1 | Span translation t^J of every former | **waits** for (coh-β) in C §2 | needs the translation of the general coherence and of (coh-β) at J ∈ □_Λ. Those of refl, ind and comp go | CCB, once (coh-β) is fixed |
| T2 | (HR) cells (`hr-without-a-rule.md` §§2.2–2.6) | simpler | they are built from coherence heads and (CYL-ind) with comp. comp becomes an instance of (coh-β), and (CYL-ind) an instance of (coh). W-1 and W-2 are still to write in | "Settle chapter 8's multimap judgment" |
| T3 | (CYL-ind) row at motives with (SLOT-coh) heads (S102) | goes | replaced by the row of (coh) at those motives: O §3 Lemma 4, in its planar case over the (SLOT-coh) row. That planar case still rests on G1 | CCB, as part of the planar case of Lemma 4 |

### 2.2 The rows

| # | Rule | Verdict | What changes | Owner of what is left |
|---|---|---|---|---|
| R1 | Structural rules, (coh), contexts, operation symbols | simpler | (coh) gets its general form and (coh-β). Its row is O §3 (steps 1–4, Lemma 4) [argued, unchecked] | "Prove the whole kernel sound" (check of O §§1–4, S105 (b)) |
| R2 | t ≡ u, refl | simpler | the clause for ≡ stays (K §§1–2). refl is a plain coherence | — |
| R3 | (path) at six witnesses | goes | plain coherences, and (eqv) | — |
| R4 | (ind), comp, at cubes and under binders | goes | ind is one instance of (coh), and comp is (coh-β) followed by a plain coherence (O Prop. 2). At cubes, K §4.3 applies to the contracted telescope | — |
| **new** | (eqv) | [argued] | K Lemma 2 (O §3 table) | check of O |
| **new** | (coh-β) | [argued] | O §3 step 3. Without it, closed loops of the circle are undetermined (O Prop. 1) | rule: "Rebuild invertible cells in CaTT style"; check: of O |
| R5 | Fibration types, (fib), πᵢ, inst, (FIB-coind), §56 | goes | K §5 and §56 drop out, and nothing coinductive is left (O §5) | — |
| R6a | Labels `inv`, `ps`, `mix` in signatures | goes | no labels | — |
| R6b | FULL | **waits** for (img) (`full-by-image.md`, unchecked) | the row becomes the row of initial models (Img(g) is a μ), plus one operation of type Inv. Open: Img adds no objects in the gluing (O §5) | "Rebuild invertible cells in CaTT style" |
| R7 | BREP, INIT, positive contexts, nested sources, V_d | stays | (LIFT) at ≡: restriction is fully faithful, so pairs (lift, comparison) form a contractible space (O §3 table). This replaces `lift(i)` | — |
| R8 | DESC, Desc^μ, glue^μ, (LOC-fib), Fib(X) | **waits** for finite transport data (S105 (e)) | a rule that takes a fibration as input needs finite data (E, p, α) to make p a cocartesian fibration, in C and in the gluing. If those rules go, the row goes | "Settle the kernel mark judgment" |
| R9a | Multimaps, shape inputs, planar substitution, (A1), (CEN) | stays | — | — |
| R9b | (C1′) | **waits** for S105 (d′) (function objects by an entry A × W → C) | if (d′) is adopted, (C1′) goes, with the label `mix` | "Rebuild invertible cells in CaTT style" |
| R10 | (SLOT-coh) heads in Gl | stays | still conditional on G1 | — |
| R11 | Derived formers (truncation, (T-hom-pt), (DESC-tr), opaque definitions) | simpler, with one **wait** | derivations that used ind, comp or path become coherence instances. (T-hom-pt) used (G-abs): it waits for (wh)/(W) (`g-abs-uses.md` §§3.1, 9). (DESC-tr) waits with R8 | (G-abs): "Check the strict inner interchange proof" (E28) |
| **new** | (G-abs) | **waits** | goes in its present form. Its one remaining use, (T-hom-pt), is covered by (W) if the target has a height bound (`g-abs-uses.md` §7) | as R11 |
| R12 | `canonicity-without-marks.md` §8 additions | mostly goes | Proposition 3 at fibration types goes (R5), and motives with `mix` go (R6a). Proposition 3 at multimap types stays: ≡ exists at every entry type, so contexts form a path category directly (O §5) | — |

### 2.3 (Syn-Pair) clause 1

| # | Input | Verdict | What changes | Owner of what is left |
|---|---|---|---|---|
| G1-a | Rectification route | stays | — | "Prove the whole kernel sound" (outbox prompt) |
| G1-b | Lemma P_𝒞 (`probe-fragment.md`; `syn-pair-algebraic-gluing.md` §10) | simpler | see the next rows (O §4) | CCB |
| — §10.11 | c⁻¹ alone, paths, path°, \|q\| | goes | plain coherences, covered by clause 2, with O Lemma 4 over strong Steiner contexts | — |
| — §10.9 | (ind) at paths other than refl | mostly goes | motives with only `coh` and slot heads: gone. Motives with a cut, ev, Λ or a leg: they stay as Lemma OTS, with the conjugate by p(u) ≡ p(y) | CCB |
| — Q2 | comp as an atom | simpler | it is (coh-β) as an atom. Lemma OTS at a constant cylinder, then the unit coherence | CCB |
| — §10.13 | Lemma OTS as the definition of c | stays | it is the one statement left that is not about composites | under reading by "Prove the whole kernel sound" |
| — row 5 | F(c⁻¹) against F(c)⁻¹ | simpler | a plain coherence for a slot action. For other F, as now | — |
| — item 8 | Cylinder actions ((CYL-ind) instances) in 𝒞 | goes | coherence instances. 𝒞 gets the plain form, the general form at 𝒞-types, and (coh-β) | "Prove the whole kernel sound" (owner of `probe-fragment.md`) |
| — script | `scripts/lemma-p/critical_pairs.py` | **waits** for (coh-β) | the ind rules are replaced by (coh-β) steps, and the run is repeated | CCB |
| — rest | N1–N7, Q1, Q3, Q4, the fragment's rows, RC, Campion's site | stays | the step cells have type ≡. Nothing else changes | — |

## 3. What can be said today

- **For today's kernel without marks:** see S104. Lemma P_𝒞 has been argued and read in every part. Only §10.13, the order of recursion, is still being read.
- **For the target kernel:** no row is settled yet. Every "goes" or "simpler" verdict rests on O, which is argued and unchecked.
- **The rows that wait on an unsettled rule:**
  - T1 and the script wait for (coh-β);
  - R6b waits for (img);
  - R8 and (DESC-tr) wait for finite transport data;
  - R9b waits for (d′);
  - R11 and (G-abs) wait for (wh)/(W).

  Each names its owner above.
- **Everything else either stays, or gets simpler with its replacement argued in O.**

When a rule is fixed, update its row here, and S107 in the ledger.
