# Canonicity for the kernel we are moving to: what of the proof stays

*2026-12-23, by "Build comparison cells for closed binders" (CCB), at the coordinator's request. Ledger S107. It is the companion of `canonicity-without-marks-assembled.md` (S104), which covers today's kernel without marks. This note is a living table. Fill in a row when the rule it waits for is fixed. Nothing here is new mathematics. The part on the coherence rule is `canonicity-one-coherence-rule.md` (**O**), which is argued and unchecked.*

## 0. The theorem, its inputs, and their readings (2026-12-23, CCB)

*This section states the result for the kernel as it will stand. The sections after it keep the history.*

### 0.1 The kernel

The kernel has these rules:
- **One coherence rule over planar trees** (`one-pasting-rule.md` §1): plain and general forms, contraction (E) including equivalences between objects as edges, and (coh-β). Composition of multimaps is the operation case. (A1) stays an operation.
- **Invertible cells** t ≡ u, with (eqv) as the one witness of an equivalence (two inverses).
- **Signatures with ≡-entries** (S105 (f)).
- **Universal structures**, in one of the two forms still open:
  - (a) the binder BREP with INIT (§§7–8);
  - (b) the first-or-last rule of `ad-hoc-primitives.md` §2.3: (form), (lift), (unit), and (nat), (nat-β) for terms of every dimension along morphisms (§10).
- **Descent**: the one rule (DESC) at → and ≡. Level 0 is glue. Maps and cells are given by **two finite operations**, (DESC-po, maps) and (DESC-lax, maps), each stating Inv of one comparison of map objects (`reviews/descent-maps-finite-form-check-2026-12-23.md`, with D1-a and D1-b and P := all maps over A). Both variances are included.
- **The full image**: Img, the core as a last structure, and (full), with (img) and (gen) as instances.
  - *Slot, if set B of `one-comparison-principle.md` is adopted:* (img) and (cells) in place of (full), with (gen) a theorem. Its row is §13.
- (CEN).
- No fibration types, no labels, no FULL, no (G-abs).
- Premises displayed as in `decidability-new-kernel.md` §8 (P1–P6).

### 0.2 The theorem

> **Theorem (canonicity).** For the kernel of §0.1, with either form of universal structures:
> 1. C5⁺ holds at free shapes;
> 2. every closed arrow e_Θ w → e_Θ w′ is ≡ to e_Θ v for a CaTT term v;
> 3. every closed c : e_Θ w ≡ e_Θ w′ is ≡ to a coherence of type w ≡ w′ instantiated at η.
>
> In particular, every finite observation of a closed element of a last structure, such as a stream, is canonical at free shapes.

**Proof.** Glue along G = E_D(⊤, –), with Gl = C ↓ G over the inductive C. Every rule has a row in Gl (§0.3), and route (B) handles open terms. Read off at free shapes by fullness at probe objects and Lemma 1.

**Status (2026-12-23): read in full, at argument level, for the kernel on the sheet.** With §§13–15 read (`reviews/canonicity-first-last-structures-check-2026-12-23.md` §4c, PR 3162) and repair P-a written in (§14.1), every row of the table below has had a reading by a thread other than its author. Nothing is machine-checked except the clash script, which now includes the first-or-last rule (§14.1).

### 0.3 Inputs, and the readings each has had

| Input | Where | Reading |
|---|---|---|
| C presents Cat_ω; Campion's Gray tensor | F1 | citation |
| Gl fibrantly presented; no right maps | F3, F5 | checked (S104) |
| Theorem R, relative form in Gl^J | F4; §§7–8 for the new formers | checked for today's kernel (S104); §§7–8 read (§5.4) |
| (B2): transitions of J-points invertible | `kernel-soundness.md` §32 | checked (S104); used essentially in §8 (§5.4) |
| Span translation of the coherence rule and (coh-β), with R1 and R2 | T1, `coh-beta-span-translation.md` | read (§5.2); R1 and R2 written in and read (§5.3) |
| Row of (coh) with contraction and (coh-β) | O §§1–4 | argued; check owned by "Prove the whole kernel sound" (S105 (b)) |
| (eqv) with two inverses; its η | §4, with E1 | read (§5) |
| Lemma 1 (paths are terms) in the plain form | F2, O Lemma E | argued; with the check of O |
| Lemma P_𝒞(Π) and Lemma L (Syn-Pair clause 1) | G1-b, `syn-pair-algebraic-gluing.md` §10 | read in every part for today's kernel (S104); its restatement for the coherence rule: §4 (read, §5) and §14 (read, review §4c, with P-a written in as §14.1) |
| Clash list for the fragment | script, `--coh-beta --assoc`, and with `--first-last` | machine run: 0 open pairs in both (§14.1) |
| Descent rows (D1–D3), including any two fibrations and Fib⁻ via X ↓ p | `canonicity-descent-and-image.md` §1, §11.2 | read (§5.3; review §4b) |
| Descent for maps as two finite operations; map objects glued as last structures | §15 | read (review §4c), the mixed part included |
| K1: G commutes with Core, over the inductive C | `canonicity-descent-and-image.md` §2.2 | read (§5.3); needs S105 (f) |
| *If Core is the last groupoid over Y* (`what-could-still-go.md` §§1.2–1.3): K1 is no longer an input; only the monicity of G(Core S) → Core(G S) is used, and it is derived | §16 | argued (CCB), unread |
| (full), (img), (gen) | §11.5 | read (review §4b) |
| (img) and (cells) in the form of `ad-hoc-primitives.md` §2.4, with Cell(X) a last structure | §§13, 13.1 | read (review §4c) |
| Limits with linear entries, \|W\| and W ×_G A | §8, §11.4 | read (§5.4; review §4b) |
| Universal structures (a): BREP, INIT | R7, §7 | checked (S104); §7 read (§5.4) |
| Universal structures (b), first structures | §9.1, §10 | read (review PR 3077) |
| Universal structures (b), last structures in Gl, without K2 | §9.1, §10.4 | read (review §§1–2) |
| Apex clause for last structures with source parameters | §9.1 | read by "Settle chapter 8's multimap judgment": right, once *product* is corrected to *pullback over U_{E(a)}* (written in) |
| Last structures exist in C, with entries that are cells | `ad-hoc-primitives.md` §2.3, item 4 | read for `lim` targets; owner of that note for the rest |
| (nat) true in C at last structures | `reviews/first-or-last-structure-check-2026-12-23.md` | read |
| (nat-β) determines nat, at every dimension | §10.2–10.3 | read (review §3; and independently by "Review the conservativity reduction proof") |
| One pasting rule: no new translation clause; cells at several vertices through the m-ary comparison of Lemma L | §9.2 | read (review §4; "Settle chapter 8's multimap judgment" against the rule text) |
| "Contracts" covers object equivalences as edges | §9.2 | in the rule text (PR 3097) |
| Last structures whose targets are not `lim` (e.g. conaturals, X → ⊤ ⊔ X), in Gl | §12 | argued (CCB); the argument in `ad-hoc-primitives.md` §2.3 item 4 read here |
| (DESC-tr) | §11.3; `wanted-rows-second-batch.md` Theorem 4 | **unread**, owner "Review the checker's new features"; it is derived, so it adds no row |
| Decidability's displayed premises | §11.6 | read (review §4b) |

### 0.4 What is not claimed

- **K2 is false.** G does not preserve last structures (streams over ⟦D¹⟧). Canonicity does not need it. No rule may state a property of a last structure's C-part that its syntactic part lacks, except the core, where K1 holds.
- Nothing is claimed in the coinductive model D. K1 needs finite depth.
- Nothing is machine-checked beyond the clash script.

### 0.5 Open, with owners

1. ~~The restatement of Lemma P_𝒞 for the coherence rule.~~ Argued: §4 with §14. A reading of §14 is needed, by a thread other than CCB.
2. ~~The apex clause of §9.1, read.~~ Read, corrected (pullback).
3. (DESC-tr) Theorem 4 and `directed-classifier.md`, read. Owner: "Review the checker's new features".
4. The check of O §§1–4. Owner: "Prove the whole kernel sound".
5. Rule texts: "at every dimension" for (nat) and (nat-β), and "contracts" with object edges. Owner: "Make the kernel uniform in CaTT style".
6. S105 (f) in the spec. Owner: "Rewrite the kernel summary sheet".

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

**The gluing is over the inductive C, where invertibility has finite depth** (§5.3). K1 needs this. A closed ≡-datum is built from the top of the tower down, using (eqv) with two inverses, and in the coinductive model there is no reason for K1 to hold. K1 also needs **signatures with ≡-entries** (S105 (f)), for the walking invertible disks J_k. "Rewrite the kernel summary sheet" is putting these into the spec.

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
| T1 | Span translation t^J of every former | simpler [read, argument level] | `coh-beta-span-translation.md`. At each vertex the translation is the rule itself. The transition cell is derived ind over the cylinder context. Its base is (coh-β) · HR_pattern · (coh-β)⁻¹, together with the ends' comparisons (R1). The cylinder contracts by solving for τ_y at every J, including directed J (R2). (coh-β) translates to comp of that ind. Circle case: ℓ ≡ ω. Read in §5.2, with R1 and R2 written in (§5 there) | — |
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
| R6b | FULL | replaced [argued, unchecked] | by the full image with (img) and (gen) (`full-image-and-core-draft.md`), and the core as a limit (`core-and-points-operations.md` §2C). `canonicity-descent-and-image.md` §2: Inv-typed operations are determined by O8, and the rows hold in Gl given **K1** (G commutes with Core, argued through the walking invertible disks J_k) | check of K1 |
| R7 | BREP, INIT, positive contexts, nested sources, V_d | stays | (LIFT) at ≡: restriction is fully faithful, so pairs (lift, comparison) form a contractible space (O §3 table). This replaces `lift(i)` | — |
| R8 | Descent: (DESC-po) and (DESC-lax), or (DESC-span) with (DESC-loc) (`descent-from-algebras.md`); the one (DESC) rule with glue at level 0 and two finite operations for maps (§15) | stays; glue componentwise, the map objects glued as last structures (§15) [argued, unchecked] | `canonicity-descent-and-image.md` §1. The rows in Gl are componentwise: G preserves fibrations given as finite data, and the structure map is glued by level 1 (pseudo maps) after base change. The translation needs no comparison cell. Condition D1: level 1 glues pseudo maps, never lax ones | check of that note |
| R9a | Multimaps, shape inputs, planar substitution, (A1), (CEN) | stays | — | — |
| R9b | (C1′), and (CONN) | goes (probably) | no wanted result uses them (`wanted-results.md`) | — |
| R10 | (SLOT-coh) heads in Gl | stays | still conditional on G1 | — |
| R11 | Derived formers (truncation, (T-hom-pt), (DESC-tr), opaque definitions) | simpler | derivations that used ind, comp or path become coherence instances. (T-hom-pt) is taken in its version with families, through (gen) (`wanted-results.md`; `core-and-points-operations.md` §0), so (wh) and (W) are not needed. (DESC-tr) is derived and adds no row (§11.3); its derivation is to be ported from marks to data | — |
| **new** | (G-abs) | goes | no wanted result needs it (`wanted-results.md`). Its last use, (T-hom-pt), goes through (gen) | — |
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
| — script | `scripts/lemma-p/critical_pairs.py --coh-beta --assoc` | done | 229 pairs: 217 join, 12 interchanges, **0 open** (`canonicity-descent-and-image.md` §3) | — |
| — rest | N1–N7, Q1, Q3, Q4, the fragment's rows, RC, Campion's site | stays | the step cells have type ≡. Nothing else changes | — |

## 3. What can be said today

- **For today's kernel without marks:** see S104. Lemma P_𝒞 has been argued and read in every part. Only §10.13, the order of recursion, is still being read.
- **For the target kernel:** no row is settled yet. Every "goes" or "simpler" verdict rests on O, which is argued and unchecked.
- **The rows that wait on an unsettled rule (updated 2026-12-23):**
  - (coh-β) is now in the rule. T1 is argued in `coh-beta-span-translation.md`, and read (§5.2): right, with R1 and R2 to write in. The script is done.
  - FULL goes to (img) and (gen), and (G-abs) and (T-hom-pt) go through (gen). Both are proposals.
  - (CONN) and (C1′) probably go.
  - Descent (R8) is argued in `canonicity-descent-and-image.md` §1. (DESC-tr) stays open.

- **Everything else either stays, or gets simpler with its replacement argued in O.**

When a rule is fixed, update its row here, and S107 in the ledger.

## 4. The recursion of §10.13 in the new kernel (2026-12-23, "Prove the whole kernel sound") [argued]

*This answers: which cases of the open-term recursion (`syn-pair-algebraic-gluing.md` §10.13, with L1–L3 of `reviews/lemma-p-ots-recursion-reading-2026-12-23.md`) change once invertible cells come from the one coherence rule with (coh-β), and whether the recursion still terminates under contraction.*

**Cases that go:**
- ind(d; e) (§10.9);
- the (CYL-ind) instances (item 8);
- c⁻¹, path, path° and |q| (§10.11).

All of these are now coh instances, so the coh case handles them.

**The plain coh case stays** as in §10.13, over a context that is itself a pasting context, or a strong Steiner context in 𝒞.

**The general coh case is new.** Let T = coh_{Δ,A}[σ], where Δ contracts to Γ₀ by κ, and the pattern (Θ, A₀, ρ) is displayed in the term. Define ⟦T⟧ρ_env as the composite of two pieces.
1. *The leg.* This is a cell T ≡ T_pat, where T_pat := coh_{Θ,A₀}[ρ ∘ σ₀] conjugated by the cells σ(c) at the contracted entries, and σ₀ is σ restricted to Γ₀. The leg is itself an instance of the general rule. After contraction its type is p ≡ p, a refl pattern, accepted by the plain form, or by R of `canonicity-one-coherence-rule-check-2026-12-23.md` §3. **The leg is used as a step only. Its own square is not computed here.** It is computed only if the leg occurs as an atom in some other term, and then by this same case, whose leg is a step again. So there is no regress.
2. *The pattern's square.* This is ⟦coh_{Θ,A₀}[ρ]⟧ in the environment that gives each variable v of Γ₀ the cylinder ⟦σ_v⟧ρ_env. It is computed by the plain coh case.

At σ(c) = refl, the leg is (coh-β), or under R it is a refl instance. This is the old Q2 (comp as an atom).

**L1 still holds in this case,** and the reason is the rule's own premise. The sides of the composite have two parts:
- the pattern's sides, which are the squares of A₀'s ends at ρ, and A₀[ρ] = A[κ] literally;
- the leg's sides.

Choose the leg relative to the legs of A's ends, as a general coh whose type names those boundary legs. Then the sides are literally ⟦∂T⟧. So the boundary lemma goes through, and the literal premise A[κ] = A₀[ρ] is exactly what it needs.

**Termination under y := x, c := refl.** The recursion makes only two calls:
- the calls on σ's components, which are subterms of T;
- the call on the pattern (Θ, A₀, ρ), which is displayed in T's index and is therefore also a subterm.

**Contraction is never performed by the recursion.** κ and the pattern are read off the term, and the contracted variables y and c contribute only to the leg, which has no recursive call. So the recursion is still structural on displayed syntax, and it terminates. The same holds for R, which is a reading in premises and not a step of the recursion.

**The ev clause (L1's fix) is unaffected.** Its dispatch is on the environment's cylinders. A cylinder ⟦σ_c⟧ for an ≡-argument never ends at a generic cell, so it never triggers a lookup.

**One new question: (eqv).** If (eqv) is a former of 𝒞, as the replacement of `data` and (DES), its case needs a leg eqv[x, y, t, s, l, r] ≡ κ, where κ is the normal ≡-cell, the RC `coh` between N(x) and N(y). The available cells give |eqv| ≡ t ≡ N(t) ≡ |κ|, but nothing turns |c| ≡ |c′| into c ≡ c′. That step is O8 of C's requirements. It went through (B), which is now gone, and it is not derivable by contraction, since c′ : x ≡ x is a loop. So **either (eqv) needs an η-type comparison**, eqv(|c|, d_c) ≡ c for the inverse data d_c that `coh` builds from c, **or O8 needs another derivation.** The translation test of `canonicity-one-coherence-rule.md` Proposition 1 is the way to decide this. If no rule pins down eqv beyond eqv°, a translation eqv ↦ eqv · z, for a loop z with |z| ≡ 1, would preserve every rule. The same question affects part 3 of the statement (§1) at closed eqv-terms. Owner: "Rebuild invertible cells in CaTT style". I am trying it next.

*First attempt (same day).*
- **The translation test cannot refute it.** In every model of (coh) and (eqv), |·| is an equivalence. Both based spaces Σ_y (u ≡ y) and Σ_y Equiv(u, y) are contractible: the second is a retract of the first through eqv and |·|. A map between contractible based spaces over B is a fibrewise equivalence, so η holds in every model.
- **O8 is derivable syntactically, if (eqv) takes two inverses** (S3′ of `reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md`). Contract c to get t = 1. Then Σ_s (s ; 1 ≡ 1) ≅ Σ_s (s ≡ 1), which contracts by (E). This is not a literal contraction, since both sides of l are composites (E1 of the §5 reading). It is the equivalence of contexts (s, l) ↦ (s, u⁻¹ · l), where u : s ; 1 ≡ s is the unit coherence, with inverse (s, l′) ↦ (s, u · l′). Its two composites are joined by the coherences u⁻¹ · u ≡ refl and u · u⁻¹ ≡ refl. After it, the context is contracted by (E), and the same holds for (s′, r). So the inverse data of |c| form a contractible context. The fibrewise-equivalence argument then runs with contexts in place of Σ-types: total equivalence gives fibrewise equivalence, by (coh) at the based path space. It gives eqv(|c|, d_c) ≡ c, and from that O8.
- **With one inverse it does not run.** (s, l, r) is not contractible over t, so eqv may depend on r, and the argument stops at the step where the data are compared.

**Recommendation:** adopt S3′ (two inverses). Then (eqv) needs no η clause, and the row "(eqv) in 𝒞" uses the derived η as its leg. [argued, not checked]

| Row of §2.3 | Update |
|---|---|
| §10.13 | **stays, read** (`reviews/lemma-p-ots-recursion-reading-2026-12-23.md`, with L1–L3). In the new kernel it gets the general coh case above and loses ind |
| **new** | (eqv) in 𝒞, and part 3 at closed eqv-terms: **simpler**. With two inverses (S3′), η and O8 are derived (§4), read by CCB in §5, with E1 still to state |

## 5. Reading record

| Date | Part | Reader | Verdict |
|---|---|---|---|
| 2026-12-23 | §4, the η argument for (eqv) with two inverses (O8 derived) | CCB | **right at argument level, with one point to state (E1)**; see below |

**Reading of §4's η argument (CCB, 2026-12-23).** The claim is that with (eqv) taking two inverses, eqv(|c|, d_c) ≡ c is derivable, and with it O8. I checked it as the HoTT argument "a fibrewise map of based families whose total spaces are contractible is a fibrewise equivalence", carried out with contexts.

1. *The total spaces.*
   - Σ_y (x ≡ y) is the based path context. It contracts by the rule.
   - Σ_y Equiv(x, y), with Equiv the context (t, s, l, s′, r), is a retract of it. Φ sends c to (|c|, d_c), and Ψ is eqv. The composite Φ ∘ Ψ ≡ id holds because:
     - its first component is eqv°;
     - its second compares two inverse data over the same t, and inverse data are contractible over t (point 2).

   No step uses O8, so there is no circle.
2. *Inverse data are contractible, with two inverses.* Over (x, y, c) with t := |c|, contract c. Then t = |refl|, which a plain coherence joins to 1_x. The context (s, l : s ; t ≡ 1) is equivalent to (s, l′ : s ≡ 1) by the unit coherence, and the latter contracts by the rule (s is a variable side). The same holds for (s′, r). Right. With one inverse (s, l, r), the data form a quasi-inverse, which is not a proposition, and the argument stops, as §4 says.
3. *From total to fibrewise.* Transport along y-paths is the general rule (O Prop. 2), so the usual proof applies:
   - each Φ_y gets an inverse G_y;
   - Ψ ≡ G Φ Ψ ≡ G;
   - so Ψ Φ ≡ G Φ ≡ id.

   This gives eqv(|c|, d_c) ≡ c over (x, y, c). At y := x, c := refl, it says that the loop ℓ := eqv(|refl|, d_refl) of C §5 is ≡ refl. So the corrected ê of C is ≡ eqv, and both may be kept.
4. *O8.* From |c| ≡ |c′|, get c ≡ eqv(|c|, d_c) ≡ eqv(|c′|, d_{c′}) ≡ c′. The middle step moves (t, D) along the given cell, using point 2.
5. *The translation test.* The test eqv ↦ eqv · z with |z| ≡ 1 does not refute this. By point 4, every such z is ≡ refl, so the translation is trivial up to ≡. That agrees with §4's model argument.

**E1 (to state).** Point 2's contractibility is an *equivalence of contexts* followed by a contraction. It is not a literal contraction, because l : s ; |refl| ≡ 1 has a composite on both sides. The fibrewise argument needs only contractibility up to equivalence of contexts (K Prop. 3, contexts form a path category). But §4 says "contracts by (E)", and it should name the equivalence (s, l) ↦ (s, u⁻¹ · l), with u the unit coherence, and its two composites.

**Verdict.** Right at argument level, given E1. Adopt S3′ (two inverses), as §4 recommends. Then the row "(eqv) in 𝒞" uses the derived η as its leg, and part 3 of the statement holds at closed eqv-terms. Those two rows no longer wait on an η rule. They rest on this argument, which has now been read once, by CCB.

### 5.2 Reading of `coh-beta-span-translation.md` (row T1) (2026-12-23, "Prove the whole kernel sound") [read, argument level]

**Verdict: the circle case is right, and the general clause is right after two repairs, one of them to §2.4.** I found no obstruction to T1.

**§1, the circle. Right.** q ≡ c over Δ is derived ind with base β: the contracted motive is q[a, refl] ≡ refl_a, which is β's type. So ℓ = q[a, ω] ≡ ω. *Note on naming.* O's own loop, the one its Proposition 1 refutes, is q[a, refl], since its translations send it to refl and to ω. With (coh-β) that one is ≡ refl = ω⁰ directly. Both closed loops are determined, so O's counterexample is closed in both readings. The translation of ℓ, and its κ_ℓ ∈ D at a constant point, are right.

**§2.1, solved form. Right for invertible transitions.** The three contraction steps are valid instances of (E). The last step contracts the cell variable c_{r′} against s_c, which (E) allows, since B may be any type. Two additions:
- **R1 (literal base type).** HR(A)[κ^{r→r′}] has as its sides the transitions of A's *ends*. When the ends are themselves general instances, those transitions are ind(base′) at κ, which is not literally base′. So the base β_r · HR_pat · β_{r′}⁻¹ has the right boundary only if the composite also takes, as arguments, the comparisons comp = (coh-β) of the ends' ind instances, one dimension down. With them, "formed by `coh` with HR(A)'s ends as its boundary" is literal. Without them it is not. The recursion is on the dimension of A's ends, and it terminates.
- **B5 points.** The (B5) transitions come as ordinary squares. Turning them into solved form is an equivalence of contexts that moves invertible cells across, of the same kind as E1 in §4. Its cell is a coherence with invertible arguments, so it lies in D, and κ_γ stays in D after composing with it. That answers the first check asked for in §2.1.

**R2 (§2.4, directed J): wrong as written, with a repair.** Along a directed edge of J, the transition τ_y is a directed cell, so τ_u⁻¹ in s_c does not exist. "(B2) transitions are still invertible" holds for the transitions of the invertible data, not for directed edges.
*Repair, which is uniform and also works for invertible J.* Do not solve for c_{r′}. Contract each copy by its own cell, (y_r, c_r) and (y_{r′}, c_{r′}). Then **solve for the transition of y**: s : τ_y ≡ |c_r|⁻¹ ; τ_u ; |c_{r′}|, with τ_y a variable on the left. That is again an instance of (E), at the cell type of τ_y, and it inverts only the c's, which are always invertible. After contraction τ_y becomes τ_u, up to units. I recommend this form in place of §2.1's at every J. Then §2.4 needs no separate argument, and the (B5) conversion is the same equivalence of contexts.

**§2.2 and §2.3. Right.** The contracted HR type x ≡ conj(refl_s, x, refl_t) is a pure pattern whose ends have equal values. The transition of β is comp of the ind instance, which is again (coh-β), followed by units. So the translation is closed under its own clauses.

**§3, the script.** I did not rerun it. The reported change from 4 open pairs to 2 matches O §4's prediction.

| Item | Owner |
|---|---|
| R1 (the base takes the ends' comparisons) and R2 (solve for τ_y, at every J) written into `coh-beta-span-translation.md` | CCB |

## 6. Canonicity without the binder ∀Δ.Φ (2026-12-23, CCB) [argued, unchecked]

> **Correction (2026-12-23).** The binder is not on its way out, and the choice is open (Anthony, 2026-12-23: "hard to prove" is no reason against a rule). This section is kept as the comparison for the version without the binder. The main line is §7, with the binder.

*Asked by the coordinator. The form is `rules-from-wanted-results.md` §4.1 with `ad-hoc-primitives.md` §2.2. Limits and initial models remain, each with a universal structure, existence and uniqueness, and with no term over a variable model. β for an open term, rec_σ ∘ c[μΔ, η] ≡ c[σ], is no longer a rule. The form is being checked by "Prove SUB's binder laws".*

### 6.1 The direct argument

The gluing is the same, Gl = C ↓ G with G = E_D(⊤, –), with no right maps. But every rule is now a rule about **closed data and a substitution**, so each one is interpreted in Gl itself. There are no cubes Gl^J, no Theorem R, and no span translation.

| Rule | Its row in Gl | Rests on |
|---|---|---|
| (coh), plain and general, and (coh-β) | O §3: Δ → Γ₀ is an equivalence in the gluing, by the clause for ≡ | K §§1–2, O §3 |
| t ≡ u; (eqv) with two inverses | K §§1–2; §§4–5 here | — |
| Limits: ∀Φ, π, Λc, β, u(θ) | componentwise: G preserves limits, so (∀Φ_C, ∀Φ_syn, induced) has the universal structure. Existence and uniqueness are componentwise, since every premise is over Γ | G preserves limits, the lax cotensor included |
| Initial models: μΔ, η, rec_σ, rec's cell, uniqueness | semantic μ in C, syntactic μΔ, and the structure map rec_C into G(μΔ_syn), which carries a C-model of Δ through G(η). Uniqueness is componentwise | **Lemma L**, if Δ has entries that are multimaps or tensors. Otherwise only that G preserves limits |
| Multimaps, ⊗, I, residuals, planar composites, (SLOT-coh) | Gl carries the slot structure | **Lemma L ⇐ Lemma P_𝒞(Π)**, with Step 1′ (§6.2) |
| (CEN) | componentwise | as now |
| Descent | `canonicity-descent-and-image.md` §1 | D1 |
| Core, Img, (img), (gen) | `canonicity-descent-and-image.md` §2 | K1 |

**The free shapes and the read-off are unchanged.**
- ⟦Θ⟧ is an initial model, so its glued value (P, ⟦Θ⟧, e_P) comes from the μ row.
- Parts 2–3 of §1 are read off by fullness at probe objects and Lemma 1 (K §7).
- Part 1, C5⁺, is the same comparison.

### 6.2 Lemma P without the binder: Step 1′

Lemma P_𝒞 used BREP's Λ twice:
- at the probe context P_θ⃗ = (X, f), in Step 1 (§9.2 of `syn-pair-algebraic-gluing.md`, second reading L1: "Λ with a list apex");
- at (Π; a⃗), in Lemma P_𝒞(Π) (`probe-fragment.md` §5).

Both are uses of β at open terms. Replace them as follows.
- **The maps stay.** t ↦ t[⊗⟦θ⃗⟧, m] is substitution. rec_f : ⊗⟦θ⃗⟧ → X exists over P_θ⃗, because its premise f is over Γ = P_θ⃗. So it is an instance of the new rule, not a term over a variable model.
- **What is lost is the comparison** rec_f ∘ t[⊗⟦θ⃗⟧, m] ≅ t for all t at once. Prove it for the fragment only:

> **Step 1′.** For every 𝒞-term t over P_θ⃗ (resp. over (Π; a⃗)), there is an `inv` 𝒞-cell ν_t : rec_f ∘ t[⊗⟦θ⃗⟧, m] ≅ t, chosen relative to the ν's of t's boundary.

*Proof, by induction on t.*
- *At f:* rec_f ∘ m ≡ f, which is rec's own cell, from closed data.
- *At a former F of 𝒞:* rec_f ∘ F(a⃗[m]) ≅ F(rec_f ∘ a⃗[m]) ≅ F(a⃗), the second step by the ν of the arguments. The first step is F's naturality under postcomposition with a map:
  - for `coh` and the (SLOT-coh) heads: functoriality and the heads' naturality instances;
  - for the cut, the residuals, lim and the shape-pair row: the row's uniqueness at closed data, which stays;
  - for (CEN) and (DES): their cells.
- *Relative choice:* as in §10.13, where the boundary/substitution lemma L1 makes ν literal on boundaries.

This is `binder-representability.md` Prop. B.3, "for each particular term", made uniform over the explicit fragment 𝒞. It needs no rule beyond the rows of 𝒞. ∎

**With Step 1′ in place of Step 1, the rest of Lemma P_𝒞 is unchanged:**
- `probe-fragment.md` §§1–5, with "BREP's Λ at (X, f) and (Π; a⃗)" replaced by rec and Step 1′;
- the normalization §§10–10.14.

The reduction of P_𝒞(Π) to P_𝒞 is then rec at the initial model of the positive context (Π; a⃗), with Step 1′.

### 6.3 What is still needed, and what goes

| Part of the current proof | Without the binder |
|---|---|
| Theorem R, relative form in Gl^J (F4) | **goes.** It existed for β at open terms |
| Gl^J, cubes □_Λ, cube diagrams in (G-pres′) (F3) | **goes.** F3 reduces to Gl being presented, with evaluation a fibration |
| The span translation t^J (T1), with `coh-beta-span-translation.md` | **goes as an input.** It stays as a method of proof (`rules-from-wanted-results.md` §4.1, last line) |
| (HR) cells (T2), and (SLOT-coh⊗) admissibility through Claim H | **goes as an input.** It served only the span translation |
| S102, the (CYL-ind) row at slot heads (T3) | **goes** (it was going already, by the coherence rule) |
| Closed-binder comparison cells, (REIDX), BREP-β rows (R7 in part) | **go.** They exist because of the binder |
| BREP's Λ in 𝒞 (N6 of the normalization check) | **replaced** by rec and Step 1′ |
| Lemma P_𝒞 and P_𝒞(Π), §§10–10.14, `probe-fragment.md` | **stays**, with Step 1′ |
| Lemma L, (Syn-Pair) clause 1 | **stays**, if multimaps stay. It is needed for Gl to carry the slot structure, and for μ with multimap entries |
| The rows of limits and initial models | **simpler:** componentwise, closed data only |
| (coh), (coh-β), ≡, (eqv) | stay, as in §§2, 4–5 |
| Descent (D1), core and image (K1) | stay, as in `canonicity-descent-and-image.md` |
| The critical-pair script | stays as evidence for §10's clash list. It never used the binder |

**So the shorter argument is:** componentwise rows in Gl for every rule, Lemma L for the multimap structure, and the read-off at free shapes. Its only non-routine input is Lemma P_𝒞(Π), which is checked at argument level for the present kernel, plus Step 1′, which is new.

### 6.4 To check

1. **Step 1′**, especially the cut and residual cases, where naturality under rec_f is the row's uniqueness. It must be applied to a non-closed W (here P_θ⃗), which the new rule allows because every premise is over Γ.
2. **The μ row for signatures with multimap entries.** It uses Lemma L in Gl. Lemma L uses P_𝒞(Π), which uses μ of positive contexts in the *syntax* only. So there is no circle, but the order should be stated.
3. **That no derived rule uses β at an open term.** This is `ad-hoc-primitives.md` §2.2's search by rule names, with its stated risk.

## 7. With the binder: does canonicity hold? (2026-12-23, CCB) [argued]

*The question is factual: in the new kernel with ∀Δ.Φ kept, does canonicity hold or fail?*

**Answer: it holds at argument level, and no row has been found false.** The proof is the one of §§1–5, with the binder's rows from today's kernel. These are:
- Theorem R in its relative form in Gl^J;
- the span translation;
- (HR);
- the closed-binder comparison cells.

Each row that the binder needs, and its status in the new kernel:

| Row | Status with the new rules | False anywhere? |
|---|---|---|
| Theorem R, relative form in Gl^J (F4) | stays as checked for today's kernel. Its new formers enter only through the span translation | no |
| Span translation of the general coherence rule and of (coh-β) (T1) | read (§5.2), with R1 and R2 written in. Directed J is covered by solving for τ_y | no. O Prop. 1 shows what goes wrong *without* (coh-β): closed loops are undetermined. With (coh-β) the circle loop ℓ ≡ ω |
| (HR) cells at directed J (T2) | checked; plain coherences, unchanged | no |
| Operations with fixed arities: descent, (img), (gen), (eqv) | the transition cell is one coherence instance at invertible transitions (`canonicity-descent-and-image.md` §1.2) | no |
| BREP-β at open terms whose body contains the new formers | follows from Theorem R once each former has its span translation and its row in Gl^J. For the fixed-arity operations, the Gl^J rows are those of `canonicity-descent-and-image.md`, taken pointwise in J | no, given D1 and K1 pointwise. Fun(J, Gl) computes limits, colimits and Core pointwise |
| **The core as a limit with an entry \|W\| → Y** (`core-and-points-operations.md` §2C) | **not yet translated.** It is a limit whose entry has a source S(W) that is not an apex or a tensor. Its span translation and its row in Gl^J need the same treatment as the other entry shapes: the comparison cell of the universal property at each transition. No obstruction is visible, since S(W) = \|W\| preserves colimits and is an initial model with a row. **This is the one row to write** | not known to be false |
| Lemma P_𝒞(Π) | checked at argument level. With the binder, Step 1 uses Λ as before, and Step 1′ of §6 is not needed | no |

**Rows that would be false, flagged.** None found.

The nearest case is the one already settled. Without (coh-β), the general coherence rule leaves closed loops undetermined (O Prop. 1), and canonicity fails for the circle. With (coh-β) in the rule (PR 2845), that case closes. If (coh-β) were ever dropped again, that row would be false, with or without the binder.

**Open, in order:**
1. ~~The span translation, and the Gl^J row, of limits whose entries have source |W| (or, generally, S(W) preserving colimits).~~ Written in §8.
2. K1 and D1 (`canonicity-descent-and-image.md`), pointwise in J. Owner: a reader.
3. A check of §7 as a whole once 1 is written.

## 8. The row left in §7: limits whose entries have source |W|, or any linear S(W) (2026-12-23, CCB) [argued, unchecked]

*This is the one row of §7 still to write. The object is the core as a limit, Core(Y) := ∀().(e : |W| → Y) (`core-and-points-operations.md` §2C). The same treatment covers the general linear entries S(W) of that section's proposal.*

**What a limit former needs for route (B)** (`kernel-soundness.md` §32, (B1), (B2)):
- a vertex clause, the former at each vertex;
- a transition cell at each transition of a J-point, which is the comparison cell of the universal property;
- a row in Gl^J.

For an entry whose source is the apex W, the comparison is built from Λ at the apex W := ∀Φ_r and uniqueness. For an entry with source S(W), one more thing is needed: **S acts on maps of apexes**, so that a cone at W′ restricts along f : W → W′.

**S's action, for each linear S.**
- *|W|.* For f : W → W′, put |f| := rec of the model (|W′|, η′ ∘ f, the datum of |W′|), out of |W| = μ(X; η : W → X; the `grpd_1` datum). This is a closed-data rec with premises over Γ. Its functoriality cells, |g f| ≡ |g| |f| and |1| ≡ 1, come from initial-model uniqueness.
- *A ⊗ W and W ⊗ A:* f ↦ 1 ⊗ f, the tensor's row.
- *A × W:* the same, through (C1′) or its replacement.
- *W ×_G A over a groupoid G:* pullback functoriality.

All of these are terms, and their cells are uniqueness cells.

**The translation of Core** at a J-point Y^J:
- *Vertex:* Core(Y_r), with ε_r : |Core(Y_r)| → Y_r and ι_r := ε_r ∘ η.
- *Transition r → r′:* Core(τ) := Λ(τ_Y ∘ ε_r) : Core(Y_r) → Core(Y_{r′}). This is the cone at apex Core(Y_r) with entry τ_Y ∘ ε_r : |Core(Y_r)| → Y_{r′}.
- *Its transition cell* is the β-cell π ∘ Λ(…) ≡ τ_Y ∘ ε_r, a ≡-cell. So it lies in D, as (B2) requires.
- *This relies on (B2):* the transition of c is a ≡-cell, because (B2) makes the transitions of a map-typed J-point invertible (§5.4). Without (B2) the row would be false: for c₀ = 0 and c₁ = 1 into ⟦D¹⟧, factor(c) would need a cell 0 ⇒ 1 in Core(⟦D¹⟧), which is discrete.
- *The transition of Λc* (for c : |W| → Y, the former "factor") is u(θ). Here θ : ε_{r′} ∘ |Core(τ) ∘ Λc_r| ≡ c_{r′} is composed from:
  - the β-cells at r and r′;
  - |–|'s functoriality cell;
  - the transition of c.

  All of these are ≡-cells. So the transition is u(θ), a ≡-cell between maps, whose β is π ∘ u(θ) ≡ θ.
- *(B2) for Core's mark results* (the groupoid datum and mono of §2C items 4–5). These are derived terms, so they translate by their derivations.

**The row in Gl^J.** Fun(J, Gl) computes Core pointwise if Gl does (K1 at each vertex). A transition of glued objects is a glued map, and Core is functorial in it by Core(τ) above. Initial models |W| in Gl^J are the INIT row, pointwise. So Core's universal property holds in Gl^J, which is what Theorem R needs at a body containing Core or factor.

**BREP with a nonempty Δ and an entry |W|** (the binder form). β at open terms with such an entry is Theorem R's statement for this former. Theorem R needs only the row in Gl^J and the span translation, both above. So no new input appears.

**Is any case false?** The one place where something could fail is K1, at the syntactic component: closed cells of S with invertible boundaries must come from closed maps into Core S. If K1 failed, the glued core would not be componentwise. Then (gen), and also Core's row in Gl^J, would fail at closed objects. `canonicity-descent-and-image.md` §2.2 argues K1 through the walking invertible disks J_k, using signatures with ≡-entries (S105 (f)). **No counterexample is known, and K1 is the row to check first.**

**Status.** §7's open row 1 is written. Canonicity in the new kernel with the binder holds at argument level, given K1 and D1, and no row has been found false. A check of §§7–8 is needed, by a thread other than CCB.

### 5.3 Reading of `canonicity-descent-and-image.md` (D1–D3, K1) and of R1 and R2 as written (2026-12-23, "Prove the whole kernel sound") [read, argument level]

**R1 and R2** are written into `coh-beta-span-translation.md` §5 as intended (PR 2957). The R2 step, s : τ_y ≡ |c_r|⁻¹ ; τ_u ; |c_{r′}| with τ_y on the left, is a valid (E) step also when τ_y is directed.

**D1 (level 1 glues pseudo maps): met.** `kernel-summary.md` §7 (PR 2965) states level 1 of both operations for any two fibrations over the base. A map is given by maps of fibrations between the restrictions, and a cell of **type ≡** compares them with e, or with the transports. So only pseudo maps are glued. Gl uses it exactly so:
- ψ_B and ψ_C are maps of fibrations;
- their compatibility with e, and for (DESC-lax) the square ψ₁ ∘ h_X ≅ φ*G(h_S) ∘ ψ₀, is the invertible cell that a glued map carries.

No lax map is ever glued, and the generality "any two fibrations" is what lets F′ := φ*G(glue_S) be used. **Not a restriction.**

**D2 (G preserves T and the lax cotensor): met.** G = E_D(⊤, –) is the 𝒱-hom of an enriched category with lax cotensors, so G[⟦D¹⟧, X] ≃ [⟦D¹⟧, G X] by the definition of the cotensor, in the orientation that the cotensor has. T E is a limit built from it, so G preserves T E. **Not a restriction.**

**D3 (base change adds no rule): met.** It is `descent-from-algebras.md` §2.3, whose β-cells are BREP's.

**K1 (G(Core S) ≃ Core(G S)): met in Gl = C ↓ G. It is a real restriction on the choice of semantic side: it can fail over D.**
- *G(Core S) is a groupoid.* Its k-cells are the closed k-cells of Core S, which are ≡-cells with closed inverses. So the comparison exists, and it is monic by mono and limit preservation, as the note says.
- *Essential surjectivity.* This is where the note's argument assumes what it needs. It takes "c with closed ≡-data", but Core(G S) consists of the cells of G S that are invertible **in C's sense**, and the question is whether those have closed ≡-data. They do in the inductive C. There, invertibility has finite depth: an invertible c has inverse data (s, l, s′, r) whose cells l and r are invertible at a lower depth, and the tower ends in ≡-cells. Apply (eqv) with two inverses from the top down: each level turns arrow-with-≡-inverse-data into an ≡-cell. So c has closed ≡-data. Then the note's J_k step gives the cell of Core S.
- *In D* (coinductive), an invertible cell may have only an infinite tower of inverse data, and no finite application of (eqv) reaches it. Then K1 can fail. So **canonicity with (img), (gen) and the core has to use the gluing over the inductive C.** It does (C ↓ G), but §60 and the statement in §1 should say so.
- *The J_k step* needs signatures with ≡-entries (S105 (f)), as the note says. Without them I see no quick replacement: |D¹| maps only into groupoids, and S is not one. So K1's proof is **conditional on S105 (f)**, which is a real dependency.

**The rest of §2.** Lemma 2.1 is right: Inv-typed operations are determined by O8, which is read. The naturality of (gen) and the adjunction are right.

| Condition | Met? |
|---|---|
| D1, D2, D3 | met |
| K1 | met over C, given S105 (f). It fails to have a reason over D, so the gluing must be over the inductive C |

### 5.4 Reading of §§7–8 (2026-12-23, "Prove the whole kernel sound") [read, argument level]

*K1 and D1 are read in §5.3. Both are met over the inductive C, and K1 needs S105 (f). Here they are taken pointwise in J, and the reading is of §8 and then §7.*

**K1 and D1 pointwise in J: met.** J-points are functors J → Gl, and their maps carry invertible naturality cells ((B2) of `kernel-soundness.md` §32). With pseudo transformations, Fun(J, Gl) computes Core pointwise, and its universal property is pointwise: pseudo maps W^J → Core(Y^J) correspond to pseudo maps |W|^J → Y^J. Level 1 of descent is used pointwise, again with pseudo maps.

**§8: right, and (B2) is essential here, not a convenience.** Core's (LIFT) row at k ≥ 1 admits only ≡-cells, because cells W ⊗ I → Core(Y) are maps |W ⊗ I| ≃ |W| → Y. So the transition of factor(c), u(θ), exists only if θ is a ≡-cell. θ is composed of β-cells, |–|'s functoriality cell, and **the transition of c**. Those are ≡-cells exactly because (B2) makes the transitions of a map-typed J-point invertible, even along directed edges of J. Only the objects' transitions τ_W and τ_Y may be directed.
- *Without (B2) the row would be false.* Take W = ⊤, Y = ⟦D¹⟧ constant, c₀ = 0, c₁ = 1, with the directed arrow as a "transition". Then factor(c) would need a cell 0 ⇒ 1 in Core(⟦D¹⟧), which is discrete. This is not a J-point under (B2), so it does not arise.
- §8 should say this in one line: "the transition of c is a ≡-cell by (B2)".
- The rest is right: |f| by rec, with its cells from uniqueness; Core(τ) := Λ(τ_Y ∘ ε_r), with its transition cell a β-cell in D; the INIT row for |W| pointwise; and the binder form through Theorem R.

**§7: right.** Every row is listed with its status, and the one that §7 left open is now §8. The claim "no row false" is the conclusion of §§5.2–5.4, given:
- K1, which needs S105 (f) and the gluing over the inductive C;
- D1, which is met;
- (B2), which is already part of route (B).

**What canonicity for the new kernel now rests on, in one list.**
1. S105 (f), signatures with ≡-entries, for the walking invertible disks J_k in K1.
2. The gluing over the inductive C, not D, for K1. This is a choice, not a gap. State it in §1.
3. The descent form of `kernel-summary.md` §7 with level 1 for pseudo maps, as written.
4. The remaining open items of the table: (DESC-tr), the cone shape (F), and the general descent row.

## 9. Canonicity for two proposed rules (2026-12-23, CCB) [argued, unchecked]

*Asked by the coordinator, so that both proposals are tested early. Neither fails. Each needs one stated condition, given below.*

### 9.1 First-or-last structures with (nat) (`rules-from-wanted-results.md` §§6–6.4)

**Sign + (first structure).** By §6.2's Proposition, the rule and BREP give the same, so §§7–8 apply unchanged. (nat) is Theorem R's statement for this former.

**Sign − (last structure), the row in Gl.**
- Let Σ have linear sources S and covariant `lim` targets T. A glued structure on (X_C, X_syn, x) is made of:
  - a syntactic structure on X_syn;
  - a C-structure on X_C;
  - compatibility through the comparisons S_C(G Y) → G(S Y).

  These comparisons exist for every linear S:
  - for ⊗ they are Lemma L's lax comparison;
  - for ×, ×_G and the limit parts they are G preserving limits;
  - for |W| they are rec out of |G W|, since G(|W|) carries the groupoid datum.
- **The last glued structure** is (P, U_syn, x), where:
  - U_syn is the syntactic last structure;
  - P is the last C-structure in the slice C / G(U_syn), over the glued parameters.

  P exists by the argument of §6.3 run in that slice. The slice is presentable, colimits in it are computed in C, and S_C is linear. A map from any glued structure is the pair of the two lifts, and uniqueness is componentwise. So (form), (lift) and (unit) are interpreted.

**Is any closed term stuck? Closed elements of a stream object.** Let Str be the last structure (X, hd : X → A, tl : X → X), and s : ⊤ → Str any closed term, whatever rules built it.
- Its glued value is a point of P. Here P is the C-object of syntactic streams that come with a compatible semantic stream of observations.
- So hd ∘ tlⁿ ∘ s has a glued value whose C-part is a semantic point of A_C, over the syntactic term.
- At a free shape A = ⟦Θ⟧, fullness at probe objects then makes it a CaTT term (K §7). The same holds for its cells.

**So each finite observation of a closed stream is canonical,** and so is each finite observation of any closed element of a last structure. The gluing never evaluates a term, so no term can be left stuck. A rule could only break this by having no interpretation in Gl, and (nat) has one (next paragraph). Canonicity does not claim that every closed stream is ≡ to a corecursion [σ] ∘ w, and it does not need to.

**(nat) at sign − in Gl.** (nat) is interpreted in Gl if Theorem R holds in Gl^J for this former. Theorem R needs the span translation and the row in Gl^J.
- *The graph of a structure morphism h : σ → τ* is the span σ ←1– σ –h→ τ. It is a structure at J, since any functor S or T sends a graph to the graph of S(h) or T(h). This is (B5) as at sign +.
- *Vertex and transition clause, when the parameters of the source stand still.* The vertex clause is U_r. The transition clause is [τ_* υ_r] : U_r → U_{r′}, as for Core in §8, with the morphism cell as its transition cell.
- *The apex clause, which is new.* A parameter E in a source, such as step : E × X → X for automata, makes U_Σ contravariant in E. A transition of E then gives no map of the last structures. At an apex a of J, the last structure in Fun(J, Gl) is the limit over a/J of the targets' last structures, each restricted along E's transition into **the apex's own last structure U_{E(a)}, which is itself in the diagram**. For a span a → r, a → r′ this is the **pullback** U_{E(r)} ×_{U_{E(a)}} U_{E(r′)}, not the product. *(Corrected after the reading by "Settle chapter 8's multimap judgment".)* A plain product is not a structure at the apex: with E = 1 and bit streams, a pair (s, s′) with s ≠ s′ has no output at a. The restriction maps are lifts, by (lift) of U_{E(r)} with its structure restricted along E(a → r). The pullback exists syntactically through ×_G, and uniqueness is componentwise. This is the Reynolds-arrow clause, as for residuals (§32's (B2), restated), and it holds syntactically, since it uses only limits and the two lifts.
- With these three clauses, Theorem R's induction goes through for this former as it does for residuals.

**Conditions, and what is false if they fail.**
1. *(nat) at sign − is true in C.* This is the reading that §6.2 asks for (owner: "Prove the whole kernel sound"). If (nat) is false semantically, it is false in Gl too, and canonicity is moot for that rule.
2. *Last structures exist in C* (§6.3's argument). Gl needs them in the slices C / G(U).
3. *The apex clause above* is part of the span translation. Owner: CCB, written here.

**No row is false.**

### 9.2 One pasting rule (`one-pasting-rule.md`)

**Composition of multimaps as a coherence.** f ∘ ⟪L, g, R⟫ becomes the operation case of the rule at dimension 1. Its span translation is that of the coherence rule:
- the vertex clause;
- the transition clause by the general rule over the cylinder context (`coh-beta-span-translation.md` §2);
- at invertible transitions, plain instances (§2.2).

So the (HR) squares of the slot former stop being an input. They are instances. The clash script already models composition as (coh-β) (`--coh-beta`), so §10's normalization is unchanged.

**What is new and needs a translation.** Only one thing, and it is not a new clause.

- **The cylinder of a planar tree context.** The transition clause contracts the cylinder T_r, T_{r′}, (e_x : x_r ≡ x_{r′}) to T. Its edges include **equivalences between objects that are inputs of multimaps**. The present chapter refuses these, and §5 of the note drops the ban.

  The span translation of tree coherences needs the drop. It also needs **contractibility, in the rule's sense of "Δ contracts to Γ₀", to cover planar contexts with such edges.** Then transport of a multimap along c : x ≡ y in an input is an instance of the general rule (A = (y ▸ z) over Γ₀ = (x, f : (x ▸ z)), with ρ(y) := x).

  If the ban stayed, transport in an input would need the old (CYL-ind) at slot heads (S102) or (HR) again, so the rule text should state this condition. It is not a failure: §5 already gives the reason it holds.
- **Total cells in inner gaps, and (eqv) in every gap.** A cell in gap g is a multimap with the input ⟦Θ⟧ at position g, by (shape). In Gl this is a glued multimap with that input, which Lemma L provides. Its span translation is the coherence clause again. The normal forms of §10 (N3 over Steiner(θ₁ ⊗ θ₂)) read the shape as an input in the word, so inner gaps add no clash beyond shifting the gap index under substitution in an earlier input.
- **The unit case (⊤ counts as no input).** G preserves ⊤, and C's unit is the point. So the unit of Gl is ⊤_Gl = (⊤, ⊤, iso), and (Φ, ⊤, Φ′ ▸ C) ≃ (Φ, Φ′ ▸ C) holds in Gl componentwise. A closed term of type (⊤ ▸ ⟦Θ⟧) is a point, and it is canonical.
- **Closed vertices, and c : X ≡ Y as an edge.** Gl interprets them componentwise. No new row.

- **Cells at several vertices (stated condition, after the reading by "Settle chapter 8's multimap judgment").** When several vertices carry shapes, τ_T is a cell whose shape is the Gray tensor ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θ_m⟧. Its factors stand together after g objects, in the order of the word.
  - *Condition:* Gl represents m adjacent shape inputs by their tensor in word order. That is, Lemma L's comparison holds for an m-fold tensor.
  - *It holds.* Lemma L gives Gl the multimap structure at every arity, so the m-ary comparison is part of it, and no bracketing is chosen. Equivalently, iterate the binary comparison and use its associativity coherence, which the multimap structure contains.
  - On the normal-form side, N3 reads Steiner(θ₁ ⊗ … ⊗ θ_m). Steiner's tensor is strictly associative, so the binary case iterates.
  - No row is false.

**Answer.** Beyond the present planar rows, nothing needs a new translation clause. One condition is needed: "contracts" must be defined for planar contexts with equivalences between objects as edges. **No row is false.**

### 9.3 Open

| Item | Owner |
|---|---|
| (nat) at sign − true in C (`rules-from-wanted-results.md` §6.2) | "Prove the whole kernel sound" |
| Apex clause for last structures with source parameters, read | a reader, with §§7–8 |
| "Contracts" for planar contexts with object equivalences, in the rule text | "Make the kernel uniform in CaTT style", "Settle chapter 8's multimap judgment" |

## 10. Canonicity for the five-clause first-or-last rule (`ad-hoc-primitives.md` §2.3), last structures as their own case (2026-12-23, CCB) [argued, unchecked]

*Asked by the coordinator. The rule has five clauses: (form), (lift), (unit), (nat), (nat-β), with (nat-β) stated at every structure. The review `reviews/one-pasting-rule-and-nat-soundness-2026-12-23.md` raised two points: N1, that determination holds at first structures only, and K2, that G must preserve last structures. Both are addressed here.*

### 10.1 Result

1. **The lemma "(nat-β) determines nat_c(h)" holds for last structures as well as first.** The objection N1 is about an earlier argument, which used the first structure of the signature of morphisms. The present proof does not use any first or last structure (§10.2).
2. **The circle case is closed completely,** at every h and not only at 1_σ.
3. **Higher spheres give a stray loop only if (nat-β) is read at cells of one dimension only.** It must be stated at every dimension (§10.3). With that reading, no stray loop is left, at first or last structures.
4. **K2 is false in general, and canonicity does not need it** (§10.4). Streams over a shape with two closed points are a counterexample. The glued last structure is not computed componentwise, but it exists. It is the last structure in a slice, as §9.1 already constructs it. K2 is needed only where some further rule mentions a particular last structure. The one such case is the core, and there it is K1.
5. **So canonicity holds with the five-clause rule, in both directions, at argument level.** No row is false.

### 10.2 Why determination does not depend on the direction

The proof in §2.3 ("Why (nat-β) is needed") works in the **coslice** under σ. Σ_σ has carrier B, with entries τ : Σ[B], h : A → B and the cells h_d. A and σ are in the context.
- (A, σ, 1_σ) is the initial object of Σ_σ-structures, because a morphism out of it is just h. This is Yoneda, and it holds whatever the direction of Σ.
- (nat) is applied to δ := nat′⁻¹ ; nat along g : (A, σ, 1_σ) → (B, τ, h).
  - δ is a cell between two copies of the same term S(h) ; c[τ]. So the end squares that (nat) adds are the same square nat_{S(h);c[τ]}(g) on both sides, and δ(h) is δ(1_σ) ; T(g) conjugated by it.
  - δ(1_σ) is trivial by (nat-β), applied to both formers. A conjugate of a trivial loop is trivial. This holds whichever former builds the square.
- No first structure of Σ_mor is used. That was the earlier version, which N1 reads, and N1 is right about that version: 1_υ is terminal among morphisms at a last structure.

**What the proof needs, and the rule has:**
- (nat) for every covariant signature, whether or not it has a first or last structure;
- in particular for Σ_σ, which has an entry h : A → X with A over Γ, and ≡-entries h_d. So it needs S105 (f), signatures with ≡-entries, as K1 does.

*Semantically* this is the statement that a natural transformation over Str_Σ is determined on each coslice σ/Str_Σ by its value at the initial object 1_σ. The review's remark, that sections are not determined by their value at a terminal object, concerns a different category.

### 10.3 Stray loops: the circle, higher spheres, last structures

**Circle.** Σ = (X, E : 1_X ≡ 1_X). The second reading nat′_c(h) := nat_c(h) moved along S(E_τ) ; c[τ] gives E_σ at h = 1_σ, the loop of the circle. (nat-β) at σ excludes it. By §10.2, every nat_c(h) is then determined. **Closed.**

**Higher spheres.** Σₙ = (X, E : an n-cell loop at 1_X, of type ≡), for n ≥ 2.
- A second reading can no longer change nat_c(h) for a map c, since E_τ is a loop on a loop. It changes nat_θ(h) for θ a cell of dimension n − 1 between maps: whisker the (n−1)-cell nat_θ(h) with E_τ.
- (nat-β) "one level up for cells" excludes this only if it is applied at dimension n − 1. So **(nat) and (nat-β) must be stated at every dimension of c**, and the proof of §10.2 runs at each dimension.
- Write-in: "one level up for cells" → "at cells of every dimension, each relative to its ends". With that reading, no stray loop is left.
- *Clarification (2026-12-23, after F1 of `kernel-combination-attack.md`).* "Every dimension" is about **the term c**: c may be a map, or a cell of any dimension and of either type (≡ or directed) between terms. **h stays a morphism of structures.** So the requirement is: (nat) and (nat-β) for terms c of every dimension along morphisms h, plus cells of type ≡ between morphisms of every dimension, which contraction handles.
  - For a directed cell θ : c ⇒ c′ between terms, nat_θ(h) compares θ[σ] ; T(h) with S(h) ; θ[τ]. Both are whiskerings of θ by maps, so no S(k) is formed and F1 does not arise.
  - **Directed cells k between morphisms are not needed anywhere in §10.** The stray loops (E and its higher analogues) have type ≡, and the determination lemma (§10.2) applies (nat) only along the morphism g of Σ_σ. So it is enough to state (nat) at directed k only where S and T act on them (every A to the left of X), as F1's repair (b) says.
  - F2 of the same note is answered by §10.2. In Σ_σ the source of δ is S(A), with A in the context, so S acts on g as the identity, and no restriction along S([σ]) occurs.

**Last structures.** Σ = (X, hd : X → A, tl : X → X, E : 1_X ≡ 1_X).
- Its last structure exists: the entry E is a map X ⊗ ⟦D¹⟧ → X, whose source is linear.
- The second reading is the same as for the circle, and (nat-β) excludes it. §10.2 holds for it as for any Σ.
- The same holds for Σₙ with hd and tl added. **No stray loop.**

**Other cells that the rule creates.** None of them is a stray loop:
- (unit), [σ] and their cells lie in the contractible object of Lemma U. Two candidates are joined there, and the join is a coherence at closed data.
- "Composites" and the coherence cell of (nat-β) are derived: the latter is T(1) ≡ 1 at a limit T, which uses earlier instances of (nat-β).

### 10.4 K2, and why canonicity does not need it

**K2 is false in general.** Let A = ⟦D¹⟧, which has two closed points, 0 and 1, and let Str_A be its stream object.
- G(Str_A) is made of closed terms, so it has countably many objects up to equivalence.
- The last structure of G(A) × – in C has G(A)^ℕ among its points, so uncountably many.
- So G(Str_A) → Str_C(G A) is not invertible.

The review's argument fails at "G is a right adjoint": G = E_D(⊤, –) is defined on the syntactic category, which has only finite limits, so G has no left adjoint there. The last structure of C is a limit of an infinite tower, and the syntax has no such limit.

**Canonicity needs only that Gl has last structures, and it has them without K2.** Let U_syn be the syntactic last structure. The glued last structure is (P, U_syn, x), where:
- P is the last C-structure **over G(U_syn)**: a C-structure on X_C, over the glued parameters, with a map X_C → G(U_syn) that is a morphism across a : A_C → G A_syn;
- P exists because those objects form a presentable category: colimits are computed on carriers, since the sources are linear (§6.3's argument, in the slice).

The clauses are interpreted as follows.
- (lift) is the pair (lift in the slice, [σ_syn]). (unit) and uniqueness hold componentwise in that sense.
- (nat) and (nat-β) are interpreted by Theorem R in Gl^J, where the same slice construction is done in Fun(J, C).
- A closed s : ⊤ → U has a glued point of P, so each finite observation has a semantic C-part and is canonical at free shapes (§9.1).

P is **not** componentwise: it is not U_C. Canonicity never reads a last structure's C-part directly, only that of free shapes.

**Where K2 is needed.** A rule other than the five clauses may speak of a particular last structure, as (gen) and (img) speak of the core. Its row in Gl then needs that structure to be componentwise, which is K2 at that structure.
- For the core this is K1 (`canonicity-descent-and-image.md` §2.2). It holds there for a reason that streams lack: Core(G S) and G(Core S) have the same points, the closed objects of S, and only their invertible cells are compared.
- If (img) and (gen) become derivable from the core as a last structure, K1 is no longer needed either.

### 10.5 Write-ins and owners

| Item | Owner |
|---|---|
| `ad-hoc-primitives.md` §2.3: "one level up for cells" → "at cells of every dimension" in (nat) and (nat-β) | "Make the kernel uniform in CaTT style" (the rule's text) |
| The review's N1 concerns the earlier proof. The present lemma's proof is direction-free (§10.2) | "Prove the whole kernel sound", to amend N1 |
| K2 is false (streams over ⟦D¹⟧), and it is not needed. The glued last structure is the last structure over G(U_syn) | "Prove the whole kernel sound", to amend K2 |
| A reading of §§9–10 | a reader other than CCB |

### 10.6 Targets that are not limits (2026-12-23, reading by "Review the conservativity reduction proof") [argued]

*Asked by the coordinator: does §10.4 cover last structures whose target is not a `lim`, such as T(X) = ⊤ ⊔ X, or the free semilattice on X?* **Yes.** §10.4 says the fibre over G(U_syn) is presentable because colimits are computed on carriers. That gives cocompleteness only. Presentability also needs the fibre to be accessible, and that needs the C-part of the glued target to be an accessible functor of the C-part of X. This is the one missing sentence, and it holds for every target the clauses can build:
- *The C-part of a glued former.* With the syntactic parts fixed, the C-part of a glued former is a finite limit or colimit of accessible functors of the C-parts. Colimits in the comma C ↓ G are componentwise, so ⊤ ⊔ X has C-part ⊤ ⊔ X_C. A limit has C-part the limit followed by a pullback along G. The internal hom has C-part [A_C, X_C] ×_{[A_C, G X_s]} G[A, X]_s. Core and Img have componentwise C-parts by K1.
- *Nested μ and ν.* At a parameter P, μ is reached by a chain of length κ when the body is κ-accessible, so P ↦ μ is accessible. For ν, let π be the projection from pairs (P, structure on X over P) to P. A structure over P pushes forward along P → P′, because the targets are covariant. So π has a right adjoint R(P) = (P, ν(P)). Both categories are presentable, so R is accessible, and so is ν = carrier ∘ R.
- *So by induction on T,* the target's C-part is accessible. The fibre is an inserter of the linear S and the accessible T over the presentable C/G(U_syn), so it is accessible and cocomplete. Hence it is presentable, and its terminal object P exists. (lift) composes a glued structure's morphism to G(V_syn) with G of the syntactic lift. That uses only the functoriality of T, so it holds at any target.
- The same argument works in Fun(J, C) for Theorem R (`theorem-r-proof.md` §4.1, the lemma on last structures).

**Result.** The item "last structures with non-lim targets in Gl" is closed at argument level. Nothing in it used a limit target. In particular my earlier caveat, that existence in Gl came from the tower and needed T to preserve ω^op-limits, was wrong: the tower is not used. ⊤ ⊔ X gives the conatural numbers, and the free semilattice gives finitely branching trees; both are covered.

## 11. The rows still open: (DESC-tr), the cone shape (F), the general descent row, (full); and decidability's repairs (2026-12-23, CCB) [argued, unchecked]

*Asked by the coordinator. These are the open rows of §5.4 item 4, with the full image and (full), plus a check that the finite indexes and displayed data of `decidability-new-kernel.md` change nothing.*

### 11.1 Result

**All four rows hold, and none adds a new input. No row is false.**
- (full) is the only one that needs K1, and it needs nothing else.
- Decidability's repairs P1–P6 and the displayed levels change no canonicity row.

### 11.2 The general descent row: (DESC) of `descent-and-what-it-gives.md` §1

**The rule.** One gluing operation along a cell c of type T ∈ {→, ≡}, with:
- level 0, glue;
- levels k ≥ 1 for **any** two fibrations F, F′ : Fib(S), with the cell σ : h_C ∘ tr_c(F) ≡ tr_c(F′) ∘ h_B of type ≡;
- both variances, Fib and Fib⁻.

`canonicity-descent-and-image.md` §1 treats (DESC-po) and (DESC-lax), which are the cases T = ≡ and T = →. What is new is "any two fibrations" and the cartesian variance.

- **Any two fibrations.** A glued fibration over a glued S is componentwise (§1.1 there), whether or not it was produced by glue. So a level-k datum between glued F and F′ is interpreted the same way:
  - the semantic level k in C, at the semantic components;
  - the syntactic level-k term;
  - a structure cell given by level k + 1 in C. It glues the cells of the pieces h_B, h_C and σ, which are invertible, since glued maps carry invertible cells.

  Condition D1 is met: σ has type ≡ at both T, so only pseudo maps are glued. At T = → the transports are arbitrary maps, but σ is still ≡.
- **The cartesian variance (corrected after Q1 of `reviews/canonicity-first-last-structures-check-2026-12-23.md`).** The componentwise argument of `canonicity-descent-and-image.md` §1.1 runs verbatim for Fib⁻, with X ↓ p in place of p ↓ X. It needs only that G preserves the lax cotensor in that orientation, which is D2 in its second form. No duality of Gl is used. The syntax is not known to be self-dual: D reverses 1-cells, so it would exchange first and last structures.
- **Span translation.** Each level is an operation symbol with a fixed finite arity, and k is displayed. So §1.2 there applies at each k: the transition cell is one coherence instance.

**Verdict: stays, componentwise.** The conditions are D1 (met, §5.3), D2 and D3.

### 11.3 (DESC-tr)

*2026-12-23: (DESC-tr) is now Theorem 4 of `wanted-rows-second-batch.md` §5.1 (checked), in the new kernel, from descent and first structures through `directed-classifier.md`. So there is nothing to port. The table below is about the older derivation.*

(DESC-tr) is a lemma (`archive/truncation-descent-derivation.md`, checked). Its derivation uses:
- finite descent over groupoid bases;
- INIT with one sort over ℕ;
- finite limits;
- the relative filler of `trunc n`;
- the core rules (CORE-uni), (CORE-cons), (CORE-grpd);
- (GRPD-intro-rel), (O-colim), and fibrewise homs over ℕ.

So in the new kernel it is a **derived term, and adds no row**, once its derivation is restated without labels. Each ingredient is a row above:

| Used in the derivation | In the new kernel | Its row |
|---|---|---|
| DESC at μ = all over groupoid bases | (DESC) at T = ≡, composed over the finite colimits it builds | §11.2 |
| INIT over ℕ, sources with cotensors X^S_ℕ | first structure, covariant sources | R7, §10 |
| the cell r marked `inv` | an entry r of type ≡ (S105 (f)) | as K1 |
| (CORE-uni), (CORE-cons), (CORE-grpd) | derived from the core as a last structure (`canonicity-descent-and-image.md` §2, FI §1) | R6b, K1 |
| relative filler of `trunc n`, (GRPD-intro-rel) | displayed data (decidability P4) | §11.6 |

**Verdict: goes as a row.** It is derived, so its glued value is the value of its derivation.
- The port of the derivation from marks to data is not needed, unless the reading of `directed-classifier.md` or of Theorem 4 finds a gap. Owner then: "Verify the repaired inner interchange proof".
- The port does not touch canonicity, unless some step there turns out to need a mark that has no datum. None of the steps does: r's mark is a ≡-entry, and the `trunc n` filler is a datum.

### 11.4 The cone shape (F): entries with source W ×_G A over a groupoid G

This is a linear source in §2.3's grammar (S ×_G K over a groupoid G).
- **Span translation:** §8. S acts on maps of apexes by pullback functoriality, and the transitions are β and u(θ) cells. That they are ≡-cells relies on (B2).
- **The row in Gl.** The limit with such an entry is a last structure with a linear source. G need not preserve it: this is a dependent product over G, and global sections do not preserve exponentials, for the same reason as K2 (§10.4). So it is not componentwise. Its glued value is the last structure over G(U_syn) (§10.4), which exists by presentability, with W ×_G A computed componentwise because G preserves pullbacks. The `grpd_1` datum of G is displayed (P3) and componentwise.
- **The varying tests of FI §4** (loci over Core(L) with shape (F)) are limits of this shape, so they have glued values. (img) and (gen) do not need them to be componentwise: their rows rest on K1 at the walking invertible disks J_k only (`canonicity-descent-and-image.md` §2.2).

**Verdict: holds, not componentwise, and no new input.**

### 11.5 The full image with (full) (`decidability-new-kernel.md` §5)

(full) is two operation symbols, Inv(k) → Inv(h) and back, with a fixed arity. Each entry has a componentwise row in Gl:
- p, g, k, and the cell Core(p) ∘ k ≡ ⟨g⟩: maps and a ≡-cell;
- Inv(c_p) and Inv(G → G ×_{Core L} G): c_p is a fixed limit term, and the diagonal involves Core, which is componentwise by **K1**;
- Img(g): a first structure, so componentwise;
- h := rec at the model built from p, k and Inv(c_p): a rec;
- the `grpd_1` datum of G, displayed by P6.

**The operation in Gl** has:
- a semantic component: (full) in C;
- a syntactic component: the (full) term;
- a structure cell. Both results have type Inv(–), so the cell is determined by O8 (`canonicity-descent-and-image.md` Lemma 2.1, through (eqv) with two inverses). Nothing has to be chosen.

The span translation is a coherence instance at invertible transitions (fixed arity, §1.2 there). (img) and (gen) are (full) at fixed arguments, so their rows are instances.

**Verdict: holds, given K1.** This is the row R6b, now with (full) in place of the separate (img) and (gen).

### 11.6 Decidability's finite indexes and displayed data change nothing

Each repair of `decidability-new-kernel.md` §8 turns a premise the checker would have to find into an argument of the term. For canonicity:
- **A displayed argument is a term of a type that already has a row.** So the rule's interpretation in Gl is the same, with the argument's glued value passed along. No row changes.
- **Different displayed choices give different closed terms of the same type.** Examples are two contraction lists for one pattern (P1), or two `grpd_1` data (P3, P6). Canonicity is a statement up to ≡, and both terms have glued values, so nothing is affected. Where the choices lie in a contractible space, such as contraction lists, the two terms are also joined by a coherence. Where they need not, such as two `grpd_1` data for one object, the terms may differ, and the theorem never claims otherwise.
- **P1's order condition** (Γ₀ ⊢ in the inherited order) accepts fewer terms. Canonicity's witnesses must still be formable:
  - The CaTT terms v of parts 2–3 are plain coherences over pasting contexts, which P1 does not affect.
  - Lemma 1 (paths are terms) uses the general form only at contractions that the elaborator writes, and it can choose an order that works.

  So no witness is lost.
- **P2 with (nat).** The naturality cell inside a morphism type is an instance of (nat). It has a glued value by §10.
- **Levels k displayed, one symbol per k** (finite indexes). Each row is per symbol, and §11.2 is uniform in k. A finite index adds nothing.

**Verdict: no change.**

### 11.7 Table updates

| Row | New verdict |
|---|---|
| R8 descent | stays, componentwise, for the one (DESC) rule: levels for any two fibrations and both variances (§11.2) |
| R11 (DESC-tr) | goes as a row (derived). Its derivation must be ported from marks to data (§11.3) |
| (F) | holds, not componentwise, through the last-structure row (§11.4) |
| R6b | (full), given K1 (§11.5) |
| decidability P1–P6 | no change (§11.6) |

**What canonicity for the new kernel rests on now:**
- K1, read in §5.3;
- S105 (f), signatures with ≡-entries;
- the gluing over the inductive C;
- (B2);
- a reading of §§9–11.

### 11.8 Open

| Item | Owner |
|---|---|
| ~~Port of the (DESC-tr) derivation from marks to data~~ replaced by `wanted-rows-second-batch.md` §5.1 | reading: "Review the checker's new features" |
| A reading of §11 | a reader other than CCB |

## 12. Last structures whose targets are not `lim`, in the gluing (2026-12-23, CCB) [read and argued]

*This is a reading of the end of `ad-hoc-primitives.md` §2.3, check item 4 ("Targets that are not `lim`"). It was the one unread part of the first-or-last rule.*

**Verdict: it holds.** The construction of §§9.1 and 10.4 works for every covariant target, not only `lim` ones.
- *Example.* The conaturals: X with pred : X → ⊤ ⊔ X.
- *Why.* The gluing never uses the tower. It needs only a comparison T_C(G X) → G(T X) **in this direction**, and that comparison exists for every covariant expression T.

**The comparison, clause by clause.** Each clause gives a canonical map T_C(G X) → G(T X), natural in X:
- *a limit:* G preserves limits, so the map is an equivalence;
- *a colimit, such as ⊔:* colim G(T_i X) → G(colim T_i X), from the universal property of the colimit in C applied to G of the injections. It always exists, and is not invertible: G(⊤ ⊔ ⊤) has more than the two closed points, until canonicity is proved;
- *a linear expression* (⊗, ×, ×_G, |–|): Lemma L's lax comparison, G preserving the limits, or rec out of |G X|;
- *nesting:* compose the maps.

The note says the comparison exists "for initial models by initiality". That is the colimit case. The direction is the one the glued structure needs.

**The glued target.** T_Gl(X) := (T_C(X_C), T(X_syn), T_C(x) ; comparison). This is T computed in Gl, because colimits in the comma C ↓ G are componentwise, and limits are componentwise since G preserves them. A glued structure is σ_C, σ_syn and an invertible compatibility cell through T_Gl.

**The glued last structure** is (P, U_syn, x), with P the last C-structure over G(U_syn) (§10.4). It exists when that category of structures is presentable, and it is:
- colimits are computed on carriers, since the sources are linear and the slice computes colimits in C;
- T_C is accessible, since it is built from finite limits, colimits and linear expressions.

So by the review's simplification, the terminal object exists. Terminality is checked as in the review's §2.

**Observations.** Let s : ⊤ → coℕ be a closed conatural. Its glued value is a point of P, so pred ∘ s has a C-part in ⊤ ⊔ P. That C-part is one of the two summands, and through the comparison it lies over G(inl) or G(inr) of a syntactic term.
- So the theorem's reading gives, at each step, a decision "zero or successor", which is canonical. ⊤ ⊔ ⊤ is not a free shape, so the theorem of §0.2 does not claim this, but the same read-off gives it.
- Finite observations into free shapes are canonical, as in §9.1.

**What it does not give.** There is no claim that a closed conatural is ≡ to a numeral or to ∞. Canonicity speaks of finite observations only.

**Close.** The item in `ad-hoc-primitives.md` §2.3 check item 4 for targets that are not `lim` is read, and it holds, with the comparison in the lax direction as above. §10.6 ("Review the conservativity reduction proof", PR 3107) reaches the same conclusion independently. It adds the step for nested last structures: P ↦ ν(P) is accessible, as the carrier of a right adjoint between presentable categories, so T_C stays accessible.

## 13. (cells) in the gluing: a map is an equivalence if it is one on cells of every dimension (2026-12-23, CCB) [argued, unchecked]

*This is a candidate row, from set B of `one-comparison-principle.md`:*
```
(cells)   X, Y : ⋆,   f : X → Y,   e : Inv( Core[D, f] : Core[D, X] → Core[D, Y] )   ⟹   Inv(f)
```
*D is the family of disks over ℕ, a first structure. [D, X] is a last structure with an entry of shape (F).*

**Verdict: (cells) holds in Gl, and it uses no canonicity on the way.** It needs:
- K1;
- (cells) in the inductive C;
- the fibre theorem for D, D_n ≃ the disk, in each component;
- the universal property of the syntactic disk.

**Proof.** Take glued f : X → Y and a glued premise e.
1. *Inv in Gl is componentwise.* A map of the comma C ↓ G is invertible iff both of its components are. The structure cell is then determined, since Inv is a property (O8). So it is enough to have Inv(f_syn) and Inv(f_C).
2. *The syntactic part:* (cells) in the syntax, applied to e_syn.
3. *The C-part of the premise.*
   - Glued ℕ is a first structure, so it is componentwise. Its C-part ℕ_C is the semantic ℕ of the inductive C, the standard numerals, mapped to G(ℕ_syn) by n ↦ the numeral n.
   - Core is componentwise by K1.
   - So e_C is an equivalence over ℕ_C between the C-parts of [D, X] and [D, Y]. **It therefore speaks about every n ∈ ℕ, and each such n is the value of a syntactic numeral.** That was the point to watch, and it holds because the premise is used through its C-part, which ranges over ℕ_C. No closed syntactic term of ℕ has to be read.
4. *The C-part of [D, X], fibre by fibre.* [D, X] is not componentwise (§11.4). By its universal property at W = ⊤ over n, its C-fibre at n is the space of **glued n-cells** Hom_Gl(D_n, X). That is a triple:
   - u : D_{n,C} → X_C;
   - v : D_{n,syn} → X_syn closed;
   - a cell x ∘ u ≃ G(v) ∘ e_n, where e_n is the structure map of glued D_n.

   So it is the pullback Hom_C(D_{n,C}, X_C) ×_{H} K, with:
   - K := closed maps D_{n,syn} → X_syn;
   - H := Hom_C(D_{n,C}, G X_syn), the n-cells of G X_syn;
   - K → H given by v ↦ G(v) ∘ e_n.
5. *K → H is an equivalence, without canonicity.* D_{n,C} is the free ω-category on one n-cell, so H is the n-cells of G(X_syn), that is, closed n-cells of X_syn. e_n sends the top cell to the generic syntactic cell, so v ↦ G(v) ∘ e_n is v ↦ (v at the generic cell). The universal property of the syntactic disk (the fibre theorem for D, with (shape)) makes this an equivalence. **This step does not ask that e_n be an equivalence,** which would be canonicity at the disk and would make the argument circular.
6. So Hom_Gl(D_n, X) ≃ Hom_C(D_{n,C}, X_C), naturally in X. Then e_C says that f_C is an equivalence on cores of semantic n-cells, for every n ∈ ℕ.
7. *(cells) in C* gives Inv(f_C). The inductive C satisfies it (`one-comparison-principle.md` §4). ∎

**Span translation.** (cells) has a fixed arity and an Inv-typed result. So its transition cell is a coherence instance at invertible transitions (§1.2 of `canonicity-descent-and-image.md`), and it is determined by O8.

**What it adds to the inputs.** Only (cells) in the inductive C. K1 is used as for (img) and (gen). If set B is adopted, the (full) row of §11.5 becomes rows for (img) and (cells), and (gen) is a theorem (Proposition 1 there), so it adds no row.

**Nothing is false.** The step that could have failed is step 5. If the glued premise had said something only about glued cells whose syntactic part is a numeral instance, and missed some semantic cells, (cells) would fail in Gl. It does not, because every semantic n-cell of X_C lies over some closed syntactic n-cell through x, and K → H is an equivalence.

### 13.1 The final form, with Cell(X) (`ad-hoc-primitives.md` §2.4)

The rule is (cells) : f : X → Y, Inv(Cell(f)) ⟹ Inv(f), with Cell(X) := last (W; q : |W| → ℕ, e : |W| ×_ℕ D → X), the groupoid of all cells.

**Cell(X) is a last structure, so the glued one is not componentwise. That does not get in the way.**
- *The glued Cell(X).* It is (P_X, Cell(X_syn), x), with P_X the last C-structure over G(Cell(X_syn)), across the glued parameters ℕ, D and X (§§10.4, 12). Its structure map P_X → G(Cell(X_syn)) need not be invertible. G(Cell(X_syn)) is countable, while the semantic cells of X_C need not be.
- *P_X is nevertheless the semantic Cell(X_C).* A point of P_X is a semantic n ∈ ℕ_C and a semantic n-cell u of X_C, together with a closed point p of Cell(X_syn) lying over them.
  - By Cell's own universal property at W = ⊤ (|⊤| = ⊤), closed points of Cell(X_syn) are pairs: a closed term m : ℕ, and a closed map D_m → X_syn. This is the syntactic (lift) with Lemma U, and no canonicity is used.
  - So over a given (n, u) the choices of p form a singleton: m := the numeral n, and the cell is x ∘ u read as a closed n-cell, as in step 5 of §13.
  - Hence the forgetful map P_X → Cell_C(X_C) is an equivalence.
- *The premise.* The C-part of Inv(Cell(f)) is then an equivalence Cell_C(X_C) → Cell_C(Y_C), the semantic groupoid of all cells. (cells) in C gives Inv(f_C), and the syntactic part gives Inv(f_syn). Inv in Gl is componentwise, and its cell is determined by O8. ∎

**So the row holds for the final form.** It uses no grading by numerals: ℕ_C enters only as the C-part of q, and every semantic n is the value of the numeral n.

**(img) in the final form** is the R6b row: Img(g) is a first structure and componentwise, the core is componentwise by K1, and the result has Inv type. Unchanged.

**(gen) and (full)** become theorems, so they add no row.

## 14. Lemma P_𝒞 for the coherence rule: what is left after §4 (2026-12-23, CCB) [argued, unchecked]

*This is the last item that CCB owns in §0.5: the rows of §2.3 marked "CCB" (§10.9 with the conjugate, and Q2). §4 ("Prove the whole kernel sound", read in §5) already gives the open-term recursion in the new kernel. This section checks what §4 leaves open.*

**Result: nothing beyond §4 needs a new clause.** The two CCB rows are covered by §4's general coh case, and the formers of 𝒞 that change get the old clauses under new names.

**§10.9: transport whose motive contains a cut, ev, Λ or a leg.** In the new kernel this transport is a general coherence T = coh_{Δ,A}[σ], with Δ ⊇ (x, y, c : x ≡ y). Its motive A contains non-coherence terms. These enter **through ρ**: A[κ] = A₀[ρ] with A₀ over a pattern Θ, so the cut, ev, Λ and leg subterms of A[κ] are values of ρ at pattern variables.
- §4's pattern square is computed by the plain coh case, in the environment that gives each pattern variable the cylinder of its ρ-value. Those cylinders are computed by the recursion's own clauses for cut, ev, Λ and legs (§10.13, with L1's ev dispatch).
- The conjugate by p(u) ≡ p(y) of Lemma OTS is **§4's leg**, T ≡ T_pat conjugated by σ(c) at the contracted entries. No separate conjugation lemma is needed.
- L1 holds by §4's argument: the leg is chosen relative to the legs of A's ends, and A[κ] = A₀[ρ] literally.
- **Row update:** "§10.9 mostly goes; the cut/ev/Λ/leg motives stay as Lemma OTS with the conjugate" becomes **goes, covered by §4's general coh case**.

**Q2: comp as an atom.** §4 already states that at σ(c) = refl the leg is (coh-β), or under R a refl instance. **Row update:** done by §4.

**The formers of 𝒞 that change, and their clauses.**

| Former in today's 𝒞 | In the new kernel | Clause |
|---|---|---|
| f ∘ ⟪L, g, R⟫, (SLOT-coh) heads | coherences over planar trees (one pasting rule) | the plain or general coh case; cells at several vertices through Lemma L's m-ary comparison (§9.2) |
| BREP's Λ c, π_σ, β, cone, u(θ) | form (a): unchanged. Form (b): Λ c := c[υ] is a substitution; π_σ := [σ] is a lift; β is nat_c([σ]); u(θ) is derived from (nat) and (unit) (Lemma U) | form (b): a substitution adds no clause. [σ] gets the old leg clause. nat_c(h) gets the old β clause: it is a step cell of type ≡, used as a step and computed only as an atom, like §4's leg |
| `data`, (DES) | (eqv) with two inverses | §4: the leg is the derived η, and O8 |
| ind, comp, (CYL-ind), c⁻¹, path, path°, \|q\| | coherence instances | §4 |

*Why nat as a step cell is safe.* nat_c(h) is an instance of one rule whose type is fixed by c and h, and it is determined (§10.2). As an atom in another term, its square is that of a ≡-cell between the cylinders of its ends. That is the clause the old β cells had (N1–N7), and the normal forms by output object are unchanged.

**The clash script.** Under form (b) the step rules are renamed (β ↦ nat at [σ], Λ ↦ substitution at υ). The overlaps are the same, because [σ] and nat have the arities of π and β. So the 0-open run of `--coh-beta --assoc` stands. A rerun with the renamed rules would confirm this mechanically, but it is not needed for the argument.

**Termination.** Unchanged from §4. Form (b) adds no recursive call: [σ] recurses on σ, and nat_c(h) recurses on c and h, all of which are displayed subterms.

**What is left.** A reading of §14 together with §4 as one restatement. Lemma P_𝒞 for the new kernel is then the S104 lemma with these rows.

## 15. Descent for maps in its finite form (2026-12-23, CCB) [argued, unchecked]

*The rule now has two finite operations in place of the levels k ≥ 1:*
```
(DESC-po, maps)    Inv( Fib(F, F′)  →  Fib(F_B, F′_B) ×_{Map_A(j*E_B, k*E′_C)} Fib(F_C, F′_C) )          over B ⊔_A C
(DESC-lax, maps)   Inv( Fib(F, F′)  →  { (h₀, h₁, σ) : σ : h₁ ∘ tr(F) ≡ tr(F′) ∘ h₀ in Map_S } )          over the Gray cylinder
```
*Fib(F, F′) := ∀(m : (W, E ▸ E′), s, c′, r), with the parameter on the left (D1-a) and Inv as ≡-entries (D1-b). Map_A is the same cone without the Inv entries. This replaces the levels part of §11.2.*

**Verdict: the rows get shorter and hold.** Each operation is one comparison, and its result has Inv type. In Gl:
- an Inv-typed operation holds iff the comparison is invertible on each component;
- its structure cell is determined by O8.

What has to be said is how the map objects are glued, since they are last structures.

**The glued map objects.** Fib(F, F′) and Map_A(G, G′) are last structures whose source W ⊗ E is linear, with W on the left. By §10.4 the glued value is (H, Fib_syn(F, F′), w), where H is the last C-structure over G(Fib_syn(F, F′)). Here it has an explicit form, because C is closed for the Gray tensor on the left (D1-a). That makes the semantic hom H_C(F_C, F′_C) a right adjoint construction. Then
```
H  =  H_C(F_C, F′_C)  ×_{H_C(F_C, φ′* G F′_syn)}  G(Fib_syn(F_syn, F′_syn)).
```
- φ′* G F′_syn is a semantic fibration over the semantic base. G preserves fibrations given as finite data, and base change is used.
- A closed syntactic m gives G(m), and precomposition with the structure map of F gives its image in the middle.
- *Terminality.* A C-structure (W_C, m_C) over G(Fib_syn), with compatibility, maps into the first factor by currying m_C and into the third by w. The pullback square is the compatibility.
- So the map object is **not componentwise**: H ≠ H_C(F_C, F′_C) in general. It has three semantic parts: the semantic hom, the mixed hom into φ′* G F′_syn, and G of the syntactic hom.

**The comparison in Gl is invertible.** The target of each comparison is a limit in Gl (a pullback, or a limit of maps with a ≡-cell), so it is computed componentwise from glued map objects. The comparison is then a map between diagrams of pullbacks of the form above, componentwise in the three parts:
1. *Semantic homs:* (DESC-·, maps) in C, for the pair (F_C, F′_C).
2. *Mixed homs:* (DESC-·, maps) in C, for the pair (F_C, φ′* G F′_syn). The restrictions of φ′* G F′_syn to the pieces are φ_B′* G(ι_B* F′_syn), up to G of the syntactic restriction maps. The glued structure supplies those maps, and they are invertible.
3. *G of syntactic homs:* G applied to the syntactic operation, which is invertible.

Limits commute with limits, and a map of pullback diagrams that is invertible in each part is invertible. So the C-part of the comparison is invertible. Its syntactic part is the rule. ∎

**The (DESC-lax, maps) target** uses Map_S, all maps over S, for σ (review §5). Map_S is the same kind of last structure without the Inv entries, so it is glued by the same formula, and the argument is the same.

**What changed in the inputs.**
- The levels k ≥ 1 and the old condition D1 ("level 1 glues pseudo maps") are replaced by: (DESC-·, maps) in C, at the semantic pairs and the mixed pairs. σ is still of type ≡, so only pseudo squares occur. The old D1 is now part of the operation's statement.
- D1-a is used twice: for the semantic hom H_C to be the right adjoint construction, and for V_W of the review. D1-b makes Fib(F, F′) a sub-object of Map_A, so its glued value is the sub-object of the glued Map_A cut out by the Inv entries, each glued componentwise.
- *Both variances* run directly with X ↓ p, as in §11.2 after Q1.
- *Span translation:* each operation has a fixed arity and an Inv-typed result, so its transition cell is a coherence instance (`canonicity-descent-and-image.md` §1.2).
- *Level 0 (glue)* is unchanged: `canonicity-descent-and-image.md` §1.1. Its structure map ψ_glue used level 1 in C to glue the pieces. It now uses (DESC-po, maps) in C at W = ⊤, which is level 1.

**No row is false.** The point to watch was that the map objects are last structures, so that Inv in Gl could depend on a non-componentwise part. It does not. Every one of H's three parts is compared by an instance of the same operation, in C or in the syntax.

### 14.1 Repair P-a: (unit) and (nat-β) in the clash list (2026-12-23)

*From the reading in `reviews/canonicity-first-last-structures-check-2026-12-23.md` §4c. The §14 table lacked (unit) and (nat-β), which have no old counterpart. They take the clause for β-atoms. But "same overlaps" is no longer just a renaming, so the script was rerun with them added.*

**The rules added** (`scripts/lemma-p/critical_pairs.py --first-last`):

| Rule | Meaning |
|---|---|
| fl-beta: post([σ], c[υ]) → c[σ] | β: nat at [σ], the β-atom |
| fl-unit: [υ] → 1 | (unit) |
| post-id, post-comp | whiskering by a morphism is functorial |
| nat-beta: nat_c(1) → 1 | (nat-β) |
| nat-comp, nat-inv | "Composites" of `ad-hoc-primitives.md` §2.3, and the inverse case |
| post-cancel-l/r | whiskering respects inverses. This is a coherence, and the completion the inverse laws need |
| fl-beta-inv: post([σ]⁻¹, c[σ]) → c[υ] | β read backwards along an invertible lift. It is a derived completion (fl-beta, then post-cancel-r) |

Whiskering by a morphism is a separate symbol `post`. It is not the vertical composite `comp` of cells. A first run that conflated the two produced spurious overlaps with the functoriality rules for cells.

**Result.**

| Run | Rules | Pairs | Join | Interchange | Open |
|---|---|---|---|---|---|
| `--coh-beta --assoc --first-last` | 68 | 267 | 255 | 12 | **0** |
| `--coh-beta --assoc` (unchanged) | 58 | 229 | 217 | 12 | 0 |
| `--assoc`, base (unchanged) | — | — | — | — | 4, 4 (the §10.9 transport pairs) |

The output is `scripts/lemma-p/critical_pairs.coh-beta.assoc.first-last.out`.

**What the run found.** Two completions were needed:
- post-cancel-l/r, the analogue of des-l2/des-r2;
- fl-beta-inv.

Both are derived, a coherence and a composite of two steps. So no new rule enters the kernel, and §14's clause list gets these steps. The new overlaps are all joined:
- (nat-β) and nat-comp against the units, associativity and the inverse laws;
- (unit) against β, through post-id.

The script's limits (`syn-pair-algebraic-gluing.md` §10.10) still apply: it is first-order, and it does not model the types.

## 16. Core as the last groupoid over Y: K1 is no longer an input (2026-12-23, CCB) [argued, unchecked]

*This checks the candidate of `what-could-still-go.md` §§1.2–1.3 (PR 3172):*
```
Core(Y) := ∀( e : X → Y;  Inv(ev₁) on the carrier )
```
*a last structure whose groupoid datum sits on the carrier, with |W| no longer a source. K1 was "G(Core S) → Core(G S) is invertible", and it was needed so that the glued core is componentwise.*

**Verdict: K1 is no longer an input.** The core's own row, and every row that used K1, hold with less: the map G(Core S) → Core(G S) only has to be **monic**, and that is derived. No row breaks.

**The glued core.** Core is a last structure, so its glued value is (P, Core(Y_syn), x) with P the last C-groupoid over G(Core(Y_syn)), across y : Y_C → G(Y_syn) (§10.4). The parameter Y occurs covariantly, in a target, so the review's explicit form applies:
```
P  =  Core_C(Y_C)  ×_{Core_C(G Y_syn)}  G(Core(Y_syn)).
```
- The map G(Core Y_syn) → Core_C(G Y_syn) exists, because G(Core Y_syn) is a groupoid in C. Inv(ev₁) is a finite datum of ≡-entries, and G preserves it. A map from a groupoid factors through the core.
- P is a groupoid, being a limit of groupoids. A C-groupoid over G(Core Y_syn) maps into it by the two factorisations, and uniqueness holds in each factor.
- The category is presentable, since groupoids are reflective in Cat_ω and closed under colimits. So P is also the slice-last object of §10.4.

**P is not Core_C(Y_C) in general.** That would be K1. It is not needed, because canonicity reads the core only through rules, and those rules need only the following.

**The one fact used: G(Core S) → Core_C(G S) is monic.**
- ι : Core(S) → S is monic in the syntax: Inv of its diagonal is derived, from (eqv).
- G preserves limits and ≡, so G(ι) is monic.
- G(ι) factors through the monic Core_C(G S) → G S, so the first factor is monic.

Hence P → Core_C(Y_C) is monic, being the pullback of a monic map.

**The rows that used K1.**
- **(img)**, with Inv(G → Core(Img(g))). The C-part asks that G_C → P be invertible, with P = Core_C(Img_C) ×_{Core_C(G Img_syn)} G(Core(Img_syn)).
  - The composite G_C → P → Core_C(Img_C) is (img) in C, so it is invertible.
  - Then P → Core_C(Img_C) is monic and has a section, so it is invertible, and by two-out-of-three G_C → P is invertible too.
  - The syntactic part is the rule, and the cell is determined by O8.

  **So (img) holds in Gl without K1.**
- **(cells)** in the form with Cell(X) (§13.1) never used K1: Cell's universal property at ⊤ gives P_X ≃ Cell_C(X_C) directly.
- **(gen) and (full)** are theorems in set B, so they have no row.
- **§8**, the core as a limit with source |W|, goes: |W| is no longer a source. Its replacement is the core's row above, which is a last structure with a covariant parameter.
- **Gl^J and the span translation.** The core is a last structure, so §9.1's vertex and transition clauses apply, with Y in a target. There is no source parameter, so no apex clause is needed. The (B2) remark of §5.4 stays: factor(c) at a transition needs c's transition to be a ≡-cell.

**What changes in the inputs of §0.**
- K1 is replaced by the monicity above, which is derived.
- S105 (f), signatures with ≡-entries, is still used, for Inv(ev₁) on the carrier, but now as an entry and not as the walking disks J_k of K1's argument.
- *The inductive C.* §1 records that K1 needed the gluing over the inductive model. With K1 gone, nothing in §0's table forces that choice. Whether the gluing also works over the coinductive model D has not been checked. (cells) holds in both models (`one-comparison-principle.md` §4).

**No row is false.** The step that could have failed is (img). Its C-part compares G_C with a pullback that contains the syntactic core. It holds because a monic map with a section is invertible, and monicity is preserved by G.

## 17. (lift) and (unit) at cells of cones (`cells-of-structures.md` §5, with the correction of `fibrations-from-cells.md` §1) (2026-12-23, "Settle what the surface may identify") [argued, read once]

> **Read 2026-12-23** by "Find unbiased rules for the kernel" (`reviews/canonicity-cells-of-cones-check-2026-12-23.md`): correct, with six points, written in below. The rule on the sheet is now the third version (`cells-of-structures.md` §5): an arrow [κ, m] into U = ∀(Δ₀, r), for one cell entry r with source X. The text below was written for the second version, and the row covers the third as a case. Only k = 1 is needed, so item 1 of §17.2 is not used for the row.

*Asked by the coordinator. The rule, in its second version: for a k-cell of cones c on W, a lift [c] with υ ∘ [c] ≡ c, and [υ ∘ f] ≡ f for a k-cell f between maps W → U. The definition of a k-cell of cones is the corrected one: at an entry whose linear source is X (alone, or in a list (L, X, R)), the component is a cell of the type of e ⊗ κ. At an entry with source N ×_P X it is the value at the apex (W, ⟦Dᵏ⟧).*

### 17.1 Result

**No row is false, and only one new input appears: the Gray tensor of two globes in C is free on its polygraph.** The proof has two parts, the row in Gl (§17.2–17.3) and the clauses of Lemma P_𝒞 with the clash script (§17.4).

### 17.2 Reduction to one comparison per dimension

1. *k = 1 is enough.* By `reviews/cells-of-structures-design-check-2026-12-23.md` §1.2, the rule at k = 1, for entries of every dimension j, gives it at every k. That argument uses only pushouts, the fact that I ⊗ – and – ⊗ ⟦Dʲ⟧ preserve them, and the coherence rule. All of these have rows in Gl (§0.3).
2. *From the rule to disks and back.* By §1.1 of the same review, and given the other rules, the rule at (1, j) is equivalent to the statement that the comparison
   ```
   c_j : ⟦D¹ ⊗ Dʲ⟧ → I ⊗ ⟦Dʲ⟧
   ```
   is invertible. Here ⟦D¹ ⊗ Dʲ⟧ is the first structure on the generators of the Gray polygraph, and c_j is built from the interchange coherence in I ⊗ ⟦Dʲ⟧.
   - The direction "comparison ⟹ rule" uses (shape), the present (lift) at the apex (W, ⟦D¹⟧), and the fact that W ⊗ – preserves the pushout that attaches the top cell of ⟦D¹ ⊗ Dʲ⟧. Each of these holds in Gl.
   - The direction is used entry by entry. At an entry with source N ×_P X the corrected component is the value at the apex. That case is the present (lift), which already has its row, so nothing more is needed there.
   - *Order.* The induction is on j: c_i for i < j identifies the boundary. Neither (nat) for the new arrows nor descent is used (review §1).
   - *κ and r both before the carrier.* This case needs the mirrored comparison ⟦Dʲ ⊗ D¹⟧ → ⟦Dʲ⟧ ⊗ I. It has the same proof (review §2).
   - *An entry r : u ≡ v.* The premise is then a path between two maps, and it needs only c_i for i < j (review §3).
3. So the rule holds in Gl, **for every last structure U, including those whose glued value is not componentwise** (§10.4), if c_j is invertible in Gl for each j. This is the gain from the reduction: the slice construction P over G(U_syn) is never opened.

### 17.3 c_j in Gl

Glued objects are triples (S, X, s : S → GX) with s right (`conjectures/answered/homotopy-canonicity-marked-gluing-analysis-2026-12-22.md`, "A" below).
- The glued free shape of a finite polygraph Q is (Q_C, ⟦Q⟧, e_Q), with e_Q right by completeness of the domain (A §1, item 1).
- The glued tensor is (the right factor of m ∘ (s ⊗ t), X ⊗ Y) (A §2, table). Here m : GX ⊗ GY → G(X ⊗ Y) is Lemma L's lax comparison. On a labelled pair of cells (x : ⟦P⟧ → X, y : ⟦Q⟧ → Y) it is (x ⊗ y) ∘ c_{P,Q}, with c_{P,Q} : ⟦P ⊗ Q⟧ → ⟦P⟧ ⊗ ⟦Q⟧ the interchange comparison. So m needs only the direction of c that always exists, and not the open shape-pair row.

Now take Q := D¹ ⊗ Dʲ.
1. *Syntactic part.* c_j is invertible in the syntax, because the term model has the rule.
2. *Semantic part.* It is a map Q_C → R, where R is the right factor of
   ```
   I_C ⊗ Dʲ_C  →  G I ⊗ G ⟦Dʲ⟧  →  G(I ⊗ ⟦Dʲ⟧).
   ```
   - **The input.** In C, I_C ⊗ Dʲ_C ≅ Q_C. The Gray tensor of two globes is ν of the tensor of their chain complexes, whose basis is strongly loop-free, and ν of such a complex is, strictly, free on its atoms (Steiner, *Omega-categories and chain complexes*, Homology Homotopy Appl. 6 (2004)). It is free in C too, by induction on j from Campion's decomposition of I ⊗ ΣC, whose pushouts may be computed weakly or strictly (arXiv:2311.00205, Lemma 3.6; review §4). The tensor of the two disks has one top atom. C's tensor is Campion's, which is the strict one on Steiner shapes (F1, and `kernel-soundness.md` §1). This is the soundness input of `cells-of-structures.md` §5.6.
   - The composite above agrees with G(c_syn) ∘ e_Q under this isomorphism. Maps out of Q_C into G(–) are labellings of Q (A §2, the free comparison), so it is enough to compare them on generators. At a generator (a, b) the first gives m(gen a, gen b) = c_syn(g_{a,b}), by the formula for m. The second gives G(c_syn)(g_{a,b}). They are the same cell.
   - G(c_syn) is invertible and e_Q is right, so the composite is right. So its left factor λ : I_C ⊗ Dʲ_C → R is invertible. The semantic part of c_j is λ ∘ c_C, where c_C : Q_C → I_C ⊗ Dʲ_C is the comparison in C, because the glued interchange cells are the images under λ of those in C. Both are invertible (review §5).
3. Equivalences in Gl are detected jointly on the two parts (A §1). So c_j is invertible in Gl. ∎

*Stability.* The glued value of [c]_syn is the lift that the rule gives in Gl, taken with its whole package of comparison cells, as A §1, item 2 asks. It is stable under substitution, because both of its parts are.

*Theorem R in Gl^J.* The same reduction works in Gl^J. Disks are constant diagrams and ⊗ is pointwise, so c_j is invertible in Gl^J vertex by vertex. Theorem R itself is owned by "Review the conservativity reduction proof".

### 17.4 Lemma P_𝒞 and the clash list

[c] for a cell of cones takes the old clause of the shape-pair row and of Λ on cells (`kernel-soundness.md` §40, row 28). It is a step cell of type ≡, used as a step and computed only as an atom, as [σ] is in §14. Its β is "C[υ] whiskered by [K] is C at K", and (unit) is a step. Termination is unchanged: [K] recurses on K, which is a displayed subterm.

**The rules added** (`scripts/lemma-p/critical_pairs.py --cells`):

| Rule | Meaning |
|---|---|
| flc-beta: postc(liftc(K), at(C, υ)) → atc(C, K) | (lift) at a cell: υ ∘ [K] ≡ K, read at a term C |
| flc-unit: liftc(upsc(F)) → F | (unit) at a cell |
| atc-ups: atc(C, upsc(F)) → postc(F, at(C, υ)) | C at the cell of cones of f is C[υ] whiskered by f |
| postc-, upsc-, liftc-, atc- {id, comp, inv} | functoriality. For liftc this is uniqueness, from (unit). For the others it is a coherence |
| compc laws: units, inverses, associativity, the completions des-l2/r2 | cells of cones compose componentwise (`fibrations-from-cells.md` §1, fact (i)) |

Cells of cones have their own composite compc, so that no spurious overlaps with the laws of comp arise (the lesson of §14.1).

**Result.**

| Run | Rules | Pairs | Join | Interchange | Open |
|---|---|---|---|---|---|
| `--coh-beta --assoc --first-last --cells` | 93 | 372 | 360 | 12 (the old ones) | **0** |
| `--coh-beta --assoc --first-last` | 68 | 267 | 255 | 12 | 0, output unchanged |

The output is `scripts/lemma-p/critical_pairs.coh-beta.assoc.first-last.cells.out`. Of the 105 new pairs, 85 lie within the new row. The other 20 are the functoriality of postc and upsc against the units, inverses and associativity of comp. All of them join, and no completion was needed beyond the laws I entered at the start. *Limits:* the script is first-order and does not model types, as in §14.1. In particular it does not see the ends of [K], nor the fact that inverses exist only at entries of type ≡.

### 17.5 The surface

**≈ needs nothing new.**
- [K] and υ ∘ f are formers other than coherences. ≈ compares them literally, as atoms (`surface-decision-procedure.md`, N-2). So no identification is added, and faithfulness (`surface-faithfulness.md`, Proposition 3) is unaffected: it treats atoms generically. The rule adds ≡ to the kernel and removes none. The model in which the self-braiding is nontrivial is S², where the rule is sound.
- υ ∘ [K] ≈ K would be the strict form of the rule's β. It is the same question as (β) for k = 0, item 2 of `surface-faithfulness.md` §6, and it is left there.
- The displayed type of a component k_e is the total cell of a chain. Its ends are interchange words, c_r · (v ◃ κ) and (u ◃ κ) · c′_r, which ≈ already reads, as mixed whiskers with u and v as atoms. So the elaborator checks a user's component against them and inserts the moving coherence as it does for any displayed type.

### 17.6 Open

| Item | Owner |
|---|---|
| A reading of §17 | done, `reviews/canonicity-cells-of-cones-check-2026-12-23.md` |
| Putting §17.4 together with the independent second clash run (`--arrow-lift`, which has naturality in W as a rule) | done: §18 runs both flags together, 386 pairs, 0 open |
| Theorem R for the rule, in Gl^J | done: Theorem R §4.13 (PR 3276) |

## 18. A second argument for §17, through the slice P, and a second clash model (2026-12-23, CCB) [argued; read once, two reasons in §18.1 to be replaced by those of §17]

> **Read 2026-12-23** by "Find unbiased rules for the kernel" (`reviews/canonicity-cells-of-cones-check-2026-12-23.md` §6). The conclusion and the clash run stand. Two steps of §18.1 are not proofs as written: the components (a_C, a_syn, α) exist only where P is U_C ×_{U_C(GA)} G(U_syn), and free shapes are presented by colimits, so "G preserves the finite limits that present both shapes" does not match the two comparisons. §17.2 (which never opens P) and §17.3 give both steps.

*Written independently of §17, at the request of "Make the kernel uniform in CaTT style". It reaches the same conclusion by another route, and it can serve as the reading of §17.2–17.3 that §17.6 asks for. §17 reduces the rule to the comparison c_j and shows that c_j is invertible in Gl. This section opens the slice construction P over G(U_syn) and builds the lift there, which needs the same comparison, in C and in the syntax. The two use the same single input: the Gray tensor of two disks in C is free with one top cell. Its clash model (`--arrow-lift`) is first-order like `--cells`, but it writes the rule with the two projections p, υ_r and precomposition. The two flags together give 98 rules, 386 pairs and 0 open.*

*Asked by "Make the kernel uniform in CaTT style" (PR 3267). The rule is `cells-of-structures.md` §5.1. Δ = (Δ₀, r) is a cone whose last entry r is a j-cell with source X. U = ∀Δ, U₀ = ∀Δ₀, and p : U → U₀ forgets r. An arrow f → f′ into U is an arrow κ : f ; p → f′ ; p together with a cell m : ∂(κ, r). Here ∂(κ, r) is the type of the total cell of ⟦D¹⟧ ⊗ ⟦Dʲ⟧, computed by the operation case of the coherence rule.*

**Result: the row holds, and the clash list stays at 0 open.** Like the row for (lift) at maps (§10.4), it is componentwise except at the target.

### 18.1 The row in Gl

The glued U is the last C-structure over G(U_syn) (§10.4). In the covariant case it is P = U_C ×_{U_C(GA)} G(U_syn), with the glued p and υ_r componentwise. It is not U_C × G(U_syn), since K2 is false. A glued arrow between glued maps f, f′ : W → U is a triple (a_C, a_syn, α) with α invertible (B2).

- **(lift).** Let κ = (κ_C, κ_syn, α_κ) and m = (m_C, m_syn, α_m) be glued. Then [κ, m] has these components:
  - the C-part [κ_C, m_C], by (lift) in C;
  - the syntactic part [κ_syn, m_syn], by the rule;
  - the compatibility α, given by (lift) *in C at P*. P is a last structure of C, so it satisfies (lift), and α is the lift of the pair (α_κ, α_m).
- **The one point to check: α_m has the right type.** m_syn has the syntactic type ∂(κ_syn, r). That is the total cell of the syntactic tensor ⟦D¹⟧ ⊗ ⟦Dʲ⟧, and G turns it into a cell of G(T) of the shape of the free shape ⟦D¹ ⊗ Dʲ⟧. The C-side reads the type in C's own tensor. So α_m compares the two along the comparison
  ```
  ⟦D¹ ⊗ Dʲ⟧  →  ⟦D¹⟧ ⊗ ⟦Dʲ⟧
  ```
  - **in C**, where it is invertible: ⟦–⟧ sends the Gray tensor of two disks to the strict Gray tensor, which has one top cell (§5.6 of `cells-of-structures.md`, soundness);
  - **in the syntax**, where it is invertible for every j. This is "All disks" in §5.4 there, a consequence of the rule at k = 1.

  The two comparisons are matched by G, since G preserves the finite limits that present both shapes. So the type of α_m is transported along invertible comparisons, and the lift exists. This is the row asked for: *the comparison is invertible in C and in the syntax.*
- **(unit).** [λ ; p, λ ; υ_r] ≡ λ holds componentwise:
  - its C-part is (unit) in C;
  - its syntactic part is the rule;
  - its compatibility 3-cell comes from the determination of cells into a last structure by their components. That is Yoneda in the coslice, as in §10.2, and it does not depend on the direction.
- **The case r : u ≡ v** is the same with cells of type ≡.
- **Naturality**, g ; [κ, m] compared with [g ; κ, g ; m] (§5.3 there), is componentwise, and its compatibility is determined in the same way.
- **Span translation.** [κ, m] has a fixed arity: κ, m, and the faces displayed by SC. So its transition cell is one coherence instance, as for (lift) at maps.
- **Both variances.** As in §11.2, X ↓ p replaces p ↓ X, and no duality of Gl is used.

The row uses of the syntax only the rule itself and its consequence "All disks".

### 18.2 The clash list

The script has a new flag, `--arrow-lift`, which adds these rules:
```
al-p      [κ, m] ; p → κ                  al-r      [κ, m] ; υ_r → m
al-unit   [λ ; p, λ ; υ_r] → λ            al-nat    [g ; κ, g ; m] → g ; [κ, m]
pre-post  (g ; L) ; P → g ; (L ; P)       (associativity of whiskering, a coherence)
```
Whiskering by a map after the cell is written `post`, as for (lift) at maps, and before it `pre`. Two choices are needed to join:
- al-nat and pre-post are oriented with the precomposition outside;
- pairs whose peak contains inv(p) or inv(υ_r) are not formed, because these projections are not invertible, by the convention the script already uses for post-cancel.

Results (`scripts/lemma-p/critical_pairs.coh-beta.assoc.first-last.arrow-lift.out`):

| Flags | Rules | Pairs | Open |
|---|---|---|---|
| `--coh-beta --assoc --first-last --arrow-lift` | 73 | 281 | **0** (269 join, 12 interchange) |
| `--coh-beta --assoc --arrow-lift` | 63 | 237 | 0 |
| `--assoc --arrow-lift`, and the base `--arrow-lift` | 64, 61 | 250, 178 | 4: the four open pairs of the runs without the flag, unchanged |

**The new instance of (lift) and (unit) adds no open pair.** The first attempt reported 88 open pairs. Those came from writing [κ, m] ; p as a vertical composite, so the functoriality rules of other formers fired on it. They are modelling errors, not clashes.

### 18.3 For the algorithm

A value of an arrow into U is a pair: the value of κ, and the word of m (`canonicity-algorithm.md` §7.1, "a limit"). The clauses of [κ, m] ; p and [κ, m] ; υ_r are projections. (unit) is used only in witnesses.
