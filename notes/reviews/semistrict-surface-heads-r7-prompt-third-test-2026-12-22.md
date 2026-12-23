# Third test of the prompt semistrict-surface-heads-r7 (revised version)

*Thread "Update the kernel sheet", 2026-12-22, ledger S66(c). Subject: `archive/conjectures/retired/semistrict-surface-heads-r7.md` as merged in PR 1918. The whole prompt was read, and its kernel compared with `spec/kernel-summary.md` and chapters 1, 3, 5, 6, 8 and 9, before either earlier review was opened. Argument level; nothing was machine-checked. PR 1928 has since changed one sentence of §4 item 1, which affects nothing here.*

**Verdict on PR 1918: NOT READY. Verdict on the revision (PR 1939), with the four edits of §8: passes.** One defect blocks it. The text of Desc^μ keeps two steps that the current definition replaced, and with them T collapses, so Q1 is true for a trivial reason (D1). The fix is a deletion. D2–D6 are gaps or overstated facts that should be fixed in the same edit. D7–D12 are small. ≈ is defined correctly in substance and does not identify the braiding with an identity (§3). The parallel attack test (`semistrict-surface-heads-r7-prompt-attack-test-2026-12-22.md`) found a second blocking defect, which this test missed: two dropped conditions on user schemes make Q1 false at dimension 2 (§7). Outside schemes I found no artificial counterexample to Q1 once D1 is fixed.

## 1. Blocking

**D1. Desc^μ contains every fibre and every map twice, unrelated (§2.5, steps 1–2; README tests 1 and 2).**
- The spec's Desc^μ has three clauses: a fibration for each object variable, E_v with one boundary cell for each positive-dimensional variable, and `inv` on κ_v at marked v. These are the prompt's steps 3–5. Steps 1–2 (the Gray cylinder Γ ⊗ D¹, with `inv` transversal cells) are left from an older definition, in which the fibration was *structure on* the cylinder's transversal map. Step 3 now says "add a fibration p_x : E_x → γ(x)", so the cylinder's own free end x⁰ → γ(x) is a second, unrelated datum.
- *Collapse.* Take Γ = (x : ⋆), γ(x) = ⊤, and any objects A, B. The data x⁰ := A, x̃ := (A → ⊤), E_x := B with its fibration structure over ⊤ form a term e of Desc^μ as written. (DESC₀) gives R_μ(glue(e), gp(e)) ≅ e. R_μ is restriction of *one* fibration, so its components at x⁰ and at E_x are the same object, and A ≅ B. With A = ⊤, every object is equivalent to ⊤. This contradicts §4 item 12, and Q1 becomes trivially true. If R_μ is not read this way at x⁰, the prompt does not define it.
- *Identifying x⁰ with E_x does not repair it.* At d = 1, the cylinder's f⁰ : E_x → E_y and the separate E_f are still unrelated, so (DESC₀) identifies any two parallel maps E_x → E_y over γ(f). At d ≥ 2, the cylinder's cell over v is an arbitrary cell on E_x ⊗ Dᵈ⁻¹, which chapter 9 §9.2 shows to be unsound as descent data.
- *Fix.* Delete steps 1 and 2 and renumber. "over γ(v)" in the E_v clause already carries what they were for. Say there that a d-cell γ(v) is read as a map B_v → γ(y). The paragraph "The Gray cylinder" in §2.3 then has no use in §2 and can go too. In §4 item 3, "the Gray cylinders Dᵈ ⊗ D¹ and ∂Dᵈ ⊗ D¹" needs either a one-line definition or removal.
- With the fix, README test 3 passes, because the clauses are then the spec's: D² as the all-lax colimit of (x, y, f, g, v) and as the suspension of the arrow both give D¹ × A → Z over a point.

## 2. Defects of substance

**D2. The evidence forms are incomplete (§1.2).** They matter, because Q1 quantifies over every rule and (f) refers to evidence.
- `rel(p; e)` is missing: t, of level ≥ k into S, is `inv` by evidence if p : S → T is relatively `grpd_k` and t ▹ p is `inv` by e.
- "A finite certificate of an infinite tower of inverses" is not a definition. State the form. Given 1-cells s, t : a → a, a cell f : 1_x ⇛ 1_x with x : a → b, cells u : s ⇒ t and v : t ⇒ s with evidence for u ; v, (tu) ; (tv), (tv) ; (tu) and t·f, a finite list W of prefix 1-cells with a successor map σ on W, and for each w in W evidence for a comparison w ⇒ σ(w)·s, conclude that w₀·f is `inv` for the first word w₀.
- The list of maps that carry the relative mark is missing from §2.2: declared, the structure map of a sort that carries it, `inv`, with a `grpd_k` source, or a composite of such maps. `rel` cannot be checked without it.
- Say that evidence is part of the term where it is used: in destructors, in the substitution into a marked variable, and in ⟨h⟩. Say also how ≈ treats it: by congruence, so that different evidence trees are not identified. In the spec, two evidences for one t give inverses joined by an `inv` cell, not equal terms.

**D3. Φ(h) is used and never defined (§2.4, BREP-cone).** Φ(rec_X), Φ(κ) and Φ(h) are the action of a model morphism on cones. The spec says when it exists: on the objects of θ by covariance in the sorts, and on its arrows only for cones that factor through a leg, where naturality is derived with Λ. Without this a reader will think that BREP needs an action of the terms inside Φ. It looks as if an opaque application inside Φ breaks the rule, since it has no action. It does not. A point o[X, d] of a `lim` object F over Δ gives Λ(o[X, d]) : ⊤ → ∀Δ.F, and the cone cells of F give its naturality. *Fix:* add those two sentences.

**D4. Two facts in §4 claim more than the notes have.**
- *Item 5.* "Argued for all of T" is too strong. For the full kernel, `kernel-soundness.md` §42.1 records that both obvious proofs fail and that the needed invariant is open (O1). Write "expected for all of T, not proved".
- *Item 7.* (FU) for FULL and SUB at fixed parameters is listed as holding. `kernel-soundness.md` §42.4 has two open pieces: transfer of the premise c(w ; h) ms along an `inv` cell h ⇒ h′ (which needs c's action), and SUB at levels ≥ 2. Move both to the "not known" list, and add them to §5's first bullet and to Q3(iii).

The other statuses agree with the notes: item 2 (conditional), items 6 and 8 (argued, with (C3)–(C5) at a change of Δ open and the end condition stated), item 3 (full hypotheses, one disk).

**D5. Q2 does not contain Q1, although it is called the general class (§6).** (e) asks for an action of every former in all its parameters. T has opaque definitions, which have none, so T is not lifting-presented, and a proof of Q2 would not settle Q1. (e) is also not known for T at a change of Δ. *Fix:* in (e), except symbols whose only rules are (op) and mark rules, whose arguments are rigid for ≈. Then say that (e) at a change of Δ is the remaining hypothesis for T. Drop the last sentence of Q2: an opaque definition that exports its action is by definition a former with (e), so "is that so?" asks nothing.
- *Also in (a):* a lifting rule "may produce an object or map x", and the other cells are `inv`. gp(e) produces a whole Fib(S) structure, whose counit ε^♮ is not `inv`. Write "an object, a map, or a telescope of structure on them with finitely many entries per dimension", so that T does satisfy (a).

**D6. "Well-typed substitution" is ambiguous (§3).** ≈ must be stable under substitutions typed in **T_≈**, or T_≈ is not closed under substitution. In (ii), "every well-typed σ" has the same ambiguity. *Fix:* say that ≈ and T_≈ are defined together, and that substitutions are typed in T_≈, while the two words of (i) are typed in T. Also say that ≈ does not preserve types: π_σ ≈ π_σ′ can hold when Φ[σ] and Φ[σ′] are not convertible (Φ with an opaque application to a bound variable). This is harmless, because (conv) only uses ≈ between types, and BREP's cone cells relate the two legs in T.

## 3. ≈ and Q1

- **The braiding stays.** A ; B, B ; A and α ; α are ≈ by (U), but the interchange coherence between them is over a pair of words that (A), (U), (D₀) do not relate, so (ii) does not apply. Neither does its instance at an identity, nor congruence in the head's type. ℓ remains a loop that is not ≈ to 1. Clause (ii) with congruence does make every coherence built from A, U and D₀ coherences an identity, as intended.
- **The law 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b is not between words (small).** For 1-cells a, b its right side is a horizontal composite of 2-cells, which §3's words do not have. Write 1_a ∗ⱼ b = 1_{a ∗ⱼ b} = a ∗ⱼ 1_b, wherever the whiskering is defined.
- **Rigid arguments cause no artificial failure that I could find.** I tried:
  1. types that mention π_σ without mentioning Φ[σ], such as Full(⊤; x. π_σ `inv`), with an opaque application in Φ. T has the comparison, by D3;
  2. an o[σ] whose σ is typed only by conversion. A rigid application writes its whole telescope, so any application that occurs in a T-type has T-typed arguments. When the conversion is hidden in a parameter that the type does not write, FULL's lift supplies the transport;
  3. a FULL body that is itself a rigid application. T_≈ does not relate its instances either.

  The second is the notes' open obligation O2, and the prompt does not mention it. Add to §5: "an application o[σ] whose σ is typed only by conversion must be replaced by one typed in T".
- **Written-form rules.** (FULL-mark) and (SUB-mark) are closed under (A) and (U) if "identities after it" includes composites of identities, as the attack test's F3 asks. (ii) produces no new 1-cells. With that wording, the exception in (f) is consistent for T.
- **Well posed.** Q1 quantifies over contexts, degrees and admissible choices, and T is fixed.

## 4. The kernel, former by former

| Part | Against the spec |
|---|---|
| coherence rule | agrees, except the variable condition: the spec counts the variables of the type as well, Var(t : A) = Var(u : A) = Var(Δ). As written ("t and u each use every variable"), the identity on an arrow fails for t = f (D7) |
| `inv`, `ps`, clauses of (COH), (DES), (LIFT-inv) | agrees |
| evidence, schemes | D2. (S-∀) and (S-coh′) are not mentioned (D8). (S-proj) drops the dependence on evidence (§7) |
| object marks | agrees |
| operation symbols, opaque definitions | agrees |
| positive contexts | agrees, except the list of maps with a relative mark (D2), and that `linv_p` on a sort stands for two entries for each d (D8) |
| BREP | agrees, including u and w; D3 |
| FULL, SUB | the rules agree. The restriction on which marks ms may contain is dropped (§7) |
| Fib, (CF-1), (CF-hom), (CF-wh) | agrees |
| Desc^μ | **D1** |
| DESC rules, LOC-fib | agrees |
| truncation, (T-hom-pt), (T-init) | agrees |
| multimaps, gap marks | agrees, except two clauses left out: (OBJ-k), (T-fill) and (SUB-tail) apply at a shape input in any gap, and a gap mark at a shape input is read on the cell itself (D8) |

README tests: (1) fails by D1; (2) is the table; (3) passes after D1; (4) passes, since every pair of chosen comparisons in §2 is related by a triangle or derived. `grep` for paths and links finds nothing. I found no dates, names of threads or project history.

## 5. Small

- **D7.** Coherence case: "t and u each use every variable of Δ, counting the variables of their types".
- **D8.** Add the omitted clauses named in §4's table. For (S-∀) and (S-coh′), one line: the ∀-clauses of a scheme can be instantiated, and a coherence whose clause cells can again be chosen as coherences carries the scheme.
- **D9. Undefined notation.** Cocone(Γ; X) (only the cone *out of* c is defined; for f : x → y the cocone has q_f : q_x → f ; q_y); (Dⁿ)° (Dⁿ with all directions reversed); c ⋆ Θ in Tr_n; "readout" in §4 item 8.
- **D10.** §4 item 2: "Marks are forgotten without loss" is true only one way. Comparisons found without marks remain valid with them, but a marked context has inverses that HD lacks. The finite-evidence fact is for computads **without** marked variables. Say so.
- **D11.** §4 item 1: "a construction-level proof" is our own label. Write "by an unpublished argument".
- **D12.** "Head" and "head-free" are used in §1.1 and §4 items 5 and 11, and head is never defined. Use "former" and "former-free", or define it once.

## 6. What can be shortened without loss

1. §2.5 steps 1–2 and the Gray cylinder paragraph of §2.3 (D1).
2. §4 items 9–11 (rejected signatures). Each is the reason for one condition of Q2: 9 for (f), 10 for (b), 11 for (c). One line under each condition replaces three paragraphs.
3. §4 item 5: two sentences. The example already shows why opaque arguments are rigid.
4. §5's first bullet, the "not known" part of item 7 and Q3(iii) list the same formers three times. Keep the list in Q3(iii) and refer to it.
5. Q3(v) is a sub-case of item 1's gap. It can be one clause of Q3(i).
6. §7's third bullet repeats the last clause of (f).

## 7. Comparison with the two earlier tests

Read after §§1–6 were settled. Their blocking defects are fixed: the summary of ≈, the missing definitions, the literal-equality guard in (f), and the hypotheses of item 3. D1 is new. It came in when r6's Desc^μ was merged with the current one, where step 3 had been "add the cocartesian structure *of the transversal map*". D5 is the first test's remark on row 2.4 and the second test's F5 in a new form.

**The attack test of the same revision**, merged while this review was being written:
- *Its §1 is right, and this test missed it.* Spec §3.9 gives a scheme's projection as π(t; e), which is the cell that e supplies unless e is neutral. Spec §6.8 restricts the marks of FULL. The prompt drops both conditions, and a user scheme then gives a head with no action, so Q1 fails at dimension 2. `spec/kernel-summary.md` had dropped them too, and this PR restores them there. For the prompt I agree with the simpler repair, which is to leave user schemes out. It also removes (S-∀) and (S-coh′) from D8.
- *Its §2 (Q2's (c), and a change of a context parameter) is compatible with D5.* Both edits to Q2 are needed.
- *It did not find D1.* Its collapse test reports none, but its table tests (DESC) only through ε^♮.
- F4, F6 and F8 there are the law in §3, D9 and D2 here.

## 8. Re-read of the revision (PR 1939)

**Verdict: passes this test.** The changed parts were read against the spec: §1.2 (evidence, schemes), §1.3 (changes of a context parameter), §2.2–2.5, §2.7, §3, §4 and §6.
- D1 is fixed. Desc^μ is the spec's three clauses, the collapse of D1 no longer applies, and README test 3 passes.
- D2–D12 are applied. The class question is gone, so D5 no longer arises. ≈ is right, with the whiskered unit law and with substitutions typed in T_≈.
- *Four wording changes, made with this re-read:*
  1. (SLOT-coh⊗), which is new in the prompt, had dropped two of the spec's conditions: which formers the type may contain, and that Π is the least subcontext that the type's projection uses.
  2. A property scheme now has its uniqueness *derivably in T*. If it held only semantically, FULL at such a user scheme could separate T_≈ from T for an artificial reason.
  3. §4 item 6 claimed an action for every former. Planar substitution has none yet (`kernel-soundness.md` §42.4). My first pass missed this and reported item 6 as agreeing.
  4. "Readouts" in item 8 is replaced by "values".

The attack tester's re-read is separate.

## 9. Owner

D1–D12: "Settle what the surface may identify" (author of the prompt). After the edit, only §2.5, §1.2's evidence and schemes, §2.4's FULL, §3's definition of ≈ and Q2 need a re-read.
