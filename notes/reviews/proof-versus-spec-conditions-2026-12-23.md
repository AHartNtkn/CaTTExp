# Conditions in the soundness proofs, against the rules in the spec

*2026-12-23, by "Review the Rocq port", at the coordinator's request. By hand, argument level. Occasion: (S-coh₁) was unsound as written, because the spec had lost a condition that its proof uses. This note compares every primitive rule of the spec and of the kernel sheet with the statement that its soundness proof proves (the places are in `kernel-coverage.md`). It does not check the proofs again. Derived rules are compared only where the table says so.*

## 1. Result

Four more rules were unsound as written. In each case the proof is right, and the rule had lost one of its conditions. All conditions are restored in the spec and on the sheet, and `kernel-coverage.md` has a column for the comparison.

| # | Rule | Lost condition | Where it was missing | Effect |
|---|---|---|---|---|
| F1 | Gap marks, (source) | **every** input of one block is `grpd_1`, not some input | spec §8.1, sheet §8 | **unsound**: every interchanger would be `inv` |
| F2 | (PROP) | every scheme that marks an ∃-clause, or is concluded by a ∀-clause, is itself a property | spec §3.9, sheet §4 | **unsound**: FULL would accept a proof-relevant scheme |
| F3 | Certificates | no ∀-clause of the conclusion Q has parameters; a parameter-free mark clause needs a member | spec §3.9, sheet §4 | **unsound**: every cell would be `inv` |
| F4 | Certificates | guardedness: an instance of a template being defined is only ever a member itself | sheet §4 (the spec has it under (CYL-ind)) | the sheet's rule was too liberal |
| F5 | (O-init-g) | every capped sort that X depends on carries `grpd_k` | spec §9.1 | **unsound** with several sorts |
| F6 | (O-colim) | the cocone cell of every positive-dimensional variable of Γ is `inv` | spec §9.1, wording | false on one reading |
| F7 | `rel`; (GRPD-intro-rel); (S-intro) | hd(t) ≥ k; S, T, p do not mention the generic variables; P has no ∀-clause with parameters | sheet; sheet; the spec's bullet | the spec, resp. the sheet, had it |
| F8 | Gap marks, (closure) | a nullary cut that would empty a block concludes nothing | spec §8.1 | wording: blocks are nonempty |
| F9 | (SLOT-coh), (SLOT-coh⊗) | the `inv` cells over one hom form a pasting context; the type has only allowed heads; Π is least | the first on the sheet; the second in both; the third in the spec | the sheet's rule identified two parallel `inv` cells |
| F10 | (coh) with destructors | the entries of the context carry no marks | spec §1.4, sheet §2 | implicit |

F4, F7 and F9 (first part) are gaps of the sheet only. The spec had the condition.

## 2. The unsound ones

**F1. (source).** The proof is `vestigial-review.md` Prop. 9.3: κ_{A,W} is an equivalence when A **or** W is an ∞-groupoid. A and W are the whole blocks ⊗P and ⊗Q. The clause asked for "some input of P, or of Q".
- Let n : (A, W ▸ A ⊗ W) be the universal multimap, and u : (⊤, A ▸ A) the unit law, which exists by (A1).
- t := n ∘ (u, 1) : (⊤, A, W ▸ A ⊗ W). By the old clause t mix(⊤ A | W), since ⊤ is `grpd_1`.
- Cut the point of ⊤ into the first slot. By (closure) the result has mix(A | W), and it is joined to n by an `inv` cell. By `conj`, n mix(A | W).
- By (C1′) every multimap out of (A, W) then factors through A × W, so every interchanger is `inv`, and two-tier L collapses to P.

For singleton blocks the old and the new clause agree. Every use in the notes that I found is at a singleton block, so nothing else changes: `k-core-inputs.md`, `groupoid-core.md`, `truncation-of-initial-models.md` §2, `reviews/globe-test-gt-check`, spec §§9.0, 9.6. The attribution "derives the source clause" of (MIX-intro) (spec §8.1) is also for a block that is a groupoid as a whole.
The sent prompt `archive/conjectures/retired/semistrict-surface-heads-r7.md` states the old clause in its list of rules. It has been answered, so it is left as sent. The four r7 answers on file do not mention the clause, `grpd_1` or gap marks (text search), so none rests on the false form.

**F2. (PROP).** `property-certificates.md` has the conditions (PC-mark) and (PC-∀). The spec's rule asked only for the cells ζᵢ over the ∃-clauses. Let P(t) := "t carries R", one parameter-free mark clause, with R proof-relevant, for example LAdj. P has no ∃-clause, so the recipe is empty and P passes. But P-evidence is R-evidence, which is not unique. FULL at P then has an ι that is not fully faithful in any model, while (FULL-lift) says that it is.

**F3. Certificates.** `mark-schemes.md` §9.2 and Theorem 9.5′ item 6′ (S3) restrict certificates to conclusions Q without ∀-parameters. The spec's recipe asks for "terms for Q's ∃-clauses, and a member for each clause mark" and did not say what happens at a ∀-clause. Let P(t) := ∀ z. z Inv. The template with conclusion "t carries P" has an empty recipe, and (S-∀) then gives z `inv` for every z. This is the same example that broke (S-coh₁).

**F5. (O-init-g).** The proof (`object-marks.md` §7.2) is for one unmarked sort. The clause is read at "Δ as in T-init", which allows several sorts, some of them capped. Take Y : ⋆^{≤1} with p : ⊤ → Y and l : p ⇒ p, and X with one constructor c : Y → X. Then Y = Bℕ, and X = Bℕ is not `grpd_1`, although X is unmarked and there are no fixed objects. (T-init) already has the corresponding condition for its own object marks. The native checker is not affected: it has no (O-init-g) clause.

## 3. F6

If "marked by μ" and "declared `inv` in Γ" are read as two separate ways to pass, the second leaves the cocone cell of an `inv` variable unmarked. The colimit of ⊤ → ⊤ along an `inv` arrow is then ⟦D¹⟧, not a groupoid. Chapter 6 §6.1 gives such a variable an `inv` cocone cell, so the clause is right, and it now says so. `object-marks.md` §7.2 gave a wrong reason (the unit and composition laws of a lax transformation, which a finite cocone context does not have). It is corrected there.

## 4. Checkers

No checker accepts a false instance through F1, F2, F3 or F5: none implements the (source) clause at blocks, certificates, (PROP), or (O-init-g) with several sorts. So nothing machine-checked depends on the lost conditions. By standard 9 the Rocq encodings should take the repaired form from the start, with the three collapses above as refused examples.

| Item | Owner |
|---|---|
| Rocq: certificates and (PROP) with F2, F3, F4 and the refused examples | "Settle the kernel mark judgment" |
| Rocq: (source) with F1 and the refused example | "Settle chapter 8's multimap judgment" |

## 5. The derived rules (second pass, 2026-12-23)

The first pass covered derived rules only in part: six rows of `kernel-coverage.md` said "not compared: derived". All of §11 of the kernel sheet is now compared with its derivations, (tr-cc) as a derived rule included. The spec had every condition. The sheet had lost five, one of them needed for truth.

| # | Rule | What the derivation has | What the sheet said | Effect |
|---|---|---|---|---|
| **D1** | (GLB-Σ) | both premises, X := U and X := U ⊗ ΣA (spec §3.9) | "one may take X := U **or** X := U ⊗ ΣA" | **unsound as read** |
| D2 | (INIT-lax), (PW) | the unmarked comparisons share one orientation (`marked-init.md` §5); at sorts marked `grpd_1` the base carries the mark, or the cells are vertical (spec (PW-grpd)) | neither | the first is needed: x lax and y oplax have no universal object |
| D3 | effective quotients | X a set, R ↪ X × X an equivalence relation (Theorem EX) | "effective quotients" | wording |
| D4 | (INV-pt) and its corollary at FULL | W, Z and α do not mention w; α does not mention x | left to the typing | wording |
| D5 | (GB-cut), (GB-dcut) | at the rows for products and marked evaluation the cut carries the gap mark; a shape input is not moved past the bound object | neither | wording: the sheet only names these rules |

**D1.** Use (GRPD-intro) with X := U alone, at C := B²ℕ (one object, one 1-cell, ℕ as 2-cells) and k = 1. A 1-cell of 𝒦(U, C) with U `grpd_1` has a component at each point of U, which is the identity 1-cell, and naturality cells at paths of U, which are `inv` since the paths are. So it is `inv`: in the model the premise holds at every such U, and the rule would make C `grpd_1`. But C has non-invertible 2-cells. The premise at X := U ⊗ ΣA is what tests them.

Everything else on the list is the same as its derivation: (EQ-pt), (tr-cc), (S-conj), (CYL-ind) on telescopes, the core and the k-cores, (DJ-cocart_L), (DESC-tr), the closure of `trunc n`, (T-init), (T-hom-pt), (O-pd), and the instances of BREP.

## 6. How conditions got lost, and the check against it

Ten rules of the first pass, (S-coh₁) twice and D1–D5 lost a condition between the proof and the rule. There are three ways.

1. **Condensation.** A rule was summarised in the spec or on the sheet, and a condition of its proof was taken for a detail: (PROP), D1, D2, the sheet's (GRPD-intro-rel) and (SLOT-coh).
2. **Widening.** A rule was restated more generally, and nobody read its proof again at the new range: (source) went from inputs to blocks, (O-init-g) from one sort to several, and (S-coh₁) from schemes with ∃-clauses to all schemes. In these no word is missing. The range of a variable has changed.
3. **A repair that was only noted.** A review found the condition, and its fix was recorded as "to apply" in a table and applied nowhere: S3 of the certificates.

In all three the proof was right and had been read, and the readers compared the proof with its own statement. Nobody was asked to compare it with the rule.

**The check.** `notes/rule-conditions.toml` has an entry for every rule of the sheet, and for the rules that the sheet states in a table or a sentence. An entry names the proof, quotes its statement, and pairs each condition of the proof with the words of the rule that state it, or says why the rule omits it. `python3 tools/check_rule_conditions.py` fails in four cases:
- a rule has no entry;
- a quoted condition is no longer in the proof or in the rule;
- the rule's text, or a quoted line of the proof, has changed since a reader last compared the two (this catches widening);
- `kernel-coverage.md` records a fix as still to apply.

Tried on the old texts, it reports (source) in its first form, (PROP) without its last condition, (S-coh₁) with "no ∀-clause with parameters", and the sheet's (GRPD-intro-rel) without its side condition.

It caught two the first time it was run on a new main. While it was being written, the object marks became data (S90(o)). The sheet's new (GRPD-intro-rel) had again lost "S, T, p do not mention X, α" (F7), and the new evidence form `tgt` said "the inputs of P" where its proof needs every input. Both are restored.

**What it does not do.** It cannot know that a list of conditions is complete, or that two quoted conditions mean the same. Both are for the reader who runs `--accept`. It reads the sheet, and compares the spec only where an entry quotes it.

## 7. Are the lists complete? Third pass, at degenerate instances (2026-12-23)

*By the same thread. The check of §6 cannot see a condition that nobody quoted. So each primitive rule was read once more only for conditions that its proof uses without saying so (generic variables, nonempty blocks, every versus some, closed contexts, complete evidence), and each was tried at ⊤, ∅, one point, dimension 0, the empty diagram, a repeated variable and a self-reference. By hand, from the text of the rules and of the soundness arguments that the list cites. I did not reread every line of every cited proof.*

Three texts collapse the kernel if read as they stood. In each the proof has the condition.

| # | Rule | What was missing | Collapse when read without it |
|---|---|---|---|
| **G1** | (GLB) | U is a fresh variable. The text said "U and its grpd_1 datum", next to an n that is called generic | Take U := ∅. Then X = ∅ ⊗ 𝔻_n is initial, every cell out of (X, …) is `inv` by INIT, and every multimap t has mix(A\|W). At t := m : (A, W ▸ A ⊗ W) every interchanger is `inv` |
| **G2** | `inv` on an (OP), sheet only | At T[t] = ⊤ the base part is "omitted", so the condition "only if its base part does" had nothing to check. The spec has the case (d : A → X)^inv in its list of exclusions | μ(X, d : A → X, e : B → X), both `inv`, gives A ≅ B for all A and B, for example ⊤ ⊔ ⊤ ≅ ⊤ |
| **G3** | certificates, in the form with "a coherence-case cell" as a member | the scheme that the clause asks for must be one that the cell carries (`mark-schemes.md` §9.2: "of a passing scheme") | Q(t : u ⇒ v) := "u carries Inv", P(u) := ∃ c : u ⇒ u marked Q, recipe c := 1_u. Every u carries P, and (S-proj) with (S-∀) makes u `inv` |

G3 was in the spec until S97 landed, during this pass. (FIB-coind) has replaced it: `plain e` needs evidence for the mark asked for. The new text now also says that an instance must conclude the mark asked for at the cell that the clause names. The condition is added to the old rule in `archive/declared-marks-extension.md`.

Conditions that were implicit and are now stated, with no collapse known:
- **G4.** (MIX-intro): t, A, W and Z do not mention X, Y, a, b.
- **G5.** (FIL): the shape Θ has only objects and cells with boundaries built by coherences (and planar substitution). The text said "any finite context". The recursion that computes a cone has no clause for an operation symbol, a former or evidence, so at such a Θ the rule has no meaning.
- **G6.** The list apex may be empty, while a gap mark needs nonempty blocks. At A\ᵐC with an empty apex the entry has no mark to carry, so the apex is read as the unit.
- **G7.** No template concludes `inv` ((No Inv templates)), which soundness in C uses. It was missing here too, and S97 has added it: (FIB-coind) cannot conclude `inv`.

*Tried, with no break found:* (coh) at a point and in dimension 0; (COH-inv), (OP-inv), (OP-ps), where the lists of top generators are never empty by the side condition of (coh); (INV-fac), (INV-obj), (PS-fac), (DES-inv); (LIFT-inv) at the empty tuple; (CYL-ind) at a loop and at an object variable; (S-intro), (S-∀); (SORT), (OP), (CELL) with no sorts and with fixed S and T, where d° and r° make the entry contractible; BREP at an empty Δ, an empty Θ and a fixed Φ; FULL at an empty list of marks; (G-abs) at G = ⊤ and ∅; descent at an empty Γ, one point and a loop; (FIB-tr) and (tr-lift) at X = ⊤, where the known assumption is stated; (LOC-fib) at C = ⊤ and at an empty W; `tgt`, (closure) at nullary cuts, `conj`, `cut`; (A1), (C1′), (a′) at n = 0; (SLOT-coh) at nullary nodes and the empty context; opaque definitions with a mark.

*A pattern.* In G1 and G2 the word that carried the condition was "generic" or "omitted". Both read as notation, and at an empty object they carry the whole rule. When a rule is changed, these are the words to test first.

## 8. (S-coh₁) from (CYL-ind)

Check of `coh1-and-clock.md` §1, at the coordinator's request. **It holds, for the extension of user-declared marks.**
- *No circle.* The soundness argument of (CYL-ind) (`kernel-soundness.md` §46) reads an `inv` cylinder as a path and uses no evidence at identities. I searched `kernel-soundness.md` and `marks-soundness.md` for (S-coh₁). It occurs only in rows of tables that list it beside (CYL-ind), and never as an input. The templates T1 use (CYL-ind), (COH-inv) and (OP-inv), and T0 uses T1.
- *The two collapsing schemes do not get through.* For P(t) := ∀ (z : v → w). z Inv, T0 needs a member that z is `inv` for a generic z. For P(t) := (u ; 1_y) Inv, it needs evidence that u ; 1_y is `inv` for a generic u. That cell is in the operation case, so (COH-inv) does not apply, and (OP-inv) asks for u `inv`. Neither exists. T1 does not help, because P is not in 𝒮 when it fails the generic check. The scheme of G3 fails too, since its clause names a Q that fails.
- *Two precisions.* (1) In the member grammar of (FIB-coind), T1's instance at x := cᵢ(x) is `inst j σ` with ind evidence in σ, which is complete. The certificate concludes a declared scheme, so it belongs to the extension. (2) A clause marked `ps` must be on a cell of hom-dimension at least 1, because (INV⇒PS) needs that.
- *It is not needed for any mark on the fixed list.* An identity is `inv` by (COH-inv), and `ps` by (INV⇒PS) at hd ≥ 1. At `cocart`, `cart`, `dist`, `dist-pres` and `cc` the identity cases come from certificates of (FIB-coind), from finite `inv` evidence. So the kernel has lost nothing by dropping it, and the extension can list it as derived.
