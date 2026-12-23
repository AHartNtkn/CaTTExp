# A kernel without marks: soundness and the gluing rows

*2026-12-23, ledger S101. By "Decide whether the kernel needs marks". For the rules of `kernel-without-marks.md` §§1.1–1.2 as merged in PR 2605, with (SLOT-coh⊗) removed (S96). It replaces `kernel-soundness.md` §55.3 for this version, which has refl, (path) with witnesses, and |·| as a definition. Argument level, **unchecked**. It cites the rows of `kernel-soundness.md` (KS below), `marks-soundness.md` and `theorem-r-proof.md` at their status there, and does not reprove them. Canonicity as a theorem is not claimed: §4 gives the rows, and "Find unbiased rules for the kernel" works on the statement.*

## 0. Result

- **Soundness in C and D** (§§1–3). ≡ is read as the path type of the spaces of cells. Then refl, ind and comp are path induction. (path) needs one fact for each witness: the arrow t is genuinely invertible. For each witness this is a row that the present kernel already has.
- **Nothing depends on which witness is given.** Completeness makes the paths over an invertible t a contractible space.
- **No new condition on the rules was found.** Three points depend on their exact text (§3).
- **Gluing** (§4). The rows for refl, ind and ≡ are the present (CYL-ind) row. (path) is a row of contractible choices. One input is not yet written: how ≡-terms sit in the marked realization (§4.1).

## 1. The reading

Let M be C or D. For an object, map or cell type B let ⟦B⟧ be the space of its elements in M: the space of objects, of maps, of multimaps with given ends, or of cells with a given boundary.

    ⟦a ≡_B b⟧ := the space of paths from ⟦a⟧ to ⟦b⟧ in ⟦B⟧.

This is a reading at every B, also B = ⋆ and B = (c ≡ d).

> **Fact 1 (completeness).** For B = ⋆ or an arrow type, and for multimaps, let j : ⟦a ≡ b⟧ → ⟦a → b⟧ be the map that sends the constant path to 1_a. Then j is an embedding, and its image is the invertible cells of M.

It holds in C, which is complete at every level, and in D. It is H6b (KS §46), said without marks. "Invertible" means the notion of M: inductive in C, coinductive in D.

*Consequence.* ⟦Inv(t)⟧ is the fibre of j at ⟦t⟧, once |·| is read as j (§2). So it is contractible if ⟦t⟧ is invertible, and empty if not. In particular Inv(t) is a property in M, and it holds exactly at the present meaning of "t `inv`". Therefore **a context or a former with an entry Inv(x) means in M what it means now with x^{inv}.** This covers hypotheses, entries of positive contexts, the entries of a cone at a label μ, the label mix, and the labels of (SLOT-coh). Their rows do not change.

## 2. The basic rules

| Rule | Reading | Input |
|---|---|---|
| (refl) | the constant path | none |
| (ind), (comp) | Σ_b ⟦a ≡ b⟧ is contractible onto (a, refl), and ⟦A⟧ is a family over it. ind is transport of d, comp the path at the centre | ⟦A⟧ is a family: every former acts on paths of its parameters, (Core_J), KS §46.3 and `theorem-r-proof.md` P10. It is asked at multimap types too, where the space of multimaps is a family over its ends |
| (ind), entry b with elements of fibration types Q | the space of (b, q, c) is ⟦Q(a)⟧ after contracting (b, c). It is contractible at the given q, if ⟦Q(a)⟧ is a property and has a point | the five fibration structures are properties in M: `property-certificates.md` §§4.1–4.2, and KS row 54 |
| \|c\| := ind(a → b; 1_a; b, c) | j. Both send the constant path to the identity, and path induction joins them | Fact 1 |
| (path), path° | a point of the fibre of j at ⟦t⟧, which exists if ⟦t⟧ is invertible, and is then a contractible choice | §2.1 |
| (LIFT), and every arrow former | the present rows | as now |

**ind at a motive with (SLOT-coh) heads** has the status of ledger S102, as it does now.

### 2.1 The witnesses

(path) is sound at a witness w iff ⟦t⟧ is invertible whenever the premises of w hold.

| Witness | Why ⟦t⟧ is invertible | Row now |
|---|---|---|
| `coh` | t has equal ends in 𝔉(Δ) and is full. The free model on Δ has sets of cells, so its cell is an identity there, and models preserve it | (COH-inv), `marks-soundness.md` §3; for (SLOT-coh), KS §52 item 3 |
| `cmp` | the former's universal property says that a map is an equivalence, and t is a comparison of its inverse | the row of each former |
| `lift(i)` | i gives a genuine invertible θ. R is an equivalence on homs, or one followed by a replete sub-object. So the lift is invertible | (LIFT-inv), `marks-soundness.md` §12 (a′), (b′); at θ a tuple, componentwise, as there |
| `data` | l and r are paths, so s and s′ are genuine one-sided inverses. This is the bi-inverse lemma | KS §38.7 |
| `const` | theorems about fixed maps | the rows of (A1), (C1′), (a′), (CONN) |
| `glb` | a lax cell between maps is invertible if its components at globes are | (GLB): the atom criterion F4, in C by `reviews/kernel-soundness-53-54-check-2026-12-23.md` §3 |

> **Claim 2.** Let c : a ≡ b be derivable over Γ. Then for every interpretation of Γ in C or D, ⟦|c|⟧ is a genuine invertible cell of that model.

*Proof.* The reading puts c in a path space, so this is Fact 1. The content is that every rule that concludes ≡ has a reading, which is the two tables. ∎

So KS §46.2 has no case here. Its counterexamples start from an arrow that carries an infinite tower of inverse data and is not invertible in C, and pass it to a rule that reads `inv` absolutely. Here the tower gives no element of ≡, since `data` asks for l and r in ≡. (No Inv templates) is not needed as a condition, because no fibration type is a type a ≡ b.

*Not every witness is finite.* `glb` and `lift` at (tr-lift) rest on cells over a parameter object. They are sound by detection at globes and not by a finite inverse.

## 3. FULL, the fibration types, and three points about the text

**FULL** at Π = Inv(c₁(x)), …, Q₁(x), … . By §1 a point of ⟦Π(x)⟧ is a property of x, the one that the present row reads at the marks `inv` and Q. So ⟦Full⟧ is the present sub-object. pr(q) is the unique point of the property at q ; ι. (FULL-lift) is the present row: ι is fully faithful for lax cells. `ps` and gap marks are Inv(□), by `kernel-without-marks.md` Prop. 4.1 and Lemma M.

**Fibration types.** ⟦Cocart(p)⟧ is the space of towers of KS §56, with the entries η, τ and n read by §1. πᵢ and inst are the projections of the tower. fib_j(𝒞; σ) is the map to the final coalgebra, by the row of (FIB-coind). A recipe's cells that were `inv` by complete evidence are now terms of ≡ over Θ. They are genuine by Claim 2, so the C column of §56 applies. In the model the projection of fib_j(𝒞; σ) equals the recipe's cell. No rule says so, and Claim 3.1 of `kernel-without-marks-rules.md` derives a cell between them.

**Points where the text matters.**
1. *`cmp` must name a fixed list.* It covers cmp θ of (LIFT) at every row and every k, the legs' comparison cells, and β. It does not cover the lift at k = 0 of (tr-lift), the cell λ_c of (FIB-tr), or the counit ε of a fibration. None of these is invertible in general. The text of §1.1 says "a comparison cell of a former", which is right if read so. I have listed the exclusions in §5 as a wording item, since the rules are held still.
2. *The lift of a ≡-cell c* is path(lift |c|; lift(c, refl)). Its coercion is joined to lift |c| by path°, and R of it to |c| by cmp. So the agreement that KS §55.3 asked for needs no rule.
3. *One label, one meaning.* A label `inv`, μ or mix adds entries Inv(…) to a context. By §1 this adds a property and no data. So the label never makes a former depend on a choice.

## 4. The gluing

Gl is the marked gluing over the syntax of the new kernel (KS §§38, 46.3). Let D be the set of cells t for which Inv(t) has a term, over the context at hand.

### 4.1 The row for ≡

**Glued ≡** is the space of paths in the glued cells: pairs of a path in the marked realization 𝓛N and a displayed path over it.

- *D is as KS needs it.* It contains the identities, by refl. It is closed under composition, whiskering and inverses, and under `inv` cylinders, by `kernel-without-marks.md` §3. It is saturated, by the witness `data`. These are derivations in the syntax.
- *A term c : a ≡ b gives a point.* |c| is in D, so 𝓛N(|c|) is an equivalence, and by completeness of 𝓛N a path.
- *What this uses.* That c ↦ 𝓛N(|c|) respects ≡ between ≡-terms. By `co_lift_full`, |·| is an embedding in the syntax: c ≡ c′ is equivalent to |c| ≡ |c′|. So ≡-terms add nothing to the cells of D up to ≡. **This is argued one level at a time, from the Rocq lemma, which is itself about one level. That the realization of the syntax with ≡-types is the marked realization of the syntax with D, at all levels together, is not written.** It is the input I would check first. KS §55.3 asserts it.

### 4.2 The other rows

| Rule | Row in Gl | Status |
|---|---|---|
| (refl), (ind), (comp) | KS §46.3 steps 2–5, with E := Σ_b (a ≡ b) and no compared evidence. The syntactic side is contractible by ind itself. At a fibration entry the evidence is supplied, and row 54 makes it contractible | as (CYL-ind), given §4.1 |
| (path), path° | the glued t has a syntactic part in D and a displayed part, and both must be equivalences. Then the fibre of glued j at t is contractible, and any point of it over the syntactic path(t; w) will do. This is a contractible choice, made on the value of t, so it is stable under substitution by the method of the other rows (KS §§47.1, 57) | given the next line |
| the displayed part of t is invertible | `data`: the bi-inverse lemma in the comma. `coh`: the coherence rows, KS §57 for slots. `cmp`, `lift`: the glued lifts are chosen by the universal property (KS §32.3). `const`, `glb`: the present rows of (A1), (C1′), (a′), (CONN), (GLB) | those of the rows |
| fibration types, (fib) | KS §56, third column. §53.1 is not needed, since these types are properties and nothing computes | as there |
| FULL | the present row at `inv`, `ps` and the fibration marks. pr is a contractible choice | as there |

**What goes.** Mark transfer (d) of KS §39.4 at `inv` and `ps`, item (h) of §38.7 with §39.6, the comparison cylinder of §53.1, and the scan for gap marks.

**Correction to KS §55.3.** Its reason for joining two terms c, c′ with the same |c| over a fixed b is not valid: contractibility of Σ_b joins (b, c) to every (b, c′), by a cell that may move b. The reason is `co_lift_full` (used in §4.1).

*A closed c : a ≡ b* is joined to path(|c|; data …), because (c, refl) and (path, path°) are two elements of Inv(|c|), which is a property. This is a derivation, and it says nothing about |c| itself. Canonicity of |c| is that of an arrow, where ind may be the head.

## 5. What a check should look at, and open items

| Item | Owner |
|---|---|
| §4.1: the realization of the syntax with ≡ is the marked realization at D, at all levels | this thread to write; it feeds canonicity ("Find unbiased rules for the kernel") |
| §2.1: `cmp`, former by former, against the list of comparison cells in the spec | the reader of this note |
| The entry clause of (ind) at fibration types: that the five are properties in C, with (CF-wh) at every level | the reader; source `property-certificates.md` §4 |
| Wording: name the exclusions of §3, point 1, in `kernel-without-marks.md` §1.1 | this thread, when the rules are next changed |
| S102, for motives with (SLOT-coh) heads | as in the ledger |
