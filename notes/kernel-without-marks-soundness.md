# A kernel without marks: soundness and the gluing rows

*2026-12-23, ledger S101. By "Decide whether the kernel needs marks". For the rules of `kernel-without-marks.md` §§1.1–1.2 as merged in PR 2605, with (SLOT-coh⊗) removed (S96). It replaces `kernel-soundness.md` §55.3 for this version, which has refl, (path) with witnesses, and |·| as a definition. Argument level. **§§1–3 are checked and sound in C and D** (`reviews/kernel-without-marks-soundness-check-2026-12-23.md`; its P1–P4 are written in). §3, point 4, is newer and unchecked, and so is §4. It cites the rows of `kernel-soundness.md` (KS below), `marks-soundness.md` and `theorem-r-proof.md` at their status there, and does not reprove them. Canonicity as a theorem is not claimed: §4 gives the rows, and "Find unbiased rules for the kernel" works on the statement.*

## 0. Result

- **Soundness in C and D** (§§1–3). ≡ is read as the path type of the spaces of cells. Then refl, ind and comp are path induction. (path) needs one fact for each witness: the arrow t is genuinely invertible. For each witness this is a row that the present kernel already has.
- **Nothing depends on which witness is given.** Completeness makes the paths over an invertible t a contractible space.
- **No new condition on the rules was found.** Three points depend on their exact text (§3).
- **Gluing** (§4). The rows for refl, ind and ≡ are the present (CYL-ind) row. (path) is a row of contractible choices. ≡-terms compute the path spaces of the marked realization, at every level (Proposition 3). `canonicity-without-marks.md` has the full gluing argument, by "Find unbiased rules for the kernel".

## 1. The reading

Let M be C or D. For an object, map or cell type B let ⟦B⟧ be the space of its elements in M: the space of objects, of maps, of multimaps with given ends, or of cells with a given boundary.

    ⟦a ≡_B b⟧ := the space of paths from ⟦a⟧ to ⟦b⟧ in ⟦B⟧.

This is a reading at every B, also B = ⋆ and B = (c ≡ d).

> **Fact 1 (completeness).** For B = ⋆ or an arrow type, and for multimaps, let j : ⟦a ≡ b⟧ → ⟦a → b⟧ be the map that sends the constant path to 1_a. Then j is an embedding, and its image is the invertible cells of M.

It holds in C and in D, because **the objects of M are complete at every level**: their spaces of objects and of cells have the equivalences as paths. This is needed, and not only that M itself is complete, for ≡ between maps. (Gepner–Heine's ∞Cat is the non-univalent version, so their results are used here at complete objects.) It is H6b (KS §46), said without marks. "Invertible" means the notion of M: inductive in C, coinductive in D.

*Consequence.* ⟦Inv(t)⟧ is the fibre of j at ⟦t⟧, once |·| is read as j (§2). So it is contractible if ⟦t⟧ is invertible, and empty if not. In particular Inv(t) is a property in M, and it holds exactly at the present meaning of "t `inv`". Therefore **a context or a former with an entry Inv(x) means in M what it means now with x^{inv}.** This covers hypotheses, entries of positive contexts, the entries of a cone at a label μ, the label mix, and the labels of (SLOT-coh). Their rows do not change.

## 2. The basic rules

| Rule | Reading | Input |
|---|---|---|
| (refl) | the constant path | none |
| (ind), (comp) | Σ_b ⟦a ≡ b⟧ is contractible onto (a, refl), and ⟦A⟧ is a family over it. ind is transport of d, comp the path at the centre | ⟦A⟧ is a family: every former acts on paths of its parameters, (Core_J), KS §46.3 and `theorem-r-proof.md` P10. It is asked at multimap types too, where the space of multimaps is a family over its ends |
| (ind), entry b with elements of fibration types Q | the space of (b, q, c) is ⟦Q(a)⟧ after contracting (b, c). It is contractible at the given q, if ⟦Q(a)⟧ is a property and has a point | the five fibration structures are properties in M: `property-certificates.md` §§4.1–4.2, and KS row 54. See below the table |
| \|c\| := ind(a → b; 1_a; b, c) | j. Both send the constant path to the identity, and path induction joins them | Fact 1 |
| cells of type ≡ from other rules: a leg at a labelled entry, π of pr(q) at an entry Inv, π_η, π_n, π_τ of a fibration structure | a point of the path space that is part of the data of the model, of ⟦Full⟧ or of the tower | §3, and the rows of (BREP), FULL and KS §56 |
| (path), path° | a point of the fibre of j at ⟦t⟧, which exists if ⟦t⟧ is invertible, and is then a contractible choice | §2.1 |
| (LIFT), and every arrow former | the present rows | as now |

**Why the five are properties in C** (P1, P2 of `reviews/kernel-without-marks-soundness-check-2026-12-23.md`).
- KS row 54 is stated in C for tower-free certificates only. That holds here: every ≡-cell of the recipe is genuine, by Claim 2.
- The recipe is a term at the *generic pair* of structures. So it is a continuous family of paths over X × X, for X the space of structures, and it contracts X to any of its points. A path for each pair separately would only show that X is connected.
- It uses the triangle τ_r, which is derived because r^♮ is the restriction map of [⟦D¹⟧, E]^♮. For a general r, half-adjoint data (ℓ, η, ε, τ_ℓ) need not be an adjunction, and the check has an example in 1-categories. A second source for contractibility, once τ_r is there, is Riehl–Verity, Adv. Math. 286 (2016), Thm 4.3.8 with §4.4.

**ind at a motive with (SLOT-coh) heads** has the status of ledger S102, as it does now.

### 2.1 The witnesses

(path) is sound at a witness w iff ⟦t⟧ is invertible whenever the premises of w hold.

| Witness | Why ⟦t⟧ is invertible | Row now |
|---|---|---|
| `coh` | t has equal ends in 𝔉(Δ) and is full. The free model on Δ has sets of cells, so its cell is an identity there, and models preserve it | (COH-inv), `marks-soundness.md` §3; for (SLOT-coh), KS §52 item 3 |
| `cmp` | the former's universal property says that a map is an equivalence, and t is a comparison of its inverse | the row of each former |
| `lift(i)` | i gives a genuine invertible θ. R is an equivalence on homs, or one followed by a replete sub-object. So the lift is invertible | (LIFT-inv), `marks-soundness.md` §12 (a′), (b′); at θ a tuple, componentwise, as there |
| `data` | l and r are paths, so s and s′ are genuine one-sided inverses. This is the bi-inverse lemma | KS §38.7 |
| `const` | theorems about fixed maps | the rows of (A1), (C1′), (CONN) |

> **Claim 2.** Let c : a ≡ b be derivable over Γ. Then for every interpretation of Γ in C or D, ⟦|c|⟧ is a genuine invertible cell of that model.

*Proof.* The reading puts c in a path space, so this is Fact 1. The content is that every rule that concludes ≡ has a reading, which is the two tables. ∎

So KS §46.2 has no case here. Its counterexamples start from an arrow that carries an infinite tower of inverse data and is not invertible in C, and pass it to a rule that reads `inv` absolutely. Here the tower gives no element of ≡, since `data` asks for l and r in ≡. (No Inv templates) is not needed as a condition, because no fibration type is a type a ≡ b.

*Not every witness is finite.* `lift` at (tr-lift) rests on cells over a parameter object. It is sound by detection at globes and not by a finite inverse.

## 3. FULL, the fibration types, and three points about the text

**FULL** at Π = Inv(c₁(x)), …, Q₁(x), … . By §1 a point of ⟦Π(x)⟧ is a property of x, the one that the present row reads at the marks `inv` and Q. So ⟦Full⟧ is the present sub-object. pr(q) is the unique point of the property at q ; ι. (FULL-lift) is the present row: ι is fully faithful for lax cells. `ps` and gap marks are Inv(□), by `kernel-without-marks.md` Prop. 4.1 and Lemma M.

**Fibration types.** ⟦Cocart(p)⟧ is the space of towers of KS §56, with the entries η, τ and n read by §1. πᵢ and inst are the projections of the tower. fib_j(𝒞; σ) is the map to the final coalgebra, by the row of (FIB-coind). The final coalgebra is Gepner–Heine's notion of fibration (arXiv:2607.18418): a tower that is valid to depth n is an n-cocartesian fibration (Prop. 3.2.12), and cocartesian means n-cocartesian for every finite n (Def. 3.2.6). A recipe's cells that were `inv` by complete evidence are now terms of ≡ over Θ. They are genuine by Claim 2, so the C column of §56 applies. In the model the projection of fib_j(𝒞; σ) equals the recipe's cell. No rule says so, and Claim 3.1 of `kernel-without-marks-rules.md` derives a cell between them.

**Points where the text matters** (1–3), **and a condition that may go** (4).
1. *`cmp` must name a fixed list.* It covers cmp θ of (LIFT) at every row and every k, the legs' comparison cells, and β. It does not cover the lift at k = 0 of (tr-lift), the cell λ_c of (FIB-tr), or the counit ε of a fibration. None of these is invertible in general. The text of §1.1 says "a comparison cell of a former", which is right if read so. I have listed the exclusions in §5 as a wording item, since the rules are held still.
2. *The lift of a ≡-cell c* is path(lift |c|; lift(c, refl)). Its coercion is joined to lift |c| by path°, and R of it to |c| by cmp. So the agreement that KS §55.3 asked for needs no rule.
3. *One label, one meaning.* A label `inv`, μ or mix adds entries Inv(…) to a context. By §1 this adds a property and no data. So the label never makes a former depend on a choice.
4. *The label mix in the motive of (ind)* [checked with another reason, `reviews/core-at-label-mix-check-2026-12-23.md`; the condition is gone]. (ind) needs ⟦A⟧ to be a family over Σ_b ⟦a ≡ b⟧, so each former in A must act on paths of its parameters. For A(b)\ᵐC(b) := ∀().(e : (A(b), Φ ▸ C(b)) mix(A|Φ)) the label is read once, when the context of cones Φ(W) is computed: it puts the entries Inv(□_e) there. So A\ᵐC is the former ∀().Φ at the context (e, Inv(□_e)), and nothing else in its rules sees the label. That context is built from A, C, W by multimaps, the cotensors A/⟦D¹⟧ and ⟦D¹⟧\W, sq, and ≡. Each acts on paths of A and C, by its own row, and ∀().Φ acts on paths of Φ as for A\C. In a cube J the same holds vertex by vertex and leg by leg, since Φ^J is computed from the entries, and Inv is a property at each vertex. So (Core_J) holds for A\ᵐC with the row of A\C, and the condition is not needed for soundness. In the present kernel the reason for the condition was that a gap mark had no datum to move. Lemma M gives it one, so the condition can go there too, given Lemma M.

## 4. The gluing

Gl is the marked gluing over the syntax of the new kernel (KS §§38, 46.3). Let D be the set of cells t for which Inv(t) has a term, over the context at hand.

### 4.1 The row for ≡

**Glued ≡** is the space of paths in the glued cells: pairs of a path in the marked realization 𝓛N and a displayed path over it.

- *D is as KS needs it.* It contains the identities, by refl. It is closed under composition, whiskering and inverses, and under `inv` cylinders, by `kernel-without-marks.md` §3. It is saturated, by the witness `data`. These are derivations in the syntax.
- *A term c : a ≡ b gives a point.* |c| is in D, so 𝓛N(|c|) is an equivalence, and by completeness of 𝓛N a path.
- *What this uses.* The terms of the ≡-types compute the path spaces of the realization, in every dimension. That is Proposition 3.

**Setting.** H is the algebra of the arrow terms over the context at hand, with marks D. Y := F_D H is its marked realization, and u : H → Y the strict unit (Part I of the marked-gluing answer, `conjectures/answered/homotopy-canonicity-marked-gluing-presentation-2026-12-22.md`). H is computad-cofibrant for the reason it is now (KS §23.1): two terms are equal only if they are identical, so H is free on the terms whose head is not a core head. The terms ind(…) of arrow type are among these generators.

*D satisfies the conventions of Part I §1.* Two inverse candidates with marked laws: `data_of_Inv`. Finite bi-inverse introduction: `data`. Structural coherences: `coh`. Propagation: `kernel-without-marks.md` §3. The chosen opposites are marked: `Inv_inverse`.

**Iterated coercion.** Let r be an iterated ≡-term over an arrow type, ⋆ or a multimap type B. Put ‖a‖ := a for a : B, and ‖e‖ := |ap_{‖·‖}(e)| : ‖p‖ → ‖q‖ for e : p ≡ q. So ‖c‖ is |c| at the first level. The ends match literally, because ap of a function goes between its values. ‖e‖ is in D.

> **Lemma 2′.** At every level ‖·‖ is an embedding. So for parallel p, q and t : ‖p‖ → ‖q‖ in D there is e : p ≡ q with ‖e‖ ≡ t.

*Proof.* By induction on the level. At level 0, ‖·‖ is the identity. At the next level ‖·‖ on p ≡ q is ap_{‖·‖} : (p ≡ q) → (‖p‖ ≡ ‖q‖) followed by |·|. The first is an equivalence, since ‖·‖ is an embedding one level down. The second is an embedding, since its fibres Inv(t) are properties (Theorem 3.2). For the last claim, t in D gives t̂ : ‖p‖ ≡ ‖q‖ with |t̂| ≡ t, and t̂ lifts to e along the equivalence. ∎

> **Proposition 3.** There is a function θ from iterated ≡-terms to iterated paths in Y, over u and compatible with ends, such that every path in Y between θ(p) and θ(q) is θ(e) for some e : p ≡ q, up to a path. This holds at every level. At the bottom, every point of the space of cells of Y with ends in u(H) is u(t), up to a path, by the chart property.

*Proof.* In Y, let ‖·‖_Y be the same iterated map from paths to cells, with Fact 1's j for |·|. It is an embedding whose image is the invertible cells, by the proof of Lemma 2′ in spaces. Define θ by induction on the level. For e : p ≡ q, the cell u(‖e‖) is invertible, since u sends D to equivalences. Its ends are u(‖p‖) and u(‖q‖), which are joined to ‖θp‖_Y and ‖θq‖_Y by the choices made before. So the space of paths from θ(p) to θ(q) with a path from ‖·‖_Y to u(‖e‖) is contractible. Choose a point of it.
For surjectivity, let γ be a path from θ(p) to θ(q). ‖γ‖_Y is an invertible cell with ends u(‖p‖), u(‖q‖). By the chart property of Part I §§1–2 it is u(t), up to a path, for a cell t : ‖p‖ → ‖q‖ of H, and t is in D since u reflects marks. Lemma 2′ gives e with ‖e‖ ≡ t. So θ(e) and γ have the same image under the embedding ‖·‖_Y, up to a path. ∎

*Why one level at a time is enough.* Path spaces are spaces, and a map of spaces is an equivalence if it is surjective relative to each sphere, for each finite n. There is no infinite tower to realize at once. This is where the statement differs from the one for directed cells, where C and D disagree.

**Consequences for the rows.**
1. A path in Y from (a, refl) to a point (b, c) comes from an ≡-term, so ind's syntactic value is a section over the based path space, as step 4 of KS §46.3 asks. That space is contractible, as every based path space is.
2. A closed c : a ≡ b has a glued value over θ(c), and its displayed part is a path over it.

**What is left here.** θ is a function on terms, with contractible choices. The interpretation into Gl must also be strict in the heads refl, ind and path. This is treated in `canonicity-without-marks.md` §§3–4 (2026-12-23), which was written at the same time and proves Proposition 3 in its own way (Lemma 1 there). For the gluing, that note is the one to follow, and this section is a second proof of its Lemma 1. Lemma 2′ also uses Theorem 3.2 and embeddings inside the kernel. Its motives contain sums and functions, and the encoding in `rocq/Equiv/` tests whether the bare (ind) covers them (N4 of `reviews/kernel-without-marks-revised-check-2026-12-23.md`).

### 4.2 The other rows

| Rule | Row in Gl | Status |
|---|---|---|
| (refl), (ind), (comp) | KS §46.3 steps 2–5, with E := Σ_b (a ≡ b) and no compared evidence. The syntactic side is contractible by ind itself. At a fibration entry the evidence is supplied, and row 54 makes it contractible | as (CYL-ind), given §4.1 |
| (path), path° | the glued t has a syntactic part in D and a displayed part, and both must be equivalences. Then the fibre of glued j at t is contractible, and any point of it over the syntactic path(t; w) will do. This is a contractible choice, made on the value of t, so it is stable under substitution by the method of the other rows (KS §§47.1, 57) | given the next line |
| the displayed part of t is invertible | `data`: the bi-inverse lemma in the comma. `coh`: the coherence rows, KS §57 for slots. `cmp`, `lift`: the glued lifts are chosen by the universal property (KS §32.3). `const`: the present rows of (A1), (C1′), (CONN) | those of the rows |
| fibration types, (fib) | KS §56, third column. §53.1 is not needed, since these types are properties and nothing computes | as there |
| FULL | the present row at `inv`, `ps` and the fibration marks. pr is a contractible choice | as there |

**What goes.** Mark transfer (d) of KS §39.4 at `inv` and `ps`, item (h) of §38.7 with §39.6, the comparison cylinder of §53.1, and the scan for gap marks.

**Correction to KS §55.3.** Its reason for joining two terms c, c′ with the same |c| over a fixed b is not valid: contractibility of Σ_b joins (b, c) to every (b, c′), by a cell that may move b. The reason is `co_lift_full` (used in §4.1).

*A closed c : a ≡ b* is joined to path(|c|; data …), because (c, refl) and (path, path°) are two elements of Inv(|c|), which is a property. This is a derivation, and it says nothing about |c| itself. Canonicity of |c| is that of an arrow, where ind may be the head.

## 5. What a check should look at, and open items

| Item | Owner |
|---|---|
| §4.1: Proposition 3, and `canonicity-without-marks.md` Lemma 1, to read | the reader of either note |
| §2.1: `cmp`, former by former, against the list of comparison cells in the spec | the reader of this note |
| The entry clause of (ind) at fibration types: that the five are properties in C, with (CF-wh) at every level | the reader; source `property-certificates.md` §4 |
| Wording: name the exclusions of §3, point 1, in `kernel-without-marks.md` §1.1 | this thread, when the rules are next changed |
| S102, for motives with (SLOT-coh) heads | as in the ledger |
