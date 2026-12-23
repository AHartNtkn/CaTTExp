# Verification of the full closed-binder translation response (S79 (b′), 2026-12-22, CCB)

Response files: [prompt](../archive/conjectures/answered/closed-binder-translation-full-prompt-2026-12-22.md), [analysis](answered/closed-binder-translation-full-analysis-2026-12-22.md), [comparisons](answered/closed-binder-translation-full-comparisons-2026-12-22.md), [scope script](answered/closed-binder-translation-full-check-2026-12-22.py). Agda: `archive/agda/src/CaTTExp/Binder/LiftBetaCellObs.agda` (all statements by `refl`).

## 1. The β obstruction occurs in our kernel

The analysis's §2 example is encoded exactly: over (A), Δ = (X, x : A → X), D_X = (Y, y : X → Y), U_Y = (Z, z : Y → Z), c = x ; (Λ_{U_Y}(y ; z) ; π^{U_Y}_{(Y,1_Y)}), d = β^{D_X}_{c,(X,1_X)} : a ⇒ b with b = c[X, 1_X] written out, and T = β^Δ on the 2-cell body d at (A, 1_A). The control is c₀ = x ; y. Results:

1. **Open.** T and id_T are typed by BREP, for c and for c₀.
2. **Minimal closure (`closeIn`).** c₀ passes. For c, T is rejected, and so is Λ_Δ(d), the abstraction on the same body. Closing succeeds and reopens to the open term, and the seven non-length conjuncts of Λ's closed side condition hold. The rejection is attributed to the closed checker's check of the stored index (inferred, not isolated from the other guards of `CheckWith`'s binder rule): there the closed inner β's target R is not the closure of b. The same holds over (A, X, x) as a context: same erasure, different closed terms. This is the 1-cell mismatch that J₁ repairs (`LiftParallelJ`), now inside an index.
3. **Index repaired by hand.** If the stored body's declared target is R, the erasure is unchanged. Λ_Δ(d) and T are then accepted. T's returned type is ill-formed, though: both of its faces are rejected, and id_T is rejected.
4. **Where it fails.** T's source face (Λ_Δ d ▹ π) ∗ β_b ends at β_b's own target. Its target face β_a ∗ d[σ] ends at d[σ]'s target. These are two closed terms erasing to b[σ], distinct from each other and from b[σ]'s minimal closure. Each is forced by a head's own output rule. Rewriting T's type by hand fixes one face or the other, never both. The rewrite replaces the generated Λ_Δ(d) by the repaired head, which a declaration over P can name, and the copies of b[σ] by d's target, which needs the formal slots.

So the response's Q1 negative holds for `Binder/Lift`'s output rule (`resM` relifts the erased output, nested bodies are reclosed minimally, and declarations are heads over P). One instance is checked. The general claim, for all prefixes and all insertions, rests on the response's scope argument, which I checked and agree with. The script reproduces its 64-prefix calculation.

**New defect (S79, owned by CCB).** `liftSig` breaks presupposition (Γ ⊢ t : A implies Γ ⊢ A): the hand-patched T is accepted at an ill-formed type. The generic binder rule never checks `bres` (for any signature); presupposition is a per-signature law (`HeadOK`, `PresupLaws`), and `bsideᶜ` checks only scope (`scTy?`), so nothing in `liftSig` enforces it. Whether open BREP satisfies presupposition is argued, not checked in Agda. `liftSig-laws` (substitution) is unaffected. Any repair below must restore presupposition.

## 2. Repairs and their costs [argued; none is encoded yet]

The obstruction needs three things together: outputs recomputed from the erasure, reclosure of nested bodies by shortest prefix, and declarations that are heads over P. Three repairs:

**(R-a) Declarations over the formal slots.** A declared target may take parameter arguments from the output scope P ⧺ (argument slots). The index stays closed data, the output is still a function of the index with the arguments as bound variables, so formers stay heads and `head-laws` applies. The change is local to `Lift` (target grammar, `use`, `refsOK`), and `Lift` stays generic in 𝕊.

This alone does not fix §1. The two forced ends come from the inferred types of β_b and d, and declarations in T's own index cannot change them. Their own indices would need declarations too. d's output projection needs parameters (A, Y), which are not a prefix of d's scope (A, X, x, Y, y). So R-a must also allow parameter lists that are arbitrary lists of scope terms, not prefixes (call this R-a⁺). With R-a⁺ every output occurrence is declarable. The translation then has to choose consistent declarations, recursively through every generated head. That is a large target list per head, and the consistency is an inductive problem that is not yet solved.

**(R-b) Outputs from the stored closed data (no reclosure).** A former's output is computed in closed syntax from its stored index. Copies of the body and its faces are the stored closed terms instantiated at the arguments. Generated occurrences (β at the faces, Λ of the body, the projection) get closed indices built from stored sub-data. Then β_b's target and d[σ]'s target are both b_stored[args], because checking the index once made d_stored : a_stored ⇒ b_stored. They agree by construction, and outputs are well-formed by construction, which also fixes the presupposition defect. Formers stay heads, since the output is a function of the closed index.

This is CaTT's own discipline: substitution acts on arguments and nothing is ever reclosed. It is the "kernel alternative" already recorded under step B (audit §3.7). Cost: `resM`'s generic "reopen, then relift" is replaced by closed-syntax outputs per former (BetaCyl, η's cylinder, Λ on cells, cone, laws). The generic route can be kept by lifting with a dictionary from erased stored subterms to their closed forms, instead of positional targets, but that still needs a proof that every generated occurrence finds its entry.

Under R-b, (b′) reduces to translating each stored body by induction, plus comparisons at meetings. The companion's J_k (comparisons §3) supplies those for typed parallel inputs in every dimension. Argued, not checked.

**(R-c) Restrict β on cell bodies.** Keep `Lift` and give up closed β on 2-cell bodies and above. The analysis's positive fragment (β on maps, η up to 2-cells, Λ in all dimensions, laws, DES, cone) then translates. The kernel has β on cell bodies of every dimension and uses them (`BrepLamFun`'s F and FI, the ∀-clause laws), so closed BrepCoh would lose those constructions.

**Comparison.**

| | Fixes §1 | Presupposition | Generic in 𝕊 | Cost |
|---|---|---|---|---|
| R-a | no | no | yes | small change to `Lift` |
| R-a⁺ | yes, if a consistent choice exists | no | yes | large target lists; open consistency problem |
| R-b | yes, by construction | yes | per former, or via a dictionary | closed outputs for each former |
| R-c | by exclusion | no | yes | loses β on cells |

On this evidence R-b is the repair to formalize. It is now encoded by dictionary lifting and checked on §1's example (§5).

## 3. The comparison companion and Q2

- **J_k in every dimension (§3).** This needs two typed parallel terms with equal erasure, and uses β_k and map η. Our J₂ (`LiftParallelJ2`) is another construction, from η on 2-cells. They agree on hypotheses.
- **Q2 negative (§4).** It is checked at argument level. In the grading model map η has grade ±1, Λ on a 2-cell takes its body's grade, a DES inverse negates it, and the other rules have grade 0. The companion's κ uses η⁻ once, and the variable recipe j uses none, so |κ| = −1 ≠ 0 = |j|. κ here is our `LiftNestedRepair` κ, and j is our J₁. **No 3-cell connects them, even openly.**
- **Does it matter for us?** Nothing we use needs uniqueness. (b′) asks for existence of a translation. (c′) constructs comparisons per pair. κ and κᵃ were already recorded as different terms. What the result rules out is reading this translation as canonical up to contractible choice: closed syntax does not present the open theory "up to unique comparison" by this route. Any future claim of that kind (for example, that closed and open BrepCoh are equivalent as ω-categories through the translation) would need a different argument. The grading also suggests (my reading, argued) that BREP derives no triangle law relating β and η. That would be harmless, since invertible β and η already make Λ an equivalence of homs.

## 4. Edits made by the response commit

The response commit 8ede3f17 edited `closed-binder-comparison-verification.md` §4 and §5 and the S79 row. Those edits are kept. Links now point at `answered/`. Its §4 item 1 says J_k for arbitrary k uses β on k-cells. That is right for the companion's construction, but in our kernel β on 2-cell bodies is exactly what fails to close (§1 above). So the companion's J_k is available in closed syntax only after a repair such as R-b. In closed BrepCoh as it stands, J₂ comes from η on 2-cells (`LiftParallelJ2`).

## 5. R-b encoded (2026-12-22, CCB)

`Binder/LiftB` is `Binder/Lift` with one change. A former's output is lifted with a dictionary of the closed occurrences stored in its index (every bnd and coh at depth 0 of the entries). An output occurrence whose open form is stored is written as the stored closed term, renamed to the current scope, instead of being closed again. This covers copies of the body and its faces, and occurrences inside generated telescopes (β at the faces, Λ of the body). Declared targets keep priority. Formers are still heads, and `liftSigB-laws` is proved by `head-laws` unchanged. It is generic in 𝕊, so it applies to every former whose output recloses a term.

Checked by refl:

- **The §1 example (`Binder/LiftBExamples`).** The closed term is §1's hand-repaired one: the stored body's declared type is its actual closed type R. Under `LiftB`, Λ_Δ(d), the 3-cell T and id_T are all accepted, and T's two faces are typed and meet. η and η⁻ on the 2-cell Λ_Δ(d), with the index repaired the same way, are accepted together with their identities. Under `Lift` both are rejected. The control c₀ = x ; y passes under both. The plain minimal closure of T is still rejected, because its stored index is ill-typed. So the translation's obligation under R-b is to store each body at its actual closed type.
- **Regression (`Binder/LiftBRegress`).** `LiftB` and `Lift` give the same verdicts and the same types on ten earlier closed BrepCoh terms, accepted and rejected, including ones with declared targets: the LiftMixedLaw chain, mixR, lawL₂, J₁ with its negatives, the ∀-branch J with its negative, and J₂ with its negative. Declarations come first because reuse would otherwise replace a declared head (observed while developing; not pinned by a committed check). For four of the accepted terms (the chain, mixR, lawL₂ and J(N,N)), acceptance under `LiftB` follows from equal results with `Lift` together with their source modules' checks.

Still open:

1. **Presupposition for `liftSigB`.** Every output is well-formed when the index is: argued, not proved. The closed type is built from stored, checked terms, but generated heads still need their own indices to check.
2. **The translation under R-b in general.** Store each translated body at its closed type, then insert J_k at meetings (comparisons §3 supplies J_k for typed parallel inputs). Argued, not checked beyond this instance.
3. **Ambiguous dictionary.** Two stored closures of one open term are ambiguous. The lookup takes the first, and reusing whole coh terms first is what resolves this example. A canonical choice, or a proof that it does not matter, is needed.
4. **Nested references.** `rnTm` does not enter a stored occurrence's own telescope. A hand-written index whose nested telescope mentions the index's entries would keep stale references, and `scTm?` does not check bound variables. Terms produced by `Lift` have closed nested indices, so this is not exercised. It needs a guard or a proof.
5. **Moving to `LiftB`.** Whether `LiftB` should replace `Lift` throughout: every earlier closed module agrees on the ten terms tested, and the others are not re-run.

## 6. Presupposition for `LiftB`: tests, a counterexample and two fixes (2026-12-22, CCB)

- **Corpus (`Binder/LiftBPresup`).** All 15 closed BrepCoh terms of the earlier modules have well-formed types under both `Lift` and `LiftB`. For each face, the closed checker's type equals the type below, recursively.
- **Counterexample, and fix 1 (`Binder/LiftBArgs`).** Over (A, X, x, Z), take the β on T′ = ∀(V, v : U → V).V with body g ; v at (U, 1_U), U = ∀(Y, y : A → Y).Y. Store the index with U closed over all four variables (U₄) and g as the Λ with declared target U₄. The erasure is unchanged. When only the output reused stored terms, this β was accepted at an ill-formed type: the output pasted the stored body through U₄ against an argument typed at the minimal closure. So `LiftB` lifts the argument telescope with the same dictionary. That β is now rejected.
- **Fix 2.** At the model (U₄, 1_{U₄}) the β was still accepted at an ill-formed type: the generated projection was closed over the minimal prefix (A), where U₄ cannot be reused. So `LiftB` closes a generated occurrence over at least the parameters its reused subterms need (`needRU`, from the largest parameter reference in the stored term). Now it is accepted with a well-formed type. `Lift` rejects it.
- `LiftBExamples` and `LiftBRegress` still pass by refl after both fixes.

Presupposition in general was the stored-outputs prompt, now answered (§9; [prompt](../archive/conjectures/answered/closed-binder-stored-outputs-prompt-2026-12-22.md)). In-house proof attempt: CCB, continuing.

## 7. Presupposition for (Stored): reduction to one commutation property (proof attempt, 2026-12-22, CCB)

The argument below is not checked in Agda.

**Notation.** Fix a closed former occurrence with a type-checked stored index I, and let D be its dictionary. Write L_D for lifting with D: open syntax over (P, own variables) to closed syntax over the same scope. The argument telescope is L_D(bargs ‖I‖) and the output is L_D(bres ‖I‖). L_D is homomorphic on ⋆, arrows and coherence terms. Coherence data are binder-free and are copied. At a binder or coherence node, L_D either reuses an element of D or recloses the node.

**Reduction.** Suppose:

- **(P_open)** The open system satisfies presupposition. So every node o of bres ‖I‖ is openly typed at its expected type: for a coherence, the context entry substituted by its arguments; for a binder, its argument telescope instantiated.
- **(★)** For every node o occurring at depth 0 in bres ‖I‖ or bargs ‖I‖, the closed type of L_D(o) is L_D(open type of o).

Then the closed output is well-formed.

At a coherence node coh_{Γ,A}[o₁…o_n], the open check gives type(o_i) = Γ_i[o⃗]. Apply L_D: it commutes with substitution into binder-free coherence data. So L_D(Γ_i[o⃗]) = Γ_i[L_D o⃗], and by (★) that is the closed type of L_D(o_i). Binder nodes are the same with the argument telescope in place of Γ, and that telescope is itself an L_D-image by (★) applied one level down. Induction on the open derivation of well-formedness finishes it.

**When (★) holds.** There are two cases.

- **o is reused, L_D(o) = s ∈ D (renamed).** The closed type of s was computed when the index was checked. It is built from closed terms of the index's type entries, all of which lie in D. L_D(open type of o) reuses those same terms if every lookup on the way finds them. That requires **(U)**: whenever two elements of D have the same open form and L_D actually looks one of them up, they are equal. Lookups are top-down, a node before its arguments, so a stored term inside a larger reused term is never looked up on its own. §1's repair contains two closures of U_X's open form, both inside larger reused terms, which is why it works.
- **o is reclosed.** Its closed type is computed by its own head, from its own index I′. I′ is L_D applied to o's open index, with dictionary D′ (the stored pieces of I′). (★) at o needs **(I) inheritance**: L_{D′} and L_D agree on o's open output and argument telescope.

  Every stored piece of I′ is an L_D-image, so the two liftings make the same reuse decisions on terms built from them. Terms that neither dictionary contains are reclosed by the same minimal rule. One point needs care: the parameter prefix of a generated occurrence (`needRU`) depends on the dictionary. It is computed from the reused terms inside the occurrence's own telescope, and those lie in D′ as well, so it agrees. Hence (I) holds whenever (U) holds for D and D′. This is argued, not checked.

**Conclusion of the attempt.** Presupposition for (Stored) follows from three conditions:

- (P_open);
- the dictionary condition (U), at every former occurrence;
- (★) for templates whose nodes are copies of stored terms or generated from them. BREP's templates are of this form: body copies, faces, and β, Λ, π, ∀ built from them.

(U) is decidable and local to the index, so it can be imposed as part of the side condition, as coh's side condition is. The (U)-violations in K3 and in §6 are what the two fixes removed. Without fix 1, the argument telescope was not an L_D-image. Without fix 2, a reused term could not be renamed into a too-short prefix, so a node that should have been reused was reclosed.

**Next steps (CCB):**

- encode (U) as a conjunct of `bsideᶜ` in `LiftB`, and re-run the corpus;
- test (I) on a generated occurrence whose telescope reuses a term with a large parameter need;
- open presupposition (P_open) for BREP is not proved in Agda either, so a full proof needs it first.

## 8. Check of the outbox prompt; (U) is necessary (2026-12-22, thread "Verify coherence for homwise Steiner diagrams")

- **Counterexample [Agda, `Binder/LiftBAmbig`, by refl].** Over (A, X, x, Z), store Δ = (V, v : U₄ → V, w : U₀ → V), weight U₀ and body 1_{U₀} ; w. The index is well typed, and `LiftB` accepts the β at (U₄, 1, 1) at an ill-formed type. The lookup writes w's source as U₄ in the argument telescope, while the body is reused whole. So `liftSigB` breaks presupposition in its present form, and §7's (U), or something like it, is needed. The index violates (U). The control, with one closure of U, behaves.
- **A direct guard.** Adding to `bsideᶜ` that the generic output type-checks over the generic argument telescope (`HeadOK` of `Binder/Heads`) gives presupposition by construction, if the recursion through generated heads terminates. It does not say which indices pass, so the translation still needs (U) or a positional rule. Not tried.
- **Prompt repaired.** Its question 1 was refuted by this example, so it now asks for a rule and side condition, with (U) and a positional rule as candidates. Tags, the cone rule, marks, traversal order, scopes and declarations are now defined. The prefix rule is stated as `needRU` computes it. The old item (c), nested telescopes mentioning the index's entries, was impossible as worded: opening the index puts a free variable in the nested index, whose side condition requires it closed. This settles §5 item 4 on paper.

## 9. The stored-outputs response: Stored is dropped, Position is encoded (2026-12-22, CCB)

The response ([analysis](answered/closed-binder-stored-outputs-analysis-2026-12-22.md), [translation](answered/closed-binder-stored-outputs-translation-2026-12-22.md), [checks](answered/closed-binder-stored-outputs-check-2026-12-22.py)) passed an independent check at argument level (`../archive/reviews/closed-binder-stored-outputs-2026-12-22.md`). Its finite checks pass here too.

- **Stored with (U) fails [Agda, `Binder/LiftBUnique`, by refl].** This is the response's §1, over (A, X, x, Z, f : U₄ → A). Map β on (Y, y : A → Y) has weight U₄ and body f ; y, and is taken at (A, 1_A). The index is typed. It is the minimal closure with U₀ replaced by U₄, so U₄ is its only closure of U and every lookup is unique (the check covers U₀ and U₄). `LiftB` accepts the β at an ill-formed type, because the generated projection comes out of U₀. So no dictionary condition repairs `LiftB`: §7's (I) fails at a unique lookup. The clash rule tried before the response (reject on two closures of one open form) also rejected §1's motivating 2-cell example, whose index holds two closures each of ∀ and of a leg. That rule was dropped.
- **Position [Agda, `Binder/LiftP`].** This is `Lift` with one change. When the index is reopened, a stored closed occurrence that is not the default closure of its open form becomes a *code*, coh (⋆, …, ⋆) ⋆ args, which stands for its head. Default means that lifting it again in its own scope gives it back. Equal heads share one code. A code is never typable, and substitution acts on its arguments only. So BREP's open template copies each index position literally. Its syntactic tests, the body's type against W → X_j and the η input's against W → ∀Δ, compare closed terms. These are the response's two endpoint tests. Closing again decodes codes, and generated heads are closed over the shortest prefix their data, codes included, refer to. Formers are still heads, so `liftSigP-laws` is `head-laws`.
- **Checks under `LiftP` (by refl).**
  - §1's β is accepted with a well-formed type, as the response says Position does.
  - K5 (`LiftBAmbig`'s β at (U₄, 1, 1)) is rejected. The control behaves.
  - Both earlier presupposition counterexamples (`LiftBArgs`) give `LiftB`'s verdicts.
  - The ten-term regression gives the same verdicts and types as `Lift`, and the five typed terms are typed.
  - The 15-term corpus is well-formed.
  - The 2-cell example (`Binder/LiftPExamples`) gives `LiftBExamples`' 35 verdicts: Λ_Δ(d), T, id_T and η/η⁻ on the 2-cell are accepted, and the plain minimal closure of T is rejected.
  - The first five checks are `Binder/LiftPChecks`.
- **Limits of the encoding.** It is Position *without declarations*. Declared heads are still accepted by `Lift`'s erasure test, which the analysis (§3) shows is unsound for presupposition: declare only the middle object of map β's composite. Its exact local equations (§4) are not encoded. Only own entries are coded, so the closed-equality reading of the endpoint tests covers own entries, which are the tag entries the tests read. The default test (re-lifting gives the occurrence back) agrees with Position's literal copy on own entries, and it treats general (P, ρ) closures as opaque. A code carries no marks, so an opaque marked occurrence at a position whose mark the side condition tests reads as unmarked. Inside a default occurrence, any non-default occurrence in its telescope makes it opaque as a whole, which is the intended reading.

**Open, owned by CCB** (the reviewer's gaps, §6 of the review):

1. Variables declared `inv`. The response assumes unmarked variables, and its demanded-mark cut stops commuting with substitution otherwise. The review sketches a repair.
2. FULL, SUB and BREP at general diagrams are outside the response's signature.
3. Declarations: done in `Binder/LiftPD` (below).
4. The general translation. Encode the factorization lemma and the operations of the translation's §3 over `LiftP`. Its parameter contexts are general (P, ρ), which closed syntax already allows. Only generated heads use prefixes.
5. Whether closed binders replace the open formers. See the S79 row.

**Declarations [Agda, `Binder/LiftPD`, `Binder/LiftPDChecks`, `Binder/LiftPDExamples`, refl] (2026-12-22, CCB).**

- **§3's counterexample.** Take map β on (Y, y : A → Y) with weight A and body y, at (X, x). Declare only the middle object of the composite to be U₄. The declaration is well typed and has the same erasure. `LiftP` accepts this β at an ill-formed type.
- **The fix.** `LiftPD` adds §4's condition to `LiftP`'s side condition. By the analysis's exactness argument (on paper, not in Agda), §4's record equations hold exactly when two things type-check: the generic argument telescope as a context, and the generic output over it. Every head is typed from its own label. The guard decides this with the kernel's checker (`CheckErased`). The recursion through the output's heads is cut by a tower: level n's guard checks with level n − 1's checker, and level 0's rejects. The kernel signature is one fixed level, N = 16, for every occurrence.
  - *Soundness* needs the levels to be monotone. Level n implies level n + 1 by induction, since the checker uses the side condition only as a Boolean premise. This is argued, not proved here. Given that, an interface that checks at level N − 1 checks in the kernel's own signature.
  - *The cost of the cut:* a term whose heads must nest more than N levels deep is rejected, never accepted wrongly.
  - A first version used a level that grew with each index. Its review showed that this checked nested heads at a level other than their own, so it was replaced.
  - Formers are still heads, by `head-laws`. That is the substitution laws only; the guard's soundness rests on the argument above and the tests.
- **Checks.** Under `LiftPD` the middle-object β is rejected, also at levels 17 and 24, so the rejection is not a cut-off. Its declaration U₄ is typed and has the default head's erasure. The same index with the declaration on an unused later target is accepted with a well-formed type. Every `LiftPChecks` list holds unchanged: the response's §1, K5, `LiftBArgs`, the regression against `Lift`, and the 15-term corpus.
- **Guard only with declarations.** The guard now runs only on formers with declarations (m > 0). Without declarations, the analysis's §2 ("Default instances") proves presupposition from the endpoint tests and index typing, on paper. §2 needs the endpoint tests to compare closed terms. `LiftP` codes only own entries, but that is enough. The open side condition `S.bside b y Δ` receives only the reopened own telescope (`Signature.bside : B → Nat → Ctx → Bool`), where P's entries are the variables var 0 … var (p − 1) and their types are not passed. So the tests never read P's types. Evidence for the m = 0 case: the previous `LiftPDChecks`, which guarded every former, kept every verdict, so the guards of the m = 0 formers met there passed. `LiftPChecks` itself checks only that the top-level types of the 15-term corpus are well-formed. The 2-cell β/η example (`Binder/LiftPDExamples`) has no declarations, so its 35 verdicts are `LiftP`'s; the guard does not fire on it. Guarding every former made that example exhaust a 13 GB heap, through re-checking the heads generated inside heads.
- **Cost.** One run each: about 11 minutes for `LiftPDChecks` (8 in an earlier run, under a different machine load) and 3 for `LiftPDExamples`.


## 10. The translation with variables declared `inv` (in-house repair, argued, 2026-12-22, CCB)

The translation's factorization lemma (§2 of the companion) assumes unmarked variables. At a position whose mark is demanded, it keeps the outer operation even when the term is ambient, and its argument uses that variables have no intrinsic mark. The kernel allows variables declared `inv`, and the review (§6.1) notes that naturality then fails. Take a demanded position holding an `inv` variable v. Before substitution there is no operation to keep. After a substitution u, u(v) may be an inverse application, which the lemma would keep, so the pattern changes.

**Repair.** With `inv` parameters available, cut every demanded ambient position, not only those headed by a variable. Such a position becomes a hole whose top variable is declared `inv`; its faces stay unmarked, as before. Its value is the actual term, which is marked because the position is demanded in a typed input. Whether a subtree is ambient, and whether its position is demanded, are both read from the retained structure above it. Substitution preserves both, so the cut pattern is unchanged under substitution. The mark requirement then holds by the hole's declaration. Substitution instances of marked terms are marked (typed substitution checks the marks of `inv` parameters), so the witness factors after substitution too.

**Solving equations.** Suppose an equation p = t has p flexible and declared `inv`. Then t must be marked in the pattern, not only in the witness. Pass the demand into t by the mark rules, which are syntax-directed on t's rigid root:

- a coherence passes it to its specified marked inputs;
- Λ passes it to the instantiated body;
- an intrinsically marked former (a law, an inverse, a pair member) stops it;
- a flexible variable q reached by the demand is declared `inv`.

The witness justifies each step. The value of t is marked, and its root is t's rigid root, so the demanded sub-values are marked as well. Declaring q `inv` keeps every earlier typing step valid, because marks only add premises at demanded positions. Every decision reads the pattern alone, so naturality is kept. A variable-to-variable equation with one side `inv` declares the other side `inv`. Termination is unaffected: marks only grow, finitely, and no variable is added.

**What this changes.** The parameter contexts P may now contain `inv` entries. Closed syntax allows this already, since an index entry carries its marks (`▸[ ms ]`) and the arguments ρ are checked against them by typing. In particular, the response's remark that "the construction does not need marked free variables in P" is replaced: the construction uses them exactly at demanded ambient positions. Status: argued, not checked. The Agda translation, still open, should encode this version of the lemma.

**Check (2026-12-22, `../archive/reviews/closed-binder-marked-variables-2026-12-22.md`).** Right for the response's signature. It does not extend to the kernel's mark rules: (INV-fac) and others have alternative premises, and then no strict translation exists with marked data over parameters declared `inv` (Proposition, §2 there). Proposed instead: type the stored data up to marks and check the marks at each occurrence. The lemma then ignores demands altogether.

## 10a. Every earlier closed suite under the full positional rule (2026-12-22, CCB)

The seven earlier closed example suites are now checked under `LiftPD`, in copies `Binder/LiftPR*` that differ from the originals only in the signature used for checking. The terms they check are still built by `Lift`'s closing constructions (`LiftClose`, `LiftNestedRepair`, `LiftForallCmp`, `LiftCmpTm`, `LiftClauseAssembly`), so this shows that `LiftPD` accepts `Lift`'s closures with the same verdicts. It is not yet a run of a translation into `LiftP`, which is the next item (S79). The suites are: BREP (`LiftExamples`), nested telescopes, FULL, SUB, the comparison composites, the ∀ comparisons and the comparison terms. All their refl checks pass. Two fixes were needed:

1. **Copies take their declaration slot (`LiftP`).** A copied opaque occurrence (a code) is an occurrence of the output's traversal, as in the analysis's §2 item 3. So at depth 0 it consumes the next target. A placeholder leaves it alone. A declared head replaces its head and parameters when the erasures agree. Its inherited parameter arguments are not traversed. Before this fix, a declaration meant for the ∀ after a copied weight went to the weight's slot. That was found by the composites suite: f : Sc → S′c came out as Sc → Sc.
2. **Declared formers skip the default endpoint tests (`LiftPD`).** With declarations, the endpoint tests against the default heads do not apply, because a declaration replaces the default. For example, η at Sc tests its input against the default ∀ S′c. So for m > 0, 𝕊's test is read on the erasure (`LiftP.bsideᴱ`, "check erasure before instantiating"), and the exact guard decides the rest. Formers whose index declares no head (m = 0, or placeholder targets only) keep `LiftP`'s positional test. A first version keyed this on m > 0, so padding a default index with a placeholder moved it to the erasure-read test. The independent review found this, and `LiftPDChecks.padded` now checks that padding `LiftBArgs`'s terms with placeholders keeps their verdicts (β4 stays rejected). One case is not yet tested: a former that declares a head and whose ambient data has an unused hidden parameter argument equal to a bound sort (analysis §2, the warning about testing independence only on erasure). The guard's context check should reject the out-of-scope reference that results. CCB owns adding this control (S79).

The guard's coherence side condition is now a parameter (`LiftPD.TowerWith`), so the SUB suite's guard uses SUB's own condition. `LiftPDChecks` still rejects §3's middle-object example after both fixes.

## 11. Marks: §10 fails for the kernel's rules; marks checked at the occurrence (2026-12-22, CCB)

**§10 is right only for the response's signature.** The independent check (`../archive/reviews/closed-binder-marked-variables-2026-12-22.md`) confirms §10 when every mark rule passes a demand down as a fixed conjunction. It also shows that §10 fails for the kernel.

- **Counterexample.** (INV-fac) has alternative premises. The body (a ⊗ (b ▹ h))⁻ˡ, with h bound, is well formed when a is `inv` or when b is `inv`. Over Γ₁ (only a marked) and Γ₂ (only b marked), the two abstractions become equal after the renamings from the context marking both.
- So a strict translation must give them one label (P, D*). P can mark neither variable, so D* is not marked over any P with `inv` entries. The same happens for (INV-fac) against (PS-fac), (OBJ-k) and (OBJ-seg), and for (OP-ps).
- I agree with the review's proof. Choosing the first premise that holds reads the witness, and a substitution can change which premise holds first.

**The review's repair.** Type the stored data D* over P *up to marks*, with no mark entries in P. At each occurrence, check the marks of the instantiated data D*[ρ⁺]. (An earlier version of this note added "or equivalently a monotone formula in the marks of the arguments". That is false for the mark hooks (FULL-mark) and (SUB-mark), which read whether an argument is a composite ending in ι, not its marks; see `../reviews/rocq-kernel-design-closed-binders-2026-12-22.md` §4.) The factorization lemma then cuts every maximal ambient subtree and ignores demands.

**Attempts to break it.** None succeeded.

1. *A type, or a selector, that depends on a mark.* Chapter 3 states non-collapse: "every derivation of `inv` ends in (COH-inv), a mark, or a rule with a marked premise". I searched spec/ for a mark used other than as a premise and found none. The marks that do appear are premises: (SUB-cons) accepts iff the tail is `inv`, Tr_n over marked generators asks σ for `inv` derivations, and FULL's head marks. Every mark dependence is therefore a monotone premise, and deferring it from the label to the occurrence changes no type. A future rule with a negative mark premise, or a type computed from a mark, would break the repair. That is a design constraint to keep.
2. *Stability under substitution.* Marks are stable under typed substitution (the MarkSub results for MarksBG), and D*[ρ⁺][u⁺] = D*[(ρu)⁺]. So a checked occurrence stays checked, and the monotone formula is stable.
3. *Heads.* `head-laws` needs the side condition to read only the closed index, and the label part still does. The occurrence check is a premise on the arguments, like coh's argument typing. In the formula form it generalises the arity's per-entry marks (a conjunction) to a monotone formula over the entries. That is the real cost: a closed head is no longer valid once and for all, because its validity has a decidable, local condition on ρ. The alternative is to give up strict commutation for bodies whose marks rest on alternative premises, which brings comparison cells back for exactly those bodies.
4. *Index typing.* The kernel types an index with `checkTel`, marks included. An index whose stored data use a mark premise on a parameter, for example an inverse of a parameter, would then fail to type. So the repair needs index typing up to marks, a second mode of the checker in which a missing mark is not an error, plus the occurrence check. `LiftPD`'s guard would run in that mode too. This is a kernel change and is not encoded.

**Status.** §10 is refuted for the kernel. The review's repair survives the four attempts above, on paper. Encoding it (index typing up to marks, the occurrence check, `LiftPD`'s guard up to marks) is open, owned by CCB. Bound variables declared `inv` are also open (review §4: the declaration exemplar Λ(p_l ; x) for a marked x is not `inv` by any rule), as is evidence at premises.
