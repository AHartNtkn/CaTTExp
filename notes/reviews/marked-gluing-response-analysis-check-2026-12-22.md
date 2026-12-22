# Check of the marked-gluing response: the analysis and Part III (descent)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11. Subject: `homotopy-canonicity-marked-gluing-analysis.md` ("A" below) and `-descent.md` ("III"). Parts I and II are checked in `marked-gluing-parts-1-2-check-2026-12-22.md` and are used here as input. By argument; nothing was run.*

## 0. Verdict

> **Corrected 2026-12-22** (`desc-lax-index-cell-check-2026-12-22.md`). The claim below that the response holds under all the corrected rules is wrong for former 5. The corrected wording allows any lax cell over an unmarked index cell of dimension ≥ 2, which is unsound. Part III's proof uses pseudo-natural cells there, so the verdict stands with the additional reading (R4′) of that review.

**No gap found, at argument level, for formers 1–8 under the corrected rules.** With the check of Parts I and II, this gives the marked form of canonicity for the prompt's theory T, relative to the inputs those parts use. It does not yet give C5⁺ for the kernel; §6 lists what is between the two.

| Target | Verdict |
|---|---|
| Full with bodies whose objects depend on the point (A §4) | **Holds.** The base test is in the formula, and the displayed objects are transported, not only the test. One step is easy to misread as circular; it is not (§1.3) |
| One carrier suffices in the span translation (A §5.1) | **Holds.** Every generator is in the corrected grammar. The kernel does not need the encoding, since it has several sorts (§2.4) |
| The diagram signature and prescribed ends (A §5.2) | **Holds, and depends on the corrected target condition** (§3) |
| The match with β_σ (A §6) | **Holds.** It is the replacement proof of `kernel-soundness.md` §36.2 in normalised coordinates (§4) |
| Corrected rules | **Holds under all of them.** Descent is right only for the corrected former 5; the response does not say this for *objects* (§5) |

Readings that should be written down when the response is filed:
- **(R1)** In former 5, the cell of the family over a marked index cell of dimension ≥ 2 is the distinguished one (§5.1).
- **(R2)** "Structure maps" in the limits of former 4 include precomposition with a map between fixed objects (§3.1).
- **(R3)** "Compatible with cocartesian lifts" in former 5 means at distinguished cells of every dimension, not only at arrows (§5.3).

## 1. Full with point-dependent bodies

### 1.1 The two questions from the check of §35.7

`core-marked-gluing-check-2026-12-22.md` §6 asks for two things.

- **The base test.** It is there. The displayed part of any sub-object is S′ ×_{GX} GB, where B is the *syntactic* Full. For Full, A says that the predicate has "the base test included", and the displayed test is run only where the base test holds. So the degenerate u over ⌜g⌝, with g tower-only, is excluded: ⌜g⌝ is not in GB, and in the marked presentation ⌜g⌝ is not joined to ⌜1_p⌝.
- **The displayed objects.** They are transported. The induction is on term formation, and its assertion is that the output *objects* of a head are carried by equivalences. A applies it "first to the syntactic test, then to the joint test on displayed representatives". The text for the displayed half is short ("the identical proof in the fibres on prescribed faces"). §1.2 writes it out.

### 1.2 The displayed transport, written out

*Claim.* Let ê : ŷ ≃ ŷ′ be an equivalence of glued data over e ∈ D, and Φ(y) an object former of T. Then there is an equivalence of displayed objects Φ̂(ê) : Φ̂(ŷ) → Φ̂(ŷ′) over the syntactic transport Φ(e). For every term c(y), the displayed ĉ(ŷ′) is the conjugate of ĉ(ŷ) by Φ̂(ê) and displayed cells over cells of D.

*Argument,* by recursion on the head. Each displayed object has a universal property over its specified syntactic output (A §§2, 3; III §§2, 3).
- Limits, colimits, residuals, free shapes: the universal property at ŷ′, applied to the cone of ŷ transported along ê, gives the map over Φ(e). Relative uniqueness gives the inverse laws.
- Tensor: ê is an equivalence of the oriented category of triples, and its base part is a path in E_D. The slot action needed is the one along D.
- Initial algebras: ê changes the displayed signature by equivalences. Displayed algebras over M(y) and M(y′) correspond by pullback along the strong map M(y) → M(y′) (A §3, last item).
- Full(B(y); z. c(y, z) inv): a displayed point ẑ over z passes when c(y, z) ∈ D and ĉ(ŷ, ẑ) is an equivalence. By recursion for B and c, ĉ(ŷ′, B̂(ê)ẑ) is a conjugate of ĉ(ŷ, ẑ), over the conjugation downstairs. So B̂(ê) carries passing points to passing points, and the same holds for ê⁻¹. Both parts are full, so the restriction is an equivalence. ∎

**Marks need no induction on evidence.** A cell conjugate by D-cells to a cell of D is in D, by propagation and evidence, whatever put the first cell in D. So the clause of A about transporting the clock's word diagram is not needed for this claim. Only destructors need an argument. A one-sided inverse with its law is a point of the fibre of (– ∘ a) over 1, and that fibre has one point up to D because (– ∘ a) is invertible up to D. Terms contain finitely many destructors, so this is finite.

### 1.3 Is it circular?

There are two places to look.
- *Φ(e) is not a subterm of the body.* The induction is therefore not on the derivation of the body. It is a recursion on heads that constructs Φ(e) and Φ̂(ê) together, and at each head it uses only the transports of the arguments. That is well founded.
- *Bound models.* The transport of ∀Δ(y).Ψ looks as if it needed Λ of a new body, π_σ followed by the transport of Ψ, whose gluing would need A §6 at a body that is not smaller. A avoids this ("transporting the whole representing package"). By A §6 the object is F(M) up to D, where M is the initial model and F(σ) represents the cones Ψ at σ. The transport is then F applied to the equivalence M(y) ≃ M(y′). A term Λc is transported through c[M], which is smaller. So there is no circle. **This sentence should be added to the write-up;** it is the one place where a reader could go wrong.

### 1.4 Attempts to break it

1. *The prompt's obstruction,* c(y) = (D(y) → ⊤); v. It used ⌜g⌝ ≃ ⌜1_p⌝. In E_D there is no such path.
2. *One dimension up,* with γ : a ⇒ b tower-only and the points ⌜γ⌝, ⌜1_a⌝ of [D², X]. Again they are not joined in E_D, since E_D has D-paths at every level. This was the second failure of §35.7.
3. *A body whose displayed test is stricter than the base test.* This happens for v interpreted by a non-invertible arrow over an identity cell. A displayed point then lies over a ∈ GB and is not in S′. No rule is violated: use needs only the forward direction, and introduction supplies the displayed test, because its premise is interpreted at every displayed point of W.
4. *Introduction at a variable point.* The premise lives in the context extended by w : ⊤ → W. A displayed point of W has a syntactic representative up to D (free comparison at a point, and Part I). The premise substituted there gives both tests. By 1.2 the answer does not depend on the representative.
5. *Two nested Fulls,* with the inner object used as a parameter of the outer body: 1.2 applied twice.
6. *Rightness.* A tower in S′ over equivalences has an equivalence in S as its root, by rightness of S. S′ is full, so the root is an equivalence in S′. For the wide sub-object an equivalence of S lies in S′ together with its inverse, since equivalences are retained at every level ≥ k.

## 2. One carrier

### 2.1 The preliminary signature is admissible

A: d : X → X, points t_*, t_i, and inv cells d t_* ≃ t_*, d t_i ≃ t_*.
- The operations have targets X. The cells run between maps ⊤ → X, so they land in target form.
- No operation is declared inv, so the restriction on sources of inv operations does not arise.
- P_iX = X ×_{d,X,t_i} ⊤ is a finite limit over earlier operations. It has target form, and it is also an allowed source.
- Homs in P_iX are finite limits of cotensors of P_iX. So they have target form even though the grammar names only X(x, y).

### 2.2 The mapping space and the unit

- *Map_A(JY, X) ≃ ∏ Map(Y_i, P_iX).* The images of the named points and the preservation of the two kinds of laws are contractible data. In particular the comparison square of d at ⊤_* is determined by the law at t_*, so the cell d t_* ≃ t_* does not add a loop. On Y_i what is left is h_i : Y_i → X with d h_i ≃ t_i !. At Y = ∅ the space is a point, as it must be.
- *Y_i ≃ P_iJY.* In ∞Cat this is the fibre of d over ⊤_i. That summand is disjoint from the others, and only Y_i is sent to it.
- *The unit inside T.* The proof uses strictness of the initial object, and gluing 1 over ⊤_i with ∅ over the other summands. It then uses pseudo universality twice. The index is discrete, so there are no index cells of dimension ≥ 2 and the hole of §5.1 cannot enter. Base change is along fibrations only: A → ⊤, the glued t_i, and its pullback along d. Every comparison is a universal comparison, hence in D.

### 2.3 From J ⊣ P to the initial object

The appended operations mention X only through the P_iX, so the mapping-space formula holds for structured models. J is fully faithful with right adjoint P. Let I be initial for the appended signature. The counit JPI → I has a section s, by initiality of I. P of the counit is an equivalence, by the unit. So P sends s ∘ ε to an identity, and full faithfulness gives s ∘ ε ≃ 1. Hence Map(PI, Y) ≃ Map(JPI, JY) ≃ Map(I, JY) ≃ 1. I found no gap. All of it is at the level of spaces, which is all that the corrected former 4 gives.

### 2.4 The kernel does not need it

Spec §9.3 allows several sorts, over bases. So for the kernel the vertex sorts can be declared directly. The leg sorts Y_r → Y_e then lie over the legs of the bases. The encoding is needed only for the prompt's single-carrier former. A §5.2 is used in either case.

## 3. The diagram signature and prescribed ends

1. **(R2)** The middle value of a residual, [A_r, X_r] ×_{∏[A_r, X_e]} ∏[A_e, X_e], uses two kinds of maps: postcomposition with a leg X_r → X_e, which is an earlier operation, and precomposition with A_r → A_e, which is a map of fixed objects. The prompt allows "composites of earlier operations and structure maps". The second kind has to be counted as a structure map. In the kernel this is not an issue: the arrows of a limit diagram are arbitrary terms over Δ (spec §9.3).
2. **Restriction to the ends preserves initiality.** Its right adjoint puts X_r := the limit of the successors. I checked the operation at r. The target there is the limit of the successor targets: for ⊤, for finite limits, for homs at compatible points, and for the residual formula (at X_r = X_0 × X_1 it becomes [A_0, X_0] × [A_1, X_1], also when A_r is not A_0 × A_1). So the operation at r exists and is unique. For an inv operation the source has the same property, so the operation is again invertible.
   **This uses the corrected target condition.** With a fixed target P other than ⊤, P_r is not P_0 × P_1 and the right adjoint does not exist. So the result depends on that correction, and cannot be quoted for the prompt as first sent.
3. **Constant directions.** Maps from the constant diagram on M into a span of models Z are Map(M, Z_r) together with contractible data, and Z_r is a model because the parameters are constant there. So the constant diagram is initial.
4. **Full at the apex.** The test is imposed at every vertex of the outgoing cosieve. This is the form that the second reading of Theorem R requires (testing at j alone fails).
5. **Slots.** The squares to which slot functoriality is applied are paths in the mapping spaces of E_D. In the prompt, coherence of the tensor along D covers them. In the kernel this is the (HR) clause of (SLOT-coh), which is an addition still to be made (§6).

## 4. The match with β_σ

Recomputed. With f = q c[M] and κ′ = κ ∘ (ρ_var c[M]) : π_var f ⇒ c:
- β on the cell κ′ gives β_σ(c) ∘ (π_σ · Λκ′) ≃ κ′[σ] ∘ β_σ(π_var f);
- the triangle gives β_σ(π_var f) ≃ π_σ · η_f;
- so β_σ(c) ≃ κ′[σ] ∘ π_σ · (η_f ∘ (Λκ′)⁻¹) = ν_σ(c) ∘ (ρ_σ c[M]) ∘ (π_σ · θ_c).

θ_c does not mention σ. For Ψ = X we have q = 1 up to D, and this is §36.2's formula.
- *q is an equivalence:* π_M q ≃ F(h_M) ≃ 1 by initiality. For the other composite, π_var q π_M ≃ F(h_var) π_M ≃ π_var by ρ and the cone rule, then Λ and η. All of these are in D.
- *The rule for cells of a body* and "graph of an inner object" are kept apart correctly: the graph statement is made only for models and positive expressions. An inner [X, X] is translated as an arbitrary span.
- *No circle:* κ is not interpreted again. ν is obtained from the translation of the smaller body on the graph of the recursion.

## 5. Descent (Part III)

### 5.1 It does not use the hole of spec §9.2

The hole: the rule as written puts no condition on the component E_α over a marked index variable α of dimension ≥ 2. With fibres BN and E_α the generating loop, the glued fibration would force that loop to be invertible (`archive/reviews/marked-gluing-prompt-collapse-test-2026-12-22.md` §4).

- *Semantic side (III §2).* After the downstairs solution is fixed, the remaining data are a strong arrow, over the partially lax colimit S₀, into the restriction of P. They are read off by straightening. A map out of S₀ has an invertible component at α. So III §2 proves the rule **with** the condition, and is false without it: the BN family is not classified by any arrow out of S₀. The condition is a mark, so in the gluing it means "in D, and an equivalence upstairs", which is what the classification needs.
- *Syntactic side (III §1).* The apex family has to satisfy the same premise. The comparison at α is a marked cell of the family, so its translation is marked by the general clause for marks. If the kernel states the condition as an `inv` cell, as proposed, nothing more is needed.
- **(R1) What the response leaves out.** It states invertible comparisons "on positive index generators" for descent of *cells*. For families of *fibrations* it never states the condition at α. Its theorem should be quoted for the corrected former 5 only.

### 5.2 The steps of III

- *Right on fibres iff right on totals.* A tower in U over equivalences of P projects to equivalences of S, so it can be moved into a fibre. On homs, the fibre of U(u, u′) → S(z, z′) over f is a hom of the fibre U_{z′}, by strongness. Holds. The dual statement for L holds by lifting objects and then homs.
- *U → GE right iff U → P right:* P → GE is a base change of s, and right maps cancel on the left factor. Holds.
- *Reflection of the base.* ev₁ : A → 𝒰, with A the full part on right maps, is right: its homs are base changes of Fun(V, W) → Fun(V, D). At the object level the two cancellations of a root arrow lie in homs, where the first step applies. So orthogonality extends the classified arrow from S₀ to S. The variant with fixed domain covers families of maps and cells.
- *Pseudo universality:* L is stable under pullback, and the total map is right, so the pulled-back map is the reflection. Holds, and the response is right that there is no such step for lax colimits.
- *Transitions.* The leg along j → l is the glued comparison into the pullback. It is strong by the clause for cocartesian families. Its squares are marked by the clause for families whose comparisons are all inv. The conjugators are lifts into pullbacks and universal lifts, as in the corrected §32.4. The order is conjugators first, then the filler, so the induction on chains is finite.
- *Localisation (III §3)* uses stability under transport, which is the corrected former 7, and it gives a correct example of why the rule fails without it (the constant diagram at the walking arrow over the interval, inverted at the source only).

### 5.3 (R3) Mixed tests at every depth

III works with strong maps and cells in the sense of the verified lax straightening result, where the comparison is invertible at distinguished cells of *every* dimension. With the test at arrows only, the classification fails by a counterexample in that result. The correction says "compatible with cocartesian lifts". It should say at which cells. The spec's component rule already gives all of them.

## 6. From the prompt's theory to the kernel

These are not defects of the response. The first five are `kernel-soundness.md` §37.2, with what this check adds.

| Item | State |
|---|---|
| Nested sources (PAR) | A §3 and §5.2 use of a source only accessibility and functoriality on strong maps, and PR 1550's check supplies both. The restatement over E_D is to be written |
| Sorts over bases, and fixed objects as targets over a base | The right adjoint of §3 item 2 becomes X_r := B_r ×_{lim B_e} lim X_e, over the diagram of base models. Same argument, to be written |
| `Sub(F; π)` as a target | Not in the prompt. It preserves limits, so §3 item 2 should extend. To be written |
| Marks other than `inv` | §1.2 applies to any mark whose test is stable under conjugation by D |
| (HR) clause of (SLOT-coh) | Needed by A §5.3. Pending with "Settle chapter 8's multimap judgment" |
| Desc^μ at marked index cells of dimension ≥ 2 | The kernel's rule has to be repaired first. Owner "Settle the kernel mark judgment" |

Everything here is owned by "Prove the whole kernel sound", except the last two rows.

## 7. What was not checked

> *The first two items were worked out on the same day in `marked-gluing-rectification-and-nu-coherence-2026-12-22.md`. Both hold; the first needs one repair.*

- The rectification at the end of A §5.3 (Reedy frames over the category of cubes, with degeneracies) was read for its shape only. I checked that it chooses only contractible packages, but not every matching condition.
- The coherence of ν along composites of strong maps (A §6, "compatibility with a further strong map") was checked at the first level.
- The cited statements in "Diagram parametricity" round 6 and "Lax straightening, all functors" round 2 were taken as verified in their own files.
