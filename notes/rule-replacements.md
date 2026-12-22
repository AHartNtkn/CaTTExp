# Two rules replaced: (INV-pt) and (T-hom-pt); and an attempt at (DESC-tr)

2026-12-22, thread "Verify coherence for homwise Steiner diagrams". [Part A checked and in the spec; Part B checked and in the spec]

This note holds two spec edits.
- **Part A** replaces the mark rule (INV-pt) by a second clause of (FULL-mark). It is checked (`reviews/inv-pt-full-mark-merge-check-2026-12-22.md`) and in the spec (§§3.3, 3.7, 6.8), with that check's fix F4: `ps by inv(e)`, and ps evidence at the clause's premise.
- **Part B** replaces the primitive rule (T-hom-pt) by a lemma. It is checked (`reviews/t-hom-pt-lemma-check-2026-12-22.md`) and in the spec (§9.1). No rule that concludes `trunc n` is primitive any more.

Part B uses (INV-pt) in its derived form.

## Part A. (INV-pt) becomes a clause of (FULL-mark)

### A.1 The rule

α is a k-cell between maps L → Z, k ≥ 1, not mentioning x.

```
(FULL-mark)  points:  p : ⊤ → F a composite ending in ι                                  ⟹  c(p) ms
             maps:    c = (x ; α),  inv ∈ ms,  α ps,  h : V → L a composite ending in ι   ⟹  (h ; α) inv
                      where F = Full(L; x. c ms), ι : F → L
```

The clause at points is the present rule. The clause at maps is new.

### A.2 (INV-pt) is derived

Let α be a k-cell between maps W → Z with α ps and Γ, w : ⊤ → W ⊢ (w ; α) inv.
1. Put F := Full(W; w. (w ; α) inv).
2. (FULL-uni) at h := 1_W asks for ((w ; 1_W) ; α) inv. This is the premise, conjugated by a unit coherence. It gives i := ⟨1_W⟩ and ε : ι ∘ i ≅ 1_W, `inv`.
3. (i ; ι) ends in ι. By the clause at maps, ((i ; ι) ; α) is `inv`.
4. Whiskering α with ε gives a cylinder from (i ; ι) ; α to 1_W ; α, and the left unitor gives one to α. All their cells are `inv`. So α is `inv` by (S-conj) (spec §3.9).

Conversely, (INV-pt) gives the clause at maps. ι ; α is pseudo by whiskering, and it is `inv` at a point variable of F by the clause at points. So ι ; α is `inv`, and so is h ; α by whiskering.

The two forms therefore prove the same marks, up to evidence.

### A.3 What changes

| | (INV-pt) | Clause at maps |
|---|---|---|
| Premises | α ps; a mark judgment in Γ, w | α ps; a syntactic match |
| α inv from the point premise | by the judgment, found by search | by evidence, `conj`, with F named in it |
| Restriction at W = ⊤ | needed for termination | not needed |
| Restriction on (INV⇒PS) | needed for termination | not needed: the ps premise is on α, the conclusion on h ; α, and α is a proper subterm |
| Rules that bind a point variable in a mark premise | (FULL-uni) and (INV-pt) | (FULL-uni) only |

- *What is lost.* The judgment no longer finds α inv by itself. A user, or the elaborator, has to write the evidence of A.2. It is a fixed term in α and the evidence for the point premise. So (INV-pt) can stay as the name of a derived evidence form, and the notes that cite it remain correct.
- *What is gained.* The mark judgment does not call itself in a longer context, and the two termination restrictions go. The point premise may now itself be met by evidence, because (FULL-uni) accepts evidence.
- *What is not gained.* The strength is the same. The kernel assumes (P) in either form.

### A.4 Soundness, substitution, decision

- *Soundness.* The objects of F are the points x of L with (x ; α) invertible. So h ; α has invertible components at the points of V. It is pseudo, by whiskering. By Theorem 2.2′ of `invertibility-markings.md` in its full form, it is invertible. This is the argument for (INV-pt).
- *The ps premise is needed.* Take L := [⟦D¹⟧, Y] and α := λ, the universal arrow, which is lax. Then F = Inv(Y), and ι ; λ is not `inv` for the walking 2-cell Y (spec §6.8, example). The defect at θ̂ in `rocq/Descent/FibTrPointwiseCC.v` is the same.
- *The restriction to c = (x ; α) is needed.* For c(x) = x with the mark `inv`, a map into F is not invertible.
- *Substitution.* For σ : Δ → Γ, F[σ] = Full(L[σ]; x. (x ; α[σ]) ms), and h[σ] still ends in its ι. A match stays a match, and ps is stable.
- *Decision.* To judge h ; α: find F from the last factor ι of h, compare the body of F with (x ; α) syntactically, up to the bracketings and identities that (FULL-mark) already skips, and judge α ps.
- *Duality.* D = D_{2,3,…} sends the clause to itself, as it does (INV-pt).

### A.5 The edits [items 1–6 made 2026-12-22; 7 and 8 open]

1. **Spec §6.8.** Write (FULL-mark) as in A.1. Replace "The domain check matters once c may be a map: …" by: "The clause at points checks that the domain is ⊤. The clause at maps applies only to c = (x ; α) with α ps. For c(x) = x, a map W → Full ending in ι is not a point, and judging it `inv` would be unsound." Add A.4's soundness and the Inv(Y) example.
2. **Spec §3.3, "Pointwise detection".** Replace the rule by: "A pseudo cell α between maps W → Z that is `inv` at a point variable of W is `inv` by evidence: (FULL-uni) at 1_W, the clause of (FULL-mark) at maps, and (S-conj). We write (INV-pt) for this derived form." Keep the sentence on why ps is needed. Delete the paragraph on the decision.
3. **Kernel sheet.** §2: delete the (INV-pt) block and its restriction. FULL: the two clauses. The evidence paragraph: one sentence on (INV-pt).
4. **Spec §6.10 (G-abs), §3.9 (GLB).** They cite (INV-pt) by name. No change.
5. **Ledger E26.** Retitle to "(FULL-mark) at maps, which gives (INV-pt)". The soundness check stands, since the criterion is the same. Open item (1), the relative criterion, moves to row 33.
6. **C5⁺.** Row 48 goes away as a row and its content moves into row 33: at the clause for maps, the displayed components are `inv` at every glued point, *by the definition of the glued Full*. So the "glued premise at a point variable" is no longer needed for this rule. What remains is Theorem 2.2′'s criterion in the fibre over the syntactic image. (FULL-uni) still reads its premise over the glued comprehension.
7. **Rocq.** The certificate row for (INV-pt) is not needed. In its place, the row for (FULL-mark) gets a constructor for the clause at maps: F, h ending in ι, the match of the body with α, and a certificate for α ps. There is no generic point, no nested judgment and no W ≠ ⊤ test. `FibTrPointwiseCC.v` still documents why ps is needed. (INV-pt) can be proved there as a lemma, once (FULL-uni) and (S-conj) are encoded.
8. **Native checker.** `full_mark` in `checker/src/check.rs` gets the second match. (INV-pt) was never implemented there.
9. **Surface.** No clause of ≈ reads `inv` (E26 (3)), so nothing changes. The filed and outbox texts that list (INV-pt) list an equivalent rule.

## Part B. (T-hom-pt) becomes a lemma

**Lemma (T-hom-pt).** Let n ≥ 1 and Γ, x y : ⊤ → C ⊢ Hom_C(x, y) trunc (n − 1). Then C trunc n. The witness trhom_C : u₀ → v₀ over P_{n+2}(C) is a term built from (SUB), (FULL), (G-abs), (DES), DESC₀ and DESC₁ at both variances, finite limits and one pushout per detection. The marks use (INV-pt) in its derived form and (S-conj).

### B.1 Setting

- B := [⟦Dⁿ⟧, C] and E := [⟦∂Dⁿ⁺²⟧, C] = P_{n+2}(C), the object of parallel pairs (u₀, v₀) of (n+1)-cells.
- r : E → B is the restriction to the common source n-cell, and d : B → E sends f to (1_f, 1_f). So r ∘ d ≅ 1.
- r and d lie over C × C, by the two poles. Over (x, y), r is r_{x,y} : P_{n+1}(H) → [⟦Dⁿ⁻¹⟧, H], with H := Hom_C(x, y). Here n ≥ 1 is used.

### B.2 Detection

**Lemma D⁺.** Let a : F → F′ be a map of cocartesian fibrations over W that preserves cocartesian cells, with an inverse over V := Core(W). Then a has an inverse.

*Proof (Proposition 2′ of `truncation-from-homs.md`, with V := Core(W)).*
1. Let P₁ := (W × D¹) ⊔_{V × D¹} V. The leg W × D¹ → P₁ is a 1-cell α between maps W → P₁. It is ps, since it comes from the product. A point w : ⊤ → W factors through V by (SUB-uni), and over V the leg factors through the projection. So w ; α is `inv`. By (INV-pt), α is `inv`. So the leg factors through W, and P₁ → W is an equivalence.
2. DESC₀ over D¹ gives cof(F) and cof(F′), and M(a) := (F′ × D¹) ×_{cof(F′)} cof(F) is a cocartesian fibration over W × D¹, with ends F and F′ (Lemma F there).
3. Over V, M(a) ≃ F′|_V × D¹ by the given inverse. DESC₀ for P₁ glues M(a) and F′|_V to a fibration over P₁ ≃ W. So M(a) ≃ N × D¹.
4. The map F × D¹ → M(a) ≃ N × D¹ followed by the projection to N is constant along D¹. At the end 0 it is an equivalence F ≃ N. At the end 1 it is a, followed by F′ ≃ N. So a has an inverse. ∎

**Lemma D⁻.** The same holds for cartesian fibrations and cartesian cells. It is the image of Lemma D⁺ under D. It uses DESC₀^− for cof (over ⟦D¹⟧) and for the pushout P₁, which is fully marked, so colim^{μ,−} is colim^μ there. The maps between the cof are glued over ⟦D¹⟧, whose arrow is unmarked. So they use DESC₁^− at a partial μ, which is primitive at v = − (spec §9.2). Uniqueness of the gluing over P₁ is DESC_{≥1}^− at μ = all, which is derived. Core, P₁ (a pseudo pushout) and (INV-pt) are fixed by D.

### B.3 Proof of the lemma

1. **Over groupoids in both poles.** Let G := Core(C) × Core(C), which is `grpd_1`, with point variable g = (p, q). Substitute x := p ; ι and y := q ; ι in the premise. The filler of Hom_C(x, y) gives d_g ∘ r_g ≅ 1 over g. It is `inv` because the `grpd_n` datum of Hom_C(x, y) makes the universal n-cells `inv`.

   Let E_G → G be the restriction of E. Let P′ → E_G be the pullback of Full([⟦D¹⟧, E_G]^♮; inv) along (d ∘ r, 1). The cell over g is a section of P′_g over (E_G)_g. (G-abs) with Y := E_G gives a section of P′ → E_G. That is a pseudo cell d ∘ r ⇒ 1 which is `inv` at points, so it is `inv` by (INV-pt). Hence r is an equivalence over G, with inverse d. One use of (G-abs) is enough, because the section d is given.
2. **Target pole generic.** Let W := Core(C) × C. The restrictions of E and B to W are cocartesian fibrations, and r preserves cocartesian cells (`truncation-from-homs.md` §§4–5). Core(W) ≃ Core(C) × Core(C) = G, because Core preserves finite products and Core(C) is its own core. By step 1 and Lemma D⁺, r is an equivalence over W.
3. **Source pole generic.** By the source pole alone, E → C and B → C are cartesian fibrations, and r preserves cartesian cells. This is the image under D of the statement for the target pole (§5 there). D exchanges the source n-cell with the target n-cell, so r is the image of the restriction to the target n-cell, which preserves cocartesian cells for the same reason. Core(C) → C pulls r back to the r of step 2, taken over the total base W. So r has an inverse over Core(C). By Lemma D⁻ with W := C, r is an equivalence.
4. **The filler.** From r ∘ d ≅ 1 and step 3, d ∘ r ≅ 1_E. At the universal pair this is an `inv` cylinder from (1_f, 1_f) to (u₀, v₀), where f is the source of u₀. Its two halves have the same boundary, because E is a pullback over the boundary. So 1_f ⇒ 1_f, conjugated by the two halves, is a cell u₀ → v₀. This is trhom_C.
5. **The cell clause.** Let γ be a cell of level n + 1 into C, with any parameter X. The pair (γ, γ) is a map X → E. By 4 there is an `inv` cylinder from an identity to γ, so γ is `inv` by (S-conj). The `grpd_{n+1}` datum is then (SUB-uni) at 1_C with the profile (∅, …, ∅; inv), whose premise is a generic cell of level n + 1 only. (SUB-tail) gives the higher levels. ∎

**Remarks.**
- *Why n ≥ 1.* At n = 0, r is not a map over C × C, and the statement is false at C = ⟦D¹⟧.
- *No circle.* (SUB), (FULL), (G-abs), (S-conj) and DESC do not use `trunc`. Lemma E uses that ⟦D¹⟧ is a poset over a generic parameter, which `truncation-of-initial-models.md` §5.2 proves without this lemma. (DESC-tr), (T-init) and (O-pd) are not used. (O-pd) is derived from this lemma, as before.
- *One abstraction, not two.* `truncation-from-homs.md` §8.4 uses (G-abs) twice for a general map over a groupoid. Here the section is d.

### B.4 The edits [made 2026-12-22, except the checkers in item 7]

1. **Spec §9.1.** In "How the clauses below are read", change "(T-hom-pt) is **primitive**" to "(T-hom-pt) is a lemma (`notes/rule-replacements.md` Part B): detection at Core(C) for each pole, by DESC₀ at both variances". Add it to the list of lemmas. In the list of closure certificates, delete "the one primitive truncation clause is (T-hom-pt)" and say that no truncation clause is primitive. Update the status line and the line in §9.0's table.
2. **`trhom_C`.** It has the status of `trinit_Δ`: a name for the term of B.3, which the checkers read as a clause until the elaborator builds it. In spec §1.6 and the kernel sheet §5, say so in the row for §9.1.
3. **Kernel sheet, h-levels.** "(T-hom-pt) and (T-init) are lemmas, listed because the checkers read them as rules."
4. **Spec §3.3, §6.10.** Delete "(T-hom-pt) stays primitive …" and "Once S64(b′)(ii) closes, (T-hom-pt) can become a lemma". Cite this lemma as a use.
5. **C5⁺.** Row 18 is no longer an independent row. trhom_C follows from rows 33 (FULL), 51 (G-abs), 52 (DESC at v = −) and the rows for SUB and DESC. The gluing of row 18 stays valid for checkers that read the clause.
6. **Ledger.** S82: the item "(T-hom-pt) is primitive" closes. E28 (4) closes. S84 (a)(4) drops (T-hom-pt) from the primitive h-level clauses.
7. **Checkers and Rocq.** (T-hom-pt) is in neither checker. The native checker can add it as a clause at once, on the authority of the lemma. A term certificate needs DESC₀ at both variances, which is separate work.

8. **Other notes that call the rule primitive.** `truncation-of-initial-models.md` (the table before §5.1, §§5.1, 5.3), `truncation-from-homs.md` (§8.4, §9.2) and `kernel-soundness.md` (assumptions that are not gaps in C5⁺).
9. **The witness.** The term depends on the filler and the datum of Hom_C(x, y), and `trhom_C` shows only C. Say in spec §1.6 that the symbol displays that witness once the elaborator builds the term (review W5).

## Part C. (DESC-tr): the new rules do not help [attempt, 2026-12-22; argued, not checked]

(DESC-tr) is the last primitive clause that mentions truncation. It says that families with n-truncated fibres over a groupoid Y descend along Y → ‖Y‖_{n+1}. Two researcher rounds left open whether it follows from finite descent (`conjectures/answered/truncation-descent-2026-12-14.md`, `-r2-2026-12-14.md`). The idea was to try again with (G-abs), (FULL) and relative truncation.

**The attempt.** For E → Y with n-truncated fibres, let F → ‖Y‖_{n+1} be the fibrewise n-truncation of E. By (G-abs), E ≃ Y ×_{‖Y‖_{n+1}} F can be tested at a generic point. It then reduces to:

    (C_n)   if ‖Y‖_{n+1} ≃ ⊤ and y is a point of Y, then ‖y = y′‖_n ≃ ⊤ at a generic point y′.

The usual proof of (C_n) is encode–decode over ‖Y‖_{n+1}, with the family ‖y = y′‖_n. That uses (DESC-tr) to extend the family.

**Why the new rules cannot give (C_n).** Let 𝒢 be a locally cartesian closed ∞-category with finite descent, truncations and initial algebras, as in round 2. Read contexts as objects of 𝒢, so that a point variable of G is a generic element of G.
- (G-abs) then holds automatically, because a section over the generic element is a section.
- On groupoids, (FULL) at `inv` is the sub-object of elements at which a map is an equivalence. It exists by local cartesian closure.
- So on groupoids these rules say nothing that round 2 did not already assume. Round 2 proved that (DESC-tr) is fully faithful there and left essential surjectivity open. The question is the same as before.

This does not show that (DESC-tr) is underivable.

**What a derivation would need, at n = −1.** Let R(g, g′) := ‖g = g′‖_{−1}, an equivalence relation on Y. If Y/R is effective and 0-truncated, then ‖Y‖_0 ≃ ⊤ gives Y/R ≃ ⊤, so R is everything, which is (C_{−1}). An effective Y/R is the colimit of a sequence X₀ := Y, X_{k+1} := X_k ⊔_{F_k} Y, where F_k ⊆ X_k × Y is the part that lies over the same class. Each step is a finite colimit, and F_{k+1} is glued by descent. But the family (X_k)_k over ℕ is a recursion with values in objects, and the kernel has none (ledger S64, large elimination). Presenting the F_k as one initial model needs the action of R on them as part of the signature. I did not find such a presentation.

**Status.** (DESC-tr) stays primitive. It is sound, and in presentable models it holds automatically, because the groupoids there form an ∞-topos. A derivation would only make the kernel smaller, and nothing waits for it. So this is not written up as a request.

## Open

| Item | Owner |
|---|---|
| The two clauses in the native checker (A.5 item 8, B.4 item 7), after PR 1772 | this thread |
| The Rocq side of A.5, item 7 | "Settle the kernel mark judgment" |
| Deriving (DESC-tr) (Part C); nothing waits for it | this thread |
| Reading rows 18 and 48 as rewritten | "Prove the whole kernel sound" |
