# Second reading: round-four prompt on invertibility cores

Checked 2026-12-22 by an independent reader, who is not the author. The file checked is `notes/conjectures/answered/invertibility-cores-definability-r4-prompt-2026-12-22.md` as it stands in the worktree. The sources are:
- `spec/09-ordinary-math.md` §9.2 (CF-L, DESC₀, DESC_{k+1}, DESC-univ, DESC-tr, LOC-fib) and §9.7;
- `spec/kernel-summary.md` §7;
- the answered round-three files `notes/conjectures/answered/invertibility-cores-definability-r3-*-2026-12-22.*`;
- `notes/reviews/invertibility-cores-r3-response-2026-12-22.md`.

All checks were done by hand, and nothing was run in a checker. The collapse test follows `notes/conjectures/README.md`, "Collapse test before a prompt is called ready".

**Verdict: NOT READY.** Four of the stated rules collapse, read as written or under a natural reading. The four are item 5 (no target condition), item 6 (collapse not restricted to groupoidal X), the map clause of item 7 (no cocartesian restriction at lax colimits) and "compatible family" in item 7 (undefined). The CF-1 counit is also misstated. The literal wording happens to block the item-7 collapse, but only by shrinking the fibrations to discrete ones. All the fixes are text changes and need no new mathematics. With fixes 1–7 applied, I expect the prompt to be READY. Fixes 8–14 correct overstatements and undefined terms in "Known".

Self-containment: `grep -nE '\]\(|notes/|src/|answered/'` on the prompt returns nothing (exit status 1). A wider search for round, earlier, previous, project, spec, ledger, kernel, review, thread, http, r3 or r4 finds no project history. The only near-miss is "that variant is excluded by item 7 as stated here", which reads as a hypothetical, so it is fine. Several terms are used without definition; see fixes 11–14.

## 1. Collapse attempts

### 1.1 Item 5, initial algebras: COLLAPSE (a point of ∅, and fillers between arbitrary points)

Item 5 allows "sorts over fixed bases … and cell constructors" but states no target condition. Take B = ⊤ ⊔ ⊤ and the signature

  μ(X over B, a : ⊤ → X over inl, b : ⊤ → X over inr, r : a ≃ b).

Any algebra maps r to an invertible cell inl ≃ inr of B. Item 5 says the initial algebra exists, so that cell exists. Disjointness of coproducts then gives ⊤ ×_{⊤⊔⊤} ⊤ inhabited, which is a point of ∅. Disjointness is derived from item 7: glue id_⊤ with ∅ → ⊤ and use base change.

Disjointness is not even needed for a collapse. For any B with points u and v, the same signature with a over u and b over v produces a cell u ≃ v. So there is an invertible filler between any two points.

This is the based-sort collapse that `notes/reviews/c5plus-brep-reduction-check-2026-12-22.md` §5 found in the marked-gluing prompt. Spec §9.3 excludes it with the target condition: a cell variable's target obeys the target condition, and so does the source of an operation marked `inv`. The prompt's own example Im_B is fine, because r lies over the pullback comparison of X ×_B X. The same holds for the low-cut signature, whose d-cell lies over a given d-cell of Y. **Fix 1.**

### 1.2 Item 6, collapse: COLLAPSE under the pointwise reading for non-groupoidal X

Item 6 says "the localisation of X ⊗ Dᵐ at its top cells is X ⊗ σ_m" and does not require X to be groupoidal. The Background calls the top cells "x ⊗ Dᵏ", indexed by points x.

Take X = I and m = 1. Let β : g ⇒ g′ : a → b be any 2-cell of any Z. The lax square I ⊗ I → Z with identity vertical edges, top g, bottom g′ and 2-cell β sends both top cells 0 ⊗ e and 1 ⊗ e to identities. Under item 6 it would then factor through I ⊗ σ_1 ≃ I, so β is invertible. Every 2-cell is invertible, and the same argument with X = Dᵏ makes every cell of level ≥ 2 invertible.

This statement is false in the ambient. The localisation of I ⊗ I at its two vertical edges keeps a free non-invertible 2-cell. The statement is true when the localisation is along the whole family X ⊗ (Dᵐ → Dᵐ_inv), and true for groupoidal X, where the two readings agree. Fix F1 of the round-three review only ever needed the groupoidal case: the invertibility note §1 works "with space parameter X". **Fix 2.**

Defining invertibility through localisation, and localisation through invertibility, is not circular once collapse is stated, because collapse fixes the base case. That part is fine.

The clause "tests each of those arrows" for X × I does not say at which points. The low-cut reduction needs it for arbitrary X (gluing note §2: "the input end need not be groupoid-valued"), tested at groupoid-parametrised points to match item 4. If it is read at global points ⊤ → X, it is a different and stronger axiom outside the ambient. That is not a collapse, but it should be pinned down (also fix 2).

### 1.3 Item 7, the criterion: no collapse by "too many fibrations". The literal CF-1 gives too few.

I tried several maps against the bare criterion as written:

- ⊤ ⊔ ⊤ → I: not a fibration. The pseudo comma has three objects and [I, ⊤ ⊔ ⊤]^♮ has two, so r has no section.
- The map [1] → [2] with b0 ↦ a0 and b1 ↦ a2 (the spec's example of a failure of universality): not a fibration. Nothing lifts a0 → a1.
- Full sub-object inclusions, Core(Y) → Y, and j : [K, Z]^♮ → [K, Z]: these fail CF-1 as soon as an arrow leaves the sub-object without a lift.
- Quantifying over arbitrary T in CF-hom only strengthens the criterion.
- The identity-underneath map E → B of the weights construction is not a term of the language. It only rules out models, so it gives no derivation inside the theory.

I found no internal term that passes the criterion and then forces a collapse through gluing or base change.

The criterion does have a misstatement. CF-1 asks for a counit with "invertible components". The component of the counit at an arrow f is the square from the cocartesian lift of p(f) to f. That square is invertible only when f is itself cocartesian. Read literally, the clause gives: unit invertible and counit invertible, so r : [I, E]^♮ → p ↓ B is an equivalence. Fibrations then become discrete (left) fibrations, every fibre is groupoidal, and E → ⊤ is a fibration only for groupoidal E. This is not Gepner–Heine's notion.

Spec CF-1 has a counit "marked `inv` (so its naturality cells are invertible) whose components are pseudo squares". In the prompt's language, the counit is a pseudo transformation; its components are not invertible.

Also, "pseudo comma" is not defined. It should be E ×_B [I, B]^♮. CF-hom says only "the dual", but the spec specifies the coop-dual with Def. 3.2.3's variance at each level. CF-wh does not say "at every level". **Fix 3.**

### 1.4 Item 7, map gluing: COLLAPSE once CF-1 is corrected (every cell of level ≥ 2 invertible)

The prompt says "maps glue likewise" with no restriction. Spec DESC_{k+1} at a partial marking μ requires θ to be cocartesian: its components are cocartesian functors and its comparisons along unmarked arrows are `inv`. The spec records that without this restriction DESC₁ is false in Cat_ω (§9.2, Restriction, the Gray-cocone example).

Under the corrected CF-1, every A → ⊤ is a fibration, by the constant-arrow left adjoint. Let S = I be the lax colimit of ⊤ over the walking arrow. Take any lax transformation α : f ⇒ g : A → Z, that is, any map A ⊗ I → Z. It is a map of descent data (A, A, 1) → (Z, Z, 1) with components f and g and comparison α.

The two families are the restrictions of A × I → I and Z × I → I. "Maps glue likewise" then gives v : A × I → Z × I over I with R v ≅ θ. The comparison of R v is the image under v of the mixed cells of A × I, so it is pseudo. Hence α is equivalent to a pseudo transformation.

Now take A = I, a 2-cell β : g ⇒ g′ of Z, and the square with identity vertical edges and filler β (as in 1.2). This makes β invertible. With A = Dᵏ the same holds at every level ≥ 2. Every object is then an (∞,1)-category, the k-cores are identities, the p-low cores are the groupoid core, and the Main question is answered trivially "yes". The ambient and M_{≥1} also fail item 7 as written.

The literal CF-1 of 1.3 blocks this argument only by accident. With discrete fibrations all vertical comparison cells are already invertible. So fixes 3 and 4 must be made together. **Fix 4.**

### 1.5 Item 7, "compatible family": COLLAPSE under the loose reading (a point of ∅)

"Compatible family" is not defined. In the spec, Desc^μ allows arbitrary maps along lax (unmarked) arrows. Along pseudo (marked) arrows it requires the comparison E_x → γ(x) ×_{γ(y)} E_y to be `inv`.

Suppose "compatible" is read as "with maps along the arrows". Let S be the pseudo colimit of ⊤ over the walking arrow, which is ⊤ by collapse. The family E_x = ∅, E_y = ⊤ with the map ! glues to some G → ⊤. Both legs of S are the identity of ⊤, so G ≃ ∅ and G ≃ ⊤. That gives a point of ∅.

Items 1–2 also allow strict colimit cells, and item 7 does not say whether descent covers them. The spec has only lax and pseudo markings. **Fix 4** handles both points.

### 1.6 Item 4, groupoid-parametrised points: no collapse, but the reading is underdetermined

Read relative to the parameter, the item is sound in the ambient and is what (A1) §3 and the gluing lemma use.

Three things are missing:
- the universal property;
- that a predicate on an object c(x) at x : X → L is tested fibrewise over X and is stable under X′ → X;
- that n = −2 is allowed (gluing lemma; round-three review §4).

Suppose "c(x) is n-truncated" is read absolutely, as a property of the total object X ×_L M. Then the predicate is not stable under reparametrisation, and the gluing lemma's generic-point step fails for non-contractible X.

"k-groupoidal" is also not defined. **Fix 5.**

The disjunction in J_f is still unsolved for non-invertible f, where B_k needs it. The parenthetical in (A1) covers only invertible f. Fix F2 of the round-three review asked for the general formation. **Fix 6.**

### 1.7 Items 1–3: no collapse found

[K, Z]^♮ is defined by maps X × K → Z, so it coincides with the cartesian exponential Z^K. This is consistent with item 3 (the product as localisation of ⊗ at mixed cells) and with the spec's marked cotensor at K = D¹. It is redundant but harmless. The groupoid-core formula and Suspension are fine.

## 2. Comparison with the spec

| Prompt | Spec | Dropped or changed | Fix |
|---|---|---|---|
| Item 7 CF-1: left adjoint, invertible unit, "counit has invertible components that are pseudo squares" | CF-1: ℓ^♮ with invertible unit, counit ε^♮ marked `inv` (naturality cells invertible), components pseudo squares | The counit becomes invertible, so only discrete fibrations remain. The pseudo comma (p ↓ X)^♮ is not defined | 3 |
| CF-hom: "cartesian fibration by the dual of (CF-1)", recursive | GH Def. 3.2.3, coop-dual not co-dual, variance per level; fibred hom T ×_{E×E} [D¹, E], not the functor-object hom | Which dual, and the per-level variance. The fibred-hom formula matches | 3 |
| CF-wh: whiskering preserves universal cells | whiskering induces maps of the CF-hom fibrations, preserving distinguished cells | "induces maps of fibrations", at every level | 3 |
| "compatible family … glues to one over S" | Desc^μ: any maps over unmarked arrows, `inv` comparisons over marked ones; DESC₀ with R_μ(glue, gp) ≅ e | The definition of compatibility (collapse 1.5) and the restriction comparison | 4 |
| "maps glue likewise" | DESC_{k+1} for all k; at a partial μ only for cocartesian θ (components cocartesian, comparisons along unmarked arrows `inv`) | The cocartesian restriction (collapse 1.4) and the higher levels | 4 |
| "at pseudo colimits, base change along a cocartesian fibration preserves the colimit" | DESC-univ at μ = all | none | — |
| "families with n-truncated fibres … descend along Y → ‖Y‖_{n+1}" | DESC-tr: base change is an equivalence, with all maps between families (S64(a′)) | "with all maps" | 4 |
| (none) | LOC-fib (§9.2) | Not needed for the question, and leaving it out only weakens the theory | — |
| Item 6 localisation, X × I ↦ X × I^inv | §9.7: localisation is the product-presented pushout G ⊔_{W×D¹} W × J; the pseudo colimit is a localisation at cocartesian cells | Consistent. The collapse clause needs "X groupoidal" (collapse 1.2) | 2 |
| Item 5 | §9.3: the target condition on operations, cells and the sources of `inv` operations | The target condition (collapse 1.1) | 1 |
| kernel-summary §7 | the same as §9.2 | the same gaps | 3, 4 |

## 3. "Known" claims against the verified sources

- **Groupoid core, image terms:** these match the round-three prompt.
- **"Density is not provable, even with item 7 as stated":** overstated as a heading. M_{≥1}'s item 7 is only a sketch, and the round-three prompt said "nor from items 1–7 *if* M_{≥1} interprets item 7 (sketch)". The body says "(sketch)", but the heading asserts the result outright. "So any derivation must use test shapes that are not globes" is also too strong: T_p and B_k use tensors of globes with families. **Fix 8.**
- **Decorated structures:** the rule for how limits, colimits, localisations and initial algebras carry classes was dropped. Without it, M_{≥1} cannot be checked from the prompt. **Fix 9.**
- **(A1) and (A2), "provable from items 1–6 … with collapse and the reading of item 4":** this matches review F1 and F2 and the table (holds under both readings). It is correct once fixes 2 and 5 make the inputs explicit.
- **The gluing lemma:** this matches gluing note §1 and review §4. The proof sketch leaves out that monicity of p′ uses base change (item 7, pseudo pushout). That is acceptable for a sketch.
- **Low-cut reduction:** this matches gluing note §§2–3. It does say what is missing ("Whether C … is not known; this is what is missing"), and the Question bullet says "needs only soundness". It is acceptable as stated. Fix 13 is an optional rewording that names soundness as open.
- **Weights class:** this is stated as a class restriction ("Suppose …"), as required by F3. Two problems remain:
  - The hypothesis that every threshold-closed assignment of weights defines an object was dropped. The construction of E needs it (weights note §1, "All such assignments are allowed").
  - The Question bullet gives only one escape route. The review lists three: non-globular decorations, propagation that does not preserve joins, and restrictions on the allowed assignments.

  **Fix 10.**
- **"If instead fibrations were required to satisfy a fibre-part condition, (DET_d) would fail for every d":** overstated, because F4 asks for the label "sketch, transferred". "One-sided tensor structures" is also undefined. The prompt also leaves out the solid result that (DET_d) is not derivable from items 1–6 alone (review table). **Fix 10.**
- **Necessity in a relative form:** this matches analysis §2. "Sound" and "compatible" are not defined, and the result depends on the pair of candidates, which the prompt does say. **Fix 11.**
- **Limit-type terms and the 2-core:** these match the round-three prompt.
- **Candidate terms "T_p and B_k have their lifting rules throughout M_{≥1}":** this matches the round-three prompt. J_f still needs fix 6.

## 4. Required fixes

Fixes 1–7 are needed for the prompt to pass the collapse test. Fixes 8–12 correct the "Known" section or define terms. Fixes 13–14 are optional.

**1. Item 5: add the target condition.**
Replace "operations whose sources are finite limits of the sorts with fixed objects, and cell constructors." with:
> operations whose sources are finite limits of the sorts with fixed objects, and cell constructors. *Target condition:* the target of every operation and cell constructor lies in the sorts. It is built from the sorts, ⊤, homs of the sorts, (lax or pseudo) cotensors of the sorts by fixed objects and finite limits of these, never from a fixed object, ⊗ or a colimit. An operation or cell of a sort X over a base B lies over a map or cell of B that is given by earlier data, as r below lies over the comparison cell of the pullback X ×_B X. No constructor asks for a cell of B that the data do not supply. The source of any operation required to be invertible obeys the same condition.

**2. Item 6: restrict collapse to groupoidal X and fix the points at which arrows are tested.**
Replace "Localising X × I at the arrows indexed by X gives X × I^inv, and tests each of those arrows. *Collapse* is part of this item: the localisation of X ⊗ Dᵐ at its top cells is X ⊗ σ_m, so a cell is invertible exactly when it factors through the collapse of its top cell." with:
> For every object X (not only groupoidal ones), localising X × I at the arrows indexed by X gives X × I^inv. It tests those arrows pointwise: a map X × I → Z factors through X × I^inv, essentially uniquely, as soon as its restriction along every groupoid-parametrised point X′ → X (X′ groupoidal) is an invertible cell of level 1. *Collapse* is part of this item: for groupoidal X and m ≥ 1, the localisation of X ⊗ Dᵐ ≃ X × Dᵐ at its top cells x ⊗ Dᵐ is X ⊗ σ_m. So a cell is invertible exactly when it factors through the collapse of its top cell. (For non-groupoidal X the localisation at the cells x ⊗ Dᵐ alone is not X ⊗ σ_m, and nothing is asserted about it.)

**3. Item 7: correct CF-1, CF-hom and CF-wh.**
Replace the three criterion bullets with:
> - (CF-1) the comparison r : [I, E]^♮ → p ↓ B, from the pseudo cotensor to the pseudo comma p ↓ B := E ×_B [I, B]^♮, has a left adjoint ℓ with invertible unit. Its counit ε : ℓ r ⇒ 1 is pseudo (its naturality cells are invertible), and its components are pseudo squares. The components need not be invertible: at an arrow f the component is the square from the lift ℓ(r f) to f. The arrows in the image of ℓ are the cocartesian arrows.
> - (CF-hom) for every pair of generalised elements x, y : T → E, with T arbitrary (not only groupoidal), the map of fibred homs T ×_{E×E} [I, E] → T ×_{B×B} [I, B] over T is a cartesian fibration in Gepner–Heine's sense (arXiv:2607.18418, Def. 3.2.3, the coop-dual of (CF-1), not the co-dual). That is, the comparison from its pseudo cotensor to its pseudo comma has a right adjoint with invertible counit, a pseudo unit and pseudo-square components. Its own fibred homs satisfy (CF-hom) again, with the variance Def. 3.2.3 assigns at each level.
> - (CF-wh) at every level of this tower, whiskering by cells of E induces maps between the fibrations of (CF-hom), and these maps preserve their universal cells.

**4. Item 7: define compatibility, restrict map gluing, include higher cells and the map clause of truncation descent.**
Replace the three descent bullets with:
> - Let S be a finite colimit each of whose cells is chosen lax or pseudo (descent is not asserted at strict cells). A *compatible family* over its pieces consists of:
>   - a cocartesian fibration E_x → γ(x) for each piece x;
>   - for each arrow f : x → y of the index, a map E_x → γ(x) ×_{γ(y)} E_y over γ(x), commuting up to invertible cells. This map is any map when f's cell is lax, and an equivalence when it is pseudo.
>
>   Every compatible family glues: there is a cocartesian fibration over S whose restriction to the pieces is the family, up to an invertible cell. Maps over S between glued fibrations, and cells between such maps at every level, are glued essentially uniquely from compatible maps and cells of the families. There is one restriction: when S has a lax cell, only maps of families whose components are cocartesian functors (they preserve cocartesian arrows) and whose comparison cells along the lax arrows are invertible are glued.
> - At pseudo colimits, base change along a cocartesian fibration preserves the colimit.
> - For a groupoid Y, base change along Y → ‖Y‖_{n+1} is an equivalence from families with n-truncated fibres over ‖Y‖_{n+1} to families with n-truncated fibres over Y, including all maps between them over the base.

**5. Item 4: give the universal property, the relative reading, n ≥ −2, and define k-groupoidal.**
Replace "the full sub-object of L on the points where c(x) is invertible, k-groupoidal or n-truncated, or a conjunction of these." with:
> the full sub-object of L on the points where c(x) is invertible, k-groupoidal (every cell at a level above k is invertible) or n-truncated for some n ≥ −2, or a conjunction of these. (Here (−2)-truncated means that the map to the parameter is an equivalence, and a map is invertible when it is (−2)-truncated as an object over its target.) At x : X → L, an object c(x) is an object over X, and the predicate is tested fibrewise over X and is stable under reparametrisation X′ → X. A map h : W → L factors through this full sub-object, essentially uniquely, exactly when the predicate holds at h ∘ x for every groupoidal X and every x : X → W.

**6. Candidate terms: form J_f without a disjunction.**
Replace "let J_f be the full sub-object of {f} ×_{A^I} A^{[2]} (cartesian exponentials, factorisations of f) on the two factorisations (1, f) and (f, 1)." with:
> let F_f := {f} ×_{A^I} A^{[2]} (cartesian exponentials, factorisations of f). Let P₁ and P₂ be its full sub-objects on the factorisations whose first, respectively second, edge is invertible. Let J_f be the full sub-object of F_f on the points x at which the pullback of Im_{F_f}(P₁ ⊔ P₂ → F_f) along x is invertible over the parameter. So J_f is the full sub-object on the two factorisations (1, f) and (f, 1), formed with item 4's conjunctive predicates and an image.

**7. Make the pairing of fixes 3 and 4 explicit.**
After "Descent applies to **every** map satisfying this criterion:", add:
> (The restriction on gluing maps along lax cells is essential. Without it, every lax transformation A ⊗ I → Z between maps would be equivalent to a pseudo one, since A → ⊤ is a fibration.)

This fix is optional if fixes 3 and 4 are applied as written, but it guards against a later shortening.

**8. Correct the density heading.**
Replace "*Density is not provable, even with item 7 as stated.* In the structure M_{≥1} (below), which interprets items 1–7 with the bare comma criterion (sketch), density fails" with:
> *Density is not provable from items 1–6, nor from items 1–7 provided M_{≥1} interprets item 7, for which only a sketch is known.* In the structure M_{≥1} (below), which interprets items 1–6 and, by a sketch, item 7 with the bare comma criterion, density fails

Replace "So any derivation must use test shapes that are not globes." with:
> So no derivation can go through the globe evaluation alone.

**9. Decorated structures: restore how the formers act.**
After "closed under compositions and whiskerings, and preserved by maps;", insert:
> limits, pseudo cotensors and cartesian exponentials distinguish componentwise, and colimits, localisations and initial algebras carry the generated class;

**10. Weights class: restore free assignment, label the one-sided example, and list the escape routes.**
(a) Replace "maps weakly increase weights," with:
> weights are invariant under equivalence, equivalences have top weight, for each threshold v the cells of weight ≥ v are closed under composition and whiskering, every assignment of weights with these closure properties defines an object, maps weakly increase weights,

(b) Replace "(DET_d) would fail for every d (one-sided tensor structures), while terms for both families would still exist; that variant is excluded by item 7 as stated here." with:
> (DET_d) would fail for every d, while terms for both families would still exist. The witnesses are *one-sided tensor structures*: marks only in degrees ≥ d + 1, and the tensor marks a ⊗ b when a is marked, and v ⊗ b when v is a vertex and b is marked, but not a ⊗ b when a is positive and unmarked and b is marked. These satisfy items 1–6. That they satisfy the fibre-part variant of item 7 is a sketched transfer, and they fail item 7 as stated here. Independently of item 7, they show that (DET_d) is not derivable from items 1–6 alone.

(c) In the Question, replace "so it must lie outside the weight class above; for instance, it might carry classes on non-globular shapes (composable pairs, pasting diagrams) that no finite term detects." with:
> so it must lie outside the weight class above. For example, it might carry decorations on non-globular shapes (composable pairs, pasting diagrams) that no finite term detects, or propagate weights under tensoring by maps that do not preserve joins, or restrict which weight assignments define objects.

**11. Necessity: define "sound", "passing" and "compatible".**
Replace "For a sound functorial pair of candidate monos D^±(Y) → Y and simultaneous localisations ℓ^± : W → L^± W," with:
> Fix a cut and its two profiles S^± (high and low). Take candidate monos D^±(Y) → Y that are functorial in Y and *sound* (each sends every cell at a level in S^± to an invertible cell), and let ℓ^± : W → L^± W be the localisations at all cells of W at levels in S^±.

Replace "iff some finite list of compatible test maps detects monos." with:
> iff some finite list of compatible test maps detects monos. (A test t : V → W is *compatible* when, for each sign and every h : W → Y that passes S^±, h t factors through D^±(Y).)

**12. Cores paragraph: define "passing" and the low test.**
After the lifting-rule sentence, add:
> A map that sends every cell at a level in S to an invertible cell *passes* the S-test. For the p-low core with d = p − 1 this is the *low test of cut d*.

In the groupoid-core bullet, after "definable with a provable lifting rule", add "; write Core(Y) for it".

**13. (Optional) Low-cut reduction: name soundness.**
Replace "Whether C, or any such mono, contains only cells whose low cells are invertible in Y is not known; this is what is missing for the low-core lifting rule." with:
> Soundness is open: it is not known whether C, or any such mono, contains only cells whose low cells are invertible in Y. Soundness is what is missing for the low-core lifting rule.

**14. (Optional) Define H_N(U).**
In the detection rule, after "with G_all(W) the groupoidal index of all globes", add:
> and H_N(U) → N the fibrewise fixed-endpoint hom of the suspension of the globe family (in the ambient H(A) ≃ A)

## 5. Disposition

All fourteen fixes were applied verbatim by the prompt author on 2026-12-22. In 10(b) the wording is "marks only in degrees ≥ r for a fixed r > d", which matches the detection note §1. On that basis the prompt is READY.

## 6. Second collapse test, on the corrected text (thread "Verify coherence for homwise Steiner diagrams", 2026-12-22)

By another reader, after §4's fixes were applied. By hand, argument level. Sources: spec §§6.8, 6.9, 9.1, 9.2, 9.3, 9.7 and the round 1–3 reviews. **Result: three more collapses in the wording, all fixed in the prompt.** None affects the round-3 results.

1. **Item 5, invertible constructors over a base: a point of ∅.** Fix 1 of §4 gave the target condition and asked that a constructor lie over a given map or cell of the base. It did not ask that the base part of an invertible constructor be invertible. Take B = ⊤ ⊔ ⊤, X over B with a : ⊤ → X over inl and b : ⊤ → X over inr, Y without a base, t : X → Y required invertible, and r : t a ≃ t b. All targets are sorts and the source of t is a sort. Inverting t gives a ≃ b, hence inl ≃ inr. Two variants: t : ⊤ → X required invertible over inl, together with b over inr; and an invertible cell over a non-invertible cell of B. Spec §9.3 excludes all three, because a base part carries the same mark as its entry. The prompt now states this as the *base condition*.
2. **Item 7, index cells of dimension ≥ 2: a point of ∅.** "Compatible family" gave data for the pieces and arrows of the index only. Take the pseudo colimit of ⊤ over the walking 2-cell, which is ⊤. Take the fibres ⊤ ⊔ ⊤ and, along the two arrows, the identity and the swap. Gluing gives one object over ⊤ to which both maps restrict, so the identity is equivalent to the swap and inl ≃ inr. The spec's Desc^μ is a full Gray cylinder, so it includes a cell E_α : E_f ⇒ E_g, which excludes this example. But the spec does not ask that it be invertible (cocartesian) when α is marked. With fibres BN, both maps the identity and E_α : id ⇒ id the generating loop, the spec's rule makes that loop `inv`, which is false in Cat_ω. So following the spec's wording is not enough. The prompt now asks that α_! ∘ Ē_f ⇒ Ē_g be invertible at a pseudo α. *Settled 2026-12-22 in the spec by PR 1605, see §7.*
3. **Item 7, higher cells at a lax colimit: every cell at a level ≥ 3 invertible.** The cocartesian restriction was stated for maps only, while the text glues "cells between such maps at every level". Let S = I be the lax colimit of ⊤ over the walking arrow, and let u, v : A × I → Z × I be pulled back from f, g : A → Z. A 2-cell of the data is a pair α, β : A ⊗ I → Z from f to g with a comparison Γ : α ⇒ β. A glued cell is a map (A × I) ⊗ I → Z. For an arrow a of A, the mixed cell of a with the index arrow is invertible in A × I, so its tensor with I is an invertible 3-cell, and that 3-cell is Γ(a). With A = I and identities at the vertices, Γ(a) is an arbitrary 3-cell. With A = Dᵏ, all higher levels follow. The spec's DESC_{k+1} asks for cocartesian θ at every k. The prompt now does too, with the all-level form: comparisons invertible, maps preserving the universal cells at every level, and higher cells pseudo along them.

Changes that are not collapses:
- "Strict" cone and colimit cells are removed. The kernel has lax and pseudo cells only, and a term using a strict cell would not transfer.
- "n-truncated" is defined as in spec §9.1.
- The sentence interrupting the definition of the two families is moved.
- The lead question is now about the S-core for every finite or cofinite S. These are SUB's profiles in spec §6.9. It names the k-cores and p-low cores as the cases that matter most and asks for their answer in any case. The earlier rounds asked about the two families only.

Checked with no change needed:
- **CF-1, CF-hom, CF-wh** match spec §9.2, read as the bare comma criterion: invertible unit, pseudo counit that need not be invertible, fibred homs over arbitrary T, coop-dual.
- **DESC-univ and DESC-tr** match, with the restriction to pseudo colimits and the map clause.
- **Item 4** is weaker than or equal to FULL (§6.8), apart from the relative reading at groupoidal parameters, which the ambient satisfies.
- **Item 6:** collapse is asserted for groupoidal X only, and the product form at arbitrary X tests pointwise. I found no derivation from it.
- **Still open:** the round-3 review's table leaves the main question open under the bare reading, and no answered file gives a term or a countermodel. (A1) and (A2) are settled and are listed as known.

## 7. Final reading against the repaired descent rule (2026-12-22, same thread)

Spec §9.2 as repaired in PR 1605 (ledger S59 (D)) asks two things at every marked index cell: the family's comparison κ_v against the lift is `inv` in every dimension ≥ 2, and every k-cell of descent data (k ≥ 1) has an `inv` component there. Item 7 of the prompt now says both, in the wording agreed with "Settle the kernel mark judgment", with "pseudo" for "marked" because the prompt has no contexts.

| Level | Prompt, item 7 | Test at S = pseudo colimit of ⊤ over the walking 2-cell, S ≃ ⊤ |
|---|---|---|
| Families | equivalence at pseudo arrows, κ_α invertible at pseudo 2-cells, κ_v at dimension ≥ 3 | fibres BN, both maps 1, E_α the generating loop l: transport is trivial, so κ_α = l, which is not invertible. **Rejected.** Fibres ⊤ ⊔ ⊤ with 1 and the swap: no κ_α exists. **Rejected.** |
| Maps | comparison cells along pseudo cells invertible, whatever S is | ⊤ → B²N with θ_f = θ_g = 1 and θ_α = z, the generating 2-cell: **rejected.** Over a pseudo arrow, (0, 1, 0 → 1) from ⊤ to D¹: **rejected.** |
| Higher cells | the same sentence, "at every level"; all comparisons invertible if S has a lax cell | the 3-cell example of §6 item 3: **rejected** |

The round-3 results listed under "Known" use descent only at pseudo pushouts, which have no index cell of dimension ≥ 2, so the repair does not affect them. **Verdict: READY.**
