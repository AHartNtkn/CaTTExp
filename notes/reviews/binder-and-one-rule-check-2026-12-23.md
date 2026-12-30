# Check: the binder, one rule for limits and initial models, and the rest of §4 and §7 of `rules-from-wanted-results.md`

*2026-12-23, "Prove SUB's binder laws", the independent reading the coordinator asked for. Texts read at main e0a0d400 and after PR 2978: `rules-from-wanted-results.md` §§4.1, 4.2, 4.4–4.7, 6–6.4 and 7; `sheet-section-6-two-forms.md`; `ad-hoc-primitives.md` §2.2; `binder-representability.md` §§0–2; `spec/09-ordinary-math.md` §9.3 on the span translation; `theorem-r-proof.md` §0. Argument level, nothing machine-checked. The soundness of (nat) at the last structure, §6.3, and a stream counterexample attempt are read by "Review the conservativity reduction proof", by agreement.*

## 0. Verdicts

| Claim | Verdict |
|---|---|
| §4.1: without the binder nothing wanted is lost | **Refuted.** Two things are lost, and one of them conflicts with a wanted property of opaque definitions (§1). §6.1 now says the same about naturality. The second loss, in the type of model morphisms, is new here |
| `sheet-section-6-two-forms.md` item 1: ν_s(h) by recursion on covariant terms | **Has a gap.** The recursion has no clause for an opaque definition applied to the sorts, and the covariance condition does not exclude one (§1.2) |
| Per-term naturality case by case (§4.1, "for each particular term the span translation gives a proof") | **Holds for transparent terms**, as an admissible translation outside the kernel. It needs the bodies of opaque definitions. Smallest failure: §1.1 |
| Anything false *with* the binder | **Nothing known.** Soundness is Theorem R (argued, by hand, two readings). Typing stays decidable. Canonicity is no harder (§2) |
| §6: limits and initial models are one rule | **Yes, as one rule with a two-valued sign.** The morphism formula, (lift) and (uniq) are literally the same for both signs. One correction to the entry table (§3.1) |
| §6.2: with (nat), the first structure plus limits is as strong as BREP | **Holds in both directions,** including the step w : V → S. One step needs a different argument: constant targets (§3.2). With (nat-β) at every structure it still holds, and the Lemma that (nat-β) determines nat holds in its scope (§6.1) |
| The five-clause rule contains BREP: every use of ∀Δ.Φ, Λ, β and the cone rule | **Yes** (§6.1) |
| Last structures exist under the stated conditions, streams included | **Yes,** in a presentable ambient, by colimits created on carriers and presentability of lax equalisers (§6.2) |
| Uniqueness at every level from (uniq) or from (nat) | **Holds,** through models on [⟦Sⁿ⟧, A]. The argument needs a lemma that structures are closed under these cotensors, which is not written (§3.3) |
| §4.2: the pattern of the one rule keeps cells of type ≡ | **The corrected version is right** (§4) |
| §§4.4–4.7 | right, with small points (§4) |
| §7: four comparisons become (prod) and (full) | right as stated, including the reservation on the order of n (§5) |

**Recommendation.** Take §6.2: one rule with a sign, and with (nat). It keeps everything that the binder gives, the naturality of opaque terms included. It also removes the covariance condition on the terms inside a signature, as §3.4 shows. The two forms without (nat), as in `sheet-section-6-two-forms.md`, should not go into the spec.

## 1. What the binder gives that the two forms lose

The binder's content beyond limits and initial models is (BREP-β) at an open body. With (BREP-cone) it says that every term c over Γ, Δ is natural along every strong model morphism: c[σ] ; h ≡ c[τ] (§6.1 of the note, and `binder-representability.md` B.3). Without the binder the kernel has no rule for this.

### 1.1 Can it be proved term by term?

- **Variables.** In BREP-intro the body is over exactly Γ, Δ. No variable of Γ mentions a sort, so the variables of Γ act as constants and cause no failure. A body in a longer context, for instance Γ, Δ, p : ⊤ → X ⊢ p, is not allowed. If it were, the claim p[σ] ; h ≡ p[τ] would not even be stated, so the restriction is necessary. The same restriction must be stated for (nat) in §6.2: its premise context is exactly Γ, Σ.
- **Transparent terms.** For each term, the span translation gives the naturality cell (`spec/09-ordinary-math.md` §9.3: proved given SSC, with (HR) proved for every coherence). This holds also through X\X and other places where X occurs with mixed variance. It is an admissible translation, so a program outside the kernel's rules produces the cell for each term. The user cannot cite it as a rule inside a derivation, but an elaborator can supply it.
- **Opaque definitions.** The translation reads an opaque definition through its body (`theorem-r-proof.md`, the row "opaque definitions: their bodies"). So for a term through an opaque o, the cell exists only after o is unfolded.

**Smallest failure.** Let Δ be the signature of ℕ, (X; z : ⊤ → X, s : X → X), and let o be an opaque definition with parameters (Y : ⋆, y : ⊤ → Y, f : Y → Y) and type ⊤ → Y. Its body may be f(f(y)). Put c := o(X, z, s).
- Without the binder, rec_σ ∘ o(μ, z_μ, s_μ) ≡ o(A, σ_z, σ_s) cannot be derived from o's interface. The interface says nothing about how o depends on Y, and the kernel has no parametricity rule. The cell exists only by unfolding.
- With the binder it is BREP-β for c at σ, whatever o's body is.
§6.1's example, sq on monoids, is the same failure. Both are smallest in the sense that one opaque head applied to the generic model suffices.

This conflicts with a property the notes want. `rules-from-wanted-results.md` §3 keeps opaque definitions so that a body can be replaced without rechecking its uses. A user's proof that cites the unfolded naturality cell must be rechecked when the body changes.

### 1.2 The type of model morphisms, a second loss

`sheet-section-6-two-forms.md` defines the type of a morphism through cells ν_s(h) for the terms s in the boundaries and limits of a signature, by recursion on s. Its condition *covariant* asks only that every **object** in s be a `lim` expression or an initial model over Γ.
- A term o(X, z, s) has only the object X in it, so it is covariant. But the recursion of item 1 has clauses for coherences, Λ, rec and planar composites, and none for an opaque head. So ν_{o(X,z,s)}(h) is undefined.
- *Example.* Take Σ = (X; z : ⊤ → X, s : X → X, r : o(X, z, s) ≡ z), with o as in §1.1. The type of a morphism needs a cell for r moved along ν_{o(X,z,s)}(h). That cell is the naturality of o, which is the cell of §1.1.
- So the two-form version must either refuse opaque heads over the sorts in signatures, or compute the type of morphisms through bodies. The second makes the type of a morphism, and so the meaning of every model morphism, depend on o's body.
- With the binder this is Lemma N (`brep-without-higher-cells.md` §6), from β, and the body is not read.

### 1.3 Is anything wanted that needs naturality beyond these?

I searched by use, not by name: spec chapters 1, 6 and 9, `kernel-summary.md`, `grpd-datum.md`, `surface-faithfulness.md`, `chapter8-brep.md`, `universe-free-principles.md`, `universe-cost.md`, `one-lifting-rule.md`, `comparison-triangles.md`, `archive/brep-type-preservation.md`, and every row of `wanted-results.md`.
- Mixed instances, with both Δ and Φ nontrivial, are used in `grpd-datum.md` (v) and (iii): Λ_Δ(s_X ∘ π) into ∀Δ.Sub(X; π). There they build μΔ's datum, which η gives directly when the datum is in the signature. `universe-cost.md` lists "∀Δ.Φ" as the way to quantify over all models inside an object. Semantically ∀Δ.Φ is Φ[μΔ] (`binder-representability.md` §1), so the object is available without the binder. Only its β, which is the naturality above, needs the binder.
- Induction on ℕ and on the other initial models ("Yes, from recursion") needs no naturality of open terms. A section of p : E → μΔ is rec into a model on E over μΔ, and p ∘ rec ≡ 1 by uniqueness.
- In `wanted-results.md` I found no row whose proof uses naturality of an open term beyond what a model morphism carries. The losses of §§1.1–1.2 are about opacity and about signatures with opaque heads, not about a row of that list. By the standard Anthony set, that a loss serves no listed row is no argument for it. And §1.2 is a loss inside the kernel's own definitions.

## 2. Is anything false with the binder?

- **Soundness.** BREP-β at open bodies is Theorem R, for the first structure (sign +), at every cube shape and cell dimension. It reads opaque definitions through their bodies (`theorem-r-proof.md` §0, revision 4). It is argued by hand, with two readings and repairs, and not machine-checked. I know of no counterexample. Two restrictions are necessary and are already in the rule: morphisms are strong, since along lax ones parametricity is directed and has no decidable exact side condition (`parametricity.md` §5), and W is over Γ alone.
- **Decidability.** BREP-intro and BREP-β are syntax-directed, with the body c a subterm. The Rocq kernel decides typing for the whole kernel with `brep` and `brep_phi` names (`Kernel/Fuel.v`). (nat) of §6.2 is syntax-directed in the same way.
- **Canonicity.** No harder than without the binder. For a closed body, Λc ≅ c[μΔ, η] by BREP-β at the generic model and π_η ≅ 1 (`binder-representability.md` B.1 step 3). So a closed term through Λ is ≡ to one without the binder, and canonicity reduces to that case. The cells β are of type ≡ and add no new closed point.

## 3. §6 and §6.2

### 3.1 One rule

The morphism formula σ_d ; T(h) ≡ S(h) ; τ_d is literally the same for both signs. So are (lift), up to the direction of [σ], and (uniq). At sign − with T over Γ it is the map of cones σ_e ≡ S(h) ; τ_e. That is right for cone entries with a source S(W) and natural maps on the side of the apex. At sign + it is the strong model morphism of §9.3. **One correction.** The table of §6 states a condition only on the targets at sign +. S(h) must also be defined, so the sources at sign + must be `lim` expressions too, as `sheet-section-6-two-forms.md` and §6.3's table say. §6's table should say it too. With that, it is one rule with a parameter of two values, and the parameter cannot be removed (§6, "What is not symmetric", which I agree with).

### 3.2 §6.2's proposition, both directions

*From the rule to BREP:* as written. Λc := c[υ], π_σ := [σ], β is (nat) for c at [σ], and η is (unit). Λ on cells is the same with c a cell between bodies, and β there is (nat) one level up. (BREP-cone) is uniqueness.

*From BREP to the rule:* (unit) and uniqueness are B.1. For (nat):
- *S over Γ, T = X:* as written, by β, (BREP-cone), β.
- *The step w : V → S:* **correct.** Σ′ := Σ, w : V → S is a positive signature: the source V is over the context, and the target S is `lim`. h is a morphism of Σ′-structures (σ, 1_{S(A)}) → (τ, S(h)). Its cell at w is 1 ; S(h) ≡ S(h) ; 1, and S_w = V is over Γ, so S_w(h) = 1. Then the previous case for w ; c gives exactly c[σ] ; T(h) ≡ S(h) ; c[τ]. For a multimap source (S₁, …, Sₙ) take one entry wᵢ for each input.
- *T a `lim` expression:* "use BREP with that cone target" needs (BREP-cone) at a general Φ. The sheet states it only at Φ = X_i. **It is not needed.** Split T into its legs. Legs into a sort are the case T = X. For a leg into an object K over Γ, the claim is c[σ] ≡ c[τ], and T(h) = 1. Add a sort Z and an entry j : K → Z, and extend σ and τ by Z := K and j := 1. h extended by 1_K is a morphism. The case T = Z then gives c[σ] ; 1 ≡ c[τ]. Cotensor legs are handled the same way, with the apex tensored.
So the proposition holds. For the first structure, the rule with (nat) together with limits is as strong as BREP.

### 3.3 Uniqueness at every level

*At level 0* uniqueness is (uniq), or comes from (nat) as in §6.2.

*At level 1:* let ℓ : h ≡ h be a loop of morphisms η → σ. It is a morphism ℓ̂ from η into a structure on [⟦S¹⟧, A], whose value at the base point is h. Uniqueness gives a cell ℓ̂ ≡ ĥ, where ĥ is the constant loop, as morphisms into that structure. At the base point this cell is some e : h ≡ h, and on the loop it gives ℓ ; e ≡ e ; 1. Both ends move by the same e, because evaluation at the base point is one map. So ℓ ≡ 1. Two parallel cells a, b are then joined, since a ; b⁻¹ is a loop.

*Level n* is the same with ⟦Sⁿ⟧. A free n-loop that is freely homotopic to a constant one is trivial. So the space of morphisms is contractible, as `sheet-section-6-two-forms.md` items 3 and 4 claim.

**The lemma this needs, which is not written:** a structure σ on A induces a structure on [K, A] for K = ⟦Sⁿ⟧ (free on cells of type ≡), pointwise, and evaluation at a point of K is a morphism.
- For a based sort, restrict to the part over the constant loops of the base, as item 3 says.
- For an operation with several inputs from the sorts, (X, X ▸ X), the pointwise operation needs a map [K, A] ⊗ [K, A] → [K, A ⊗ A], which comes from a diagonal K → K ⊗ K. For a K that is free on ≡-data, this exists, since a map out of K is a choice of ≡-data in K ⊗ K. Its coassociativity up to ≡ follows from uniqueness out of K. The cells r of Σ then hold pointwise, because the Gray interchangers between ≡-cells are invertible.
- I have argued this but not checked it. It should be stated as a lemma before the spec relies on items 3 and 4. For directed cells it needs (PW), as item 3 says.

### 3.4 What (nat) also gives: no covariance condition on terms

With (nat) the cells ν_s(h) of the type of a morphism need not be defined by recursion. ν_s(h) is (nat) for s over the earlier part of the signature. This is well founded: the morphisms of Σ_{<r} are defined before r, and (nat) needs only morphisms, not the universal structure. So the condition can be weakened.
- Only the **types** S, T of the terms in a signature must be `lim` expressions, so that S(h) and T(h) are defined.
- The terms themselves may pass through anything, opaque definitions and X\X included.
- This closes the gap of §1.2. The condition at the end of §6.4 ("the terms inside a signature may pass only through `lim` expressions") is then needed only for the version without (nat).

## 4. §§4.2, 4.4–4.7

- **§4.2.** The corrected version is right. A pattern is a context that contracts to a pasting context, so it may contain cells of type ≡. The counterexample of `ad-hoc-primitives.md` §2.2 is correct: a cell d : P ≡ Q between terms with other formers, moved along c, needs the pattern (p, q, d : p ≡ q). Over a plain pasting context p ≡ q is accepted only when p and q have the same value. It also bears on §3.4: without (nat), ν_s at a coherence over a context with ≡-cells is one instance of the corrected rule, and with a plain pattern it would be a recursion on dimension.
- **§4.4.** Right. n = −2: C → ⊤ is invertible, so C is contractible. n = −1: the diagonal C → C × C is invertible, so C is a proposition. n ≥ 0: every parallel pair of (n+1)-cells is ≡ to (1_x, 1_x) for one x. So every (n+1)-cell is degenerate, and parallel ones agree, in the directed sense. The entries s with s ; δ_n ≡ 1 are enough. With r the source face, r ∘ δ_n = 1, so s ≡ r ∘ δ_n ∘ s ≡ r, and δ_n ∘ r ≡ δ_n ∘ s ≡ 1.
- **§4.5.** Right as a reformulation. As noted there, it is still to check that the heads allowed in patterns stay decidable.
- **§4.6.** Right. The initial object of the slice over t⁻ is the map from the initial object. The dropped components are determined by d° only up to ≡, which is all that is needed.
- **§4.7.** Right, given (shape) first, as stated.

## 5. §7

- **(prod).** The cases n = 0 and n = 2 are (A1) and (C1′). n = 1 holds, and n ≥ 3 follows from n = 2 by splitting the left block. The reservation is real: the map in (prod) uses projections that come from the case n = 0. So the statement is one family, read in order of n.
- **(full).** Both directions check out.
  - Right to left, at X := Img(g) with h := 1, gives (img).
  - Left to right, at X := L := B, G := Core(B) and k := 1, gives (gen).
  - The converses are as stated. The step "the image over L equals the image over X, as p is fully faithful" is right: fullness of p makes the arrows of L between points of X the arrows of X.
  - "Core and Img are inverse to each other" is a fair summary.
- **§7.3.** The Adian–Rabin argument shows that no decidable condition says when an object is the first structure of a signature. So a general comparison rule would have to list its cases. I agree that (prod) and (full) are two such lists and not one.

## 6. The five-clause rule (`ad-hoc-primitives.md` §2.3, and `rules-from-wanted-results.md` §6.2 after PR 3006)

*Added after the coordinator pointed to §2.3 as the current version. Two questions: does it contain BREP, and do last structures exist?*

### 6.1 It contains BREP

Every clause of BREP and every use I found is an instance or is derivable. The construction is that of §3.2, with Φ a cone target over Γ, Δ.
- **∀Δ.Φ** := the limit Φ[U], at the first structure U. This is a `lim` expression over Γ.
- **π_σ** := Φ([σ]) composed with the universal cone of Φ[U]. Φ([σ]) is defined because Φ is covariant in X. Its arrows may be arbitrary terms over Γ, Δ, such as z and s z in Hom_X(z, s z) (`binder-representability.md` §1). The action on those arrows is (nat) for them. With the recursion of `sheet-section-6-two-forms.md` it would not be available for every arrow (§§1.2, 3.4).
- **Λ_Δ c** := the factorisation through the limit Φ[U] of the cone c[υ] : Φ(W)[U]. W is over Γ.
- **(BREP-β):** π_σ ∘ Λc ≡ Φ([σ]) ∘ c[υ] ≡ c[σ]. The first step is the limit's β. The second is (nat) for c at [σ], with S = W over Γ.
- **(BREP-η):** by the limit's uniqueness and (unit).
- **(higher), Λ on cells:** the same, with c a cell between bodies, (nat) one level up, and the limit's lifts of cells.
- **(BREP-cone):** h ∘ [σ] ≡ [τ] by uniqueness, which comes from (nat) at c := [X] and (unit).
- **(BREP-mark) and the labels** are no longer rules.
- **Uses at the generic model:**
  - B.1's generic operations are the entries of υ.
  - `grpd-datum.md` (v): the datum of μΔ is the datum entries of υ.
  - (BREP-label) needs no rule.
  - `chapter8-brep.md` (E1), the list apex, is §4.7 with (shape).
  - The mixed instances, such as the hom of ℕ from 0 to 1, are Φ[U] with Λ and β as above.

**(nat-β): take the version at every structure (`rules-from-wanted-results.md` §6.2, PR 3006), not the one at [υ] (§2.3).**
- *The version at [υ] is too weak.* The counterexample of §6.2 there is right. For Σ = (X, E : 1_X ≡ 1_X) the first structure is ∅, so a clause at [υ] says nothing about terms with a source S(X). The twisted reading nat′, which moves nat along S(E_τ) ; c[τ], satisfies (form), (lift), (unit), (nat) and the clause at [υ]. At σ = (S¹, rotation) the closed cell nat′_{1_X}(1_σ) is the loop of S¹.
- *The Lemma that (nat-β) at every 1_σ determines nat_c(h): checked at argument level, within its stated scope* (targets of Σ and T are `lim`, S is `lim` after currying and unfolding).
  - The step that needs care is that the difference δ(h) of two readings is natural. Treat the second reading as a second former nat′, so that δ := nat′⁻¹ ; nat is a term over Σ^→. Σ^→ has two sorts, the entries of Σ on each, the map h and its cells. Then (nat), in either reading, applies to the cell term w ; δ.
  - Its source V is over the context, so the restriction to V-sources is used exactly where it is needed.
  - The morphism (U, U, 1) → (A, B, h) of (Σ^→, w)-structures exists: its components are [σ] and [τ], for the (Σ, w)-structures (σ, w) and (τ, w ; S(h)), and its square is uniqueness out of the first structure of (Σ, w).
  - δ(1_U) is trivial because both readings satisfy (nat-β).
  - Only the existence of some cell w ; δ(h) ≡ …, one level up, is used, so the ambiguity at that level does no harm.
  - The scope is stated honestly. ⊤ ⊔ X as a target, and |X| as a source with X in the target, are not covered.
- *From BREP:* nat_c(h) := β, then cone_h, then β⁻¹. At h = 1 it is β ; cone_1 ; β⁻¹. Clause (C3) of `binder-representability.md` §2, cone_1 ≡ 1, makes this the coherence cell. So BREP gives (nat-β), and the proposition holds with it in both directions.

### 6.2 Last structures exist

Under the conditions of §2.3 (sources linear, targets covariant `lim` expressions, X allowed in targets), in a presentable ambient: **yes, by a standard theorem**.
- **Colimits are created on carriers.** A linear S preserves colimits. A ⊗ – and – ⊗ A do, since ⊗ is biclosed. A × – does, since the ambient is cartesian closed. A ×_K – over a groupoid K does, since a map into a groupoid is exponentiable (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2). For a diagram σ_i on X_i with X := colim X_i, the maps S(X_i) → T(X_i) → T(X) give exactly one S(X) → T(X) that makes the injections morphisms. T only needs to be a functor for this, not to preserve anything.
- **Cells as entries.** An entry r : u → v between terms S(X) → T(X) is a map S(X) ⊗ ⟦Dᵏ⟧ → T(X) with given ends. S(–) ⊗ ⟦Dᵏ⟧ is linear again. Entries of type ≡ are the same over the free ≡-disk. So these are also created on carriers.
- **Presentability.** Structures are an iterated lax equaliser of accessible functors whose source functor preserves colimits. Such a lax equaliser is presentable (Nikolaus–Scholze, *On topological cyclic homology*, Prop. II.1.5, for ∞-categories, recalled). A presentable category has a terminal object, and that is the last structure.
- **Streams** (hd : X → A, tl : X → X) and the trees with branching over a groupoid meet the conditions, so they exist.
- **What is excluded, rightly.** A constant source ⊤ → X is not linear, and a last pointed structure would be another universal property. X ×_A E over a base A that is not a groupoid is excluded too, and that is the counterexample of spec §9.3.

**Two caveats.**
1. This is existence in the ambient (∞,1)-category of ω-categories. The kernel's (lift) and (uniq) at sign − are about ≡-cells, which this gives. Directed cells into a last structure come from (lift) at the apex W ⊗ ⟦D¹⟧, which is linear, so they are fine too. But this uses (shape) or the tensor W ⊗ ⟦D¹⟧ as a first structure.
2. Accessibility of T: a covariant `lim` expression is a finite limit of accessible functors, so it is accessible. Wider T, such as ⊤ ⊔ X for the conatural numbers, would also do, as §6.3 there says.

That (nat) holds at the last structure is a separate question, owned by "Review the conservativity reduction proof".

### 6.3 Three arguments of `ad-hoc-primitives.md` §2.3 (later version): (nat-β) determines nat, "Composites", Lemma U

*Asked by the coordinator, with the last structure looked at hardest.*

- **(nat-β) determines nat_c(h).** It holds as written, and for both directions alike. No universal structure of Σ or of Σ_σ is used. The fixed structure (A, σ) is in the context, and the varying one is (B, τ, h).
  - At a last-type Σ the proof is unchanged. A morphism h : σ → τ between arbitrary structures is reached from 1_σ, whichever direction the universal one has.
  - **What it needs, and where the last direction matters:** (nat) for the signature Σ_σ. Σ_σ adds to Σ the entry h : A → X, with a constant source, and the cells h_d. For a last-type Σ, the signature Σ_σ is of neither type. Its sources include those of Σ: linear ones, among them A ⊗ X and |X| (Core is ∀(e : |W| → Y)).
  - So (nat) must be sound for every signature whose sources and targets are expressions on which maps act, not only for those with `lim` sources that Theorem R covers. This is the point to give to the soundness reading of "Review the conservativity reduction proof". I see no failure. The relational reading needs only that S acts on spans, and |–| and A ⊗ – are functors, so they do. But it is not covered by Theorem R as written.
- **Composites.** Holds by the same argument, with f and σ fixed in the context. The direction plays no part.
- **Lemma U.** Holds for both directions.
  - Step 1, last direction: (nat) at c := [X] : X → U, with source the sort and target U over Γ, gives [σ] ≡ h ; [τ]. At τ := υ with (unit) this is k(h) : h ≡ [σ] for h : σ → υ.
  - Step 2: the contraction of (h′, ℓ) runs along the telescope of a morphism. First (h′_X, ℓ_X), then each (h′_d, ℓ_d), whose type after the first contraction is h_d ≡ h′_d. This is the corrected one-rule pattern of §4.2, which allows k(h′), a term with other formers, in the type.
  - It makes Lemma P of `pointwise-structures.md` unnecessary for uniqueness. That note is changed to say so.


## 7. Open items from this check

| Item | Owner |
|---|---|
| The lemma of §3.3 is written out in `pointwise-structures.md`. Uniqueness no longer needs it (Lemma U, §6.3). It needs (C1′) for operations with several inputs from the sorts | done here |
| (nat) at sign −, §6.3, and a stream counterexample attempt; (nat) for mixed signatures such as Σ_σ with linear sources (§6.3 here) | "Review the conservativity reduction proof" (agreed) |
| The table of §6: sources at sign + are `lim` (§3.1); (nat)'s premise context is exactly Γ, Σ (§1.1) | "Find what was smuggled into the kernel", author of the note |
| Canonicity with (nat) and (nat-β), and (nat-β) outside the Lemma's scope (⊤ ⊔ X targets; source |X| with X in a target) | "Build comparison cells for closed binders" (coordinator's assignment) |
| If §6.2 is adopted: drop the covariance condition on terms, keep it on their types (§3.4) | "Rewrite the kernel summary sheet" |
