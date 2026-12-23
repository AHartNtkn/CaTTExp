# Objects over an arrow, and equivalences tested at points

*2026-12-22, S90. By "Verify the repaired inner interchange proof", as a proposal. In-house, argument level. **§§2–5 are checked** (`reviews/collage-rule-check-2026-12-22.md`, `reviews/eq-pt-check-2026-12-22.md`; §4.1's source in `reviews/collage-without-sub-check-2026-12-22.md`), and the corrections are applied. §8 is checked and repaired (`reviews/core-without-sub-check-2026-12-22.md`). §6 and §9 are unchecked. Citations are marked. Items 1–8, (EF), (SEG) and (D)^k are those of `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md` (r6) and `k-core-by-homs.md`. All constructions are at sketch level.*

## 0. Outcome

1. **(COLL) is sound**, in the ambient and in the coinductively complete model, in every dimension (§2).
2. **(COLL) is one more row of the lifting rule**, with a finite premise: two `inv` marks replace "preserves the cartesian and cocartesian cells" (§3). It is equivalent to one statement about terms the kernel already has: every Z → I is the collage of its fibres along its crossing arrows.
3. **(COLL) is density restated, level by level.** The other rules already compute the homs of that collage, so the canonical map K(Z) → Z is fully faithful and hits every point. (COLL) says that it is then an equivalence. Conversely (COLL) gives that principle for every fully faithful map (§4). With (EQ-pt) in the kernel, (COLL) is a lemma, proved without SUB or a core (§4.1). At each finite level the principle is equivalent to density. For W with no bound on its non-invertible cells, only density ⟹ the principle is known.
4. **So the rule to take is the principle itself, not (COLL):**

```
(EQ-pt)   Γ ⊢ v : J → W,     J, W, v not mentioning w
          Γ ⊢ the comparison [⟦D¹⟧, J] → (J × J) ×_{W × W} [⟦D¹⟧, W]  inv         (v is fully faithful;
                                                       [⟦D¹⟧, –] is the lax cotensor)
          Γ, w : ⊤ → W ⊢ j : ⊤ → J,   e : v ∘ j ⇒ w  inv                         (v is essentially surjective)
          ⟹  v inv,  by evidence
```
   A fully faithful and essentially surjective functor is an equivalence. The kernel cannot prove this now: for objects with non-invertible cells above level 1 it is r6's open question.
5. **What (EQ-pt) buys** (§5): (D)^k at every finite k, so the k-cores without SUB; (COLL); the equivalence between profunctors and objects over I; and (INV-pt), so the clause "(FULL-mark) at maps" can go. The count of primitive assumptions does not rise.
6. **SUB is not needed for the groupoid core either** (§8). (MIX-refl) and (MIX-iso) follow from rules already in the spec, at evidence, without (EQ-pt).
7. **The adjoint (EXP)** is sound and independent in purpose. It is not needed for the cores. Its real use is mapping objects over an arbitrary groupoid base, (J1) (§6).

**Recommendation.** (EQ-pt) has passed its check. Take it in place of (FULL-mark) at maps, narrow SUB as planned (`groupoid-core.md` §§1.24–1.27), move `grpd_k` to its cotensor datum, and then drop SUB's k-cores. r6 then asks whether (EQ-pt) is derivable, which is a question about redundancy and blocks nothing. It is open; `eq-pt-derivability.md` shows that the missing part is exactly (CF-1) for v.

## 1. Notation

Z → I has fibres Z₀, Z₁. Z₀ → Z is a sieve and Z₁ → Z a cosieve, both fully faithful. Put H_Z := Z₀ ×_Z [I, Z] ×_Z Z₁, with ends s : H_Z → Z₀ and t : H_Z → Z₁, and with its universal cell λ : i₀ s ⇒ i₁ t. H_Z acts and is acted on:
- Q_s(Z) := [I, Z₀] ×_{Z₀} H_Z, the pairs (a : x′ → x, u : x → y), with act : (a, u) ↦ u ∘ a;
- Q_t(Z) := H_Z ×_{Z₁} [I, Z₁], the pairs (u : x → y, b : y → y′), with act : (u, b) ↦ b ∘ u.

There are canonical families of arrows of H_Z, act(a, u) → u over (a, 1), and u → act(u, b) over (1, b). They are the cartesian and the cocartesian lifts.

## 2. Soundness of (COLL)

> **(COLL)** For Z, A over I, restriction is an equivalence from maps Z → A over I to triples (f₀ : Z₀ → A₀, f₁ : Z₁ → A₁, φ : H_Z → H_A over f₀ × f₁) with φ a map of bifibrations. The same holds for cells, read as maps out of Z ⊗ Dᵏ → Z → I.

**Step 1: objects over I are bimodules** [cited]. Gepner–Heine, *Colimits in Oriented Category Theory* (arXiv:2608.02592), Theorem 4.1.6: for V semicartesian, presentably monoidal, with empty initial object, V-Cat/D¹ → V-Cat × V-Cat is a cartesian fibration with fibre V-Fun(D, P_V(C)) over (C, D). Here V is the theory itself with ×. So a map Z → A over I is a triple (f₀, f₁, m) with m : Z(–, –) → A(f₀–, f₁–) a map of bimodules. An in-house proof through the two-coloured enriched nerve is `conjectures/answered/oriented-descent-without-straightening-2026-12-22/response-cosieves.md` §1. It works in the coinductive theory directly.

**Step 2: bimodule maps are maps of bifibrations.** H_Z → Z₀ × Z₁ is a bifibration with fibre Z(x, y) over (x, y) [cited: *Fibrations in Oriented Category Theory*, arXiv:2607.18418, Theorem 4.1.5 and Corollary 4.1.8]. Pull A back along f₀, f₁ (Step 1's cartesian lifts), so that A and Z have the same fibres X, Y and f₀ = f₁ = 1. Let M, N be the two bimodules. H is a functor, so there is a map

  Bimod(M, N) → BiFib_{X × Y}(H_M, H_N).

- *At M = X(–, x) × L × Y(y, –):* H_M is the free bifibration on L over (x, y), by the free cocartesian and the free cartesian fibration (r6 item 8; DJ_L). Both sides are Map(L, N(x, y)), by evaluation at the identities.
- *Colimits.* Every M is a colimit of such bimodules (the two-sided bar construction). BiFib_{X × Y} with preserving maps is Fun(X^op × Y, Cat), by straightening over Y in the slice over X and then over X. So a cocone of bifibrations that is a colimit on each fibre is a colimit. H turns colimits of bimodules into such cocones, because the fibre of H_M is M(x, y). So both sides send the colimit to a limit. ∎

This uses that the two sides are functors and that straightening is an equivalence. It does not need the straightening of H_Z to be identified with Z(–, –).

**Cells.** A k-cell between maps Z → A over I is a map Z ⊗ Dᵏ → A over I, so it is the case of maps for the object Z ⊗ Dᵏ → Z → I. Its fibre over ε is Z_ε ⊗ Dᵏ: {ε} → I is a fibration, so base change preserves colimits, and at globes this is a count of basis cells. The crossing arrows H_{Z ⊗ Dᵏ} contain the lax naturality cells. So lax cells need no separate argument. *Not claimed:* that these triples are the same as cells H_Z ⊗ Dᵏ → H_A. An arrow of H_A is a lax square, so this is plausible, but it needs a side condition that I have not worked out. The rule does not need it.

**The coinductive model.** It is a full reflective subcategory of the ambient, closed under limits, and it contains I. So Z₀, Z₁, H_Z and the maps between them are the same in both, and (COLL) restricts. For cells one also needs (L(Z ⊗ Dᵏ))_ε = L(Z_ε ⊗ Dᵏ), with L the completion. X → LX is ∞-surjective, ∞-surjective maps are stable under pullback, (LX)_ε is complete, and L inverts ∞-surjective maps (Ozornova–Rovelli–Walde, arXiv:2603.11005, Lemma 5.28 to Corollary 5.31, as read in the r6 response check §5).

**A second proof of soundness.** `conjectures/answered/invertibility-cores-exactness-r6-collage-2026-12-22.md` proves (COLL) in the coinductive ambient without two-variable straightening. It uses free bimodules, whose crossing object is a double comma, and then the bar resolution. Preservation at the higher levels of (CF-hom) is Lemma C of `reviews/cores-r6-partial-answer-check-2026-12-22.md` §1A: a map of lax commas induced by a morphism of cospans preserves the universal cells over a leg, at every level, when its comparison on that leg is invertible. `coll-ambient-homs.md` has a second reading of Lemma C and another proof of the same step. The remaining inputs are the ambient facts (h), (u), (n) listed there, Haugseng's bimodules over Δ^op_{/[1]}, and monadicity. All of it is at argument level.

*Cells in this proof.* It covers k-cells in the form used above, as maps out of Z ⊗ Dᵏ, with the crossing object of the whole cylinder. It does not show the other statement, marked "not claimed" above, about cells H_Z ⊗ Dᵏ → H_A. That one stays unclaimed, and the rule does not need it.

## 3. (COLL) as a kernel rule

**A finite premise.** φ is a map of bifibrations iff two canonical cells are `inv`:
- σ_s, between φ(act(a, u)) and act(f₀ a, φ u), as maps Q_s(Z) → H_A;
- σ_t, between φ(act(u, b)) and act(φ u, f₁ b), as maps Q_t(Z) → H_A.

Each is the vertical part of φ on the canonical family of lifts of §1. Being `inv` as a cell between maps out of Q_s includes its naturality cells at all cells of Q_s. That is preservation of distinguished cells at every level, because the n-cells of Z₀ are cells of dimension n − 1 of [I, Z₀] (the count of `dj-over-l.md` §15.3 (L1), (L2)). So no `dist` mark and no tower is needed.

**The row.** Tri(Z, A) is the context (f₀, f₁, φ over f₀ × f₁, σ_s inv, σ_t inv).

| Row | R | Which θ are admitted | Marks |
|---|---|---|---|
| COLL | 𝒦_{/I}(Z, A) → Tri(Z, A), h ↦ (h₀, h₁, H_h) | all, with the two marks as part of the target; a k-cell of Tri(Z, A) is a triple for Z ⊗ Dᵏ | (LIFT-inv) as at every row |

LIFT₀ gives h with cells h₀ ≅ f₀, h₁ ≅ f₁ and H_h ≅ φ over them. This has the style of the other rows.

**The same rule as one invertible map.** Let K⁰(Z) be the colimit with cocone i₀ : Z₀ → K⁰, i₁ : Z₁ → K⁰ and λ : i₀ s ⇒ i₁ t over H_Z. There are canonical 2-cells between λ_{act(a,u)} and λ_u ∘ i₀ a over Q_s, and between λ_{act(u,b)} and i₁ b ∘ λ_u over Q_t. They are λ's naturality cells at the canonical lifts. Let K(Z) be K⁰(Z) with these two families inverted, by pushouts along Q ⊗ D² → Q ⊗ D²_inv. All of this is in the kernel.

> **(COLL′)** κ_Z : K(Z) → Z is `inv`, for every Z → I.

A map K(Z) → A over I is exactly a triple, by the colimit's universal property at every level. So (COLL) and (COLL′) are equivalent.

*Example.* Z = [2] with 0, 1 ↦ 0 and 2 ↦ 1. Then Z₀ = [1], Z₁ = ⊤, and H_Z = (02 → 12) ≅ I. K⁰(Z) has the arrows 01, λ₀₂, λ₁₂ and a non-invertible 2-cell between λ₀₂ and λ₁₂ ∘ 01. Inverting it gives [2].

**Does it need more than DESC over I at both variances?** Yes. DESC over I covers cocartesian and cartesian Z → I. A general Z → I is neither. What DESC does give is the homs of K(Z), which is the next section.

**Canonicity row.** R is an equivalence in the model, natural in (Z, A), and its source and target are limits. So the row has the form of rows 47 and 51 (`kernel-soundness.md` §44): the displayed lift is the inverse of the glued restriction. I did not write it out, because §4 replaces the rule.

## 4. (COLL) is equivalent to "fully faithful and essentially surjective implies invertible"

**Proposition 1 (homs of the collage, from the existing rules).** K(Z) → I has fibres Z₀ and Z₁, and κ_Z is fully faithful.

*Proof.*
1. *Fibres.* Maps A → X^◁ over I are maps A₁ → X, where X^◁ is X × I with its end at 0 collapsed (`k-core-by-homs.md` §3, Step 2). So A ↦ A₁ is a left adjoint and preserves every colimit over I. It also gives (H ⊗ I)₁ ≃ H, since the arrows of X^◁ over 0 → 1 are their targets, and (Q ⊗ D²)₁ ≃ Q ≃ (Q ⊗ D²_inv)₁. The fibre over 0 is dual. So the fibres of K(Z) are Z₀ and Z₁. (DESC-univ) alone would not give the fibres of H ⊗ I for a general H (check, §1).
2. *Representables.* Let a : ⊤ → Z₀. Compare P := κ_Z^*(a ↓ Z) with a ↓ K(Z), both cocartesian over K(Z). The descent data of P are: a ↓ Z₀ over Z₀; the fibre H_a of H_Z over Z₁; and over λ the map (f : a → x, u : x → y) ↦ u ∘ f. Its comparisons at the two inverted families are associativity cells.
3. *A map θ : P → a ↓ K(Z),* by DESC₁ at the lax marking for cocartesian maps. Over Z₀ it is i₀ on arrows out of a. Over Z₁ it sends u to λ_u. That is cocartesian because λ_{b u} ≅ i₁ b ∘ λ_u, the family inverted over Q_t. The comparison over λ is λ_{u f} ≅ λ_u ∘ i₀ f, the family inverted over Q_s. So exactly the two inverted families are used, naturality cells included. This defines θ over K⁰(Z). It extends to K(Z) because restriction along Q ⊗ D² → Q ⊗ D²_inv is fully faithful on cocartesian maps (Lemma L, `dj-over-l.md` §15), and θ is cocartesian.
4. *θ is an equivalence.* κ_Z induces a ↓ K(Z) → P. The composite on a ↓ K(Z) is cocartesian and fixes 1_a, so it is the identity by DJ_L. The composite on P is the identity on each piece (f ↦ f and u ↦ κ_Z(λ_u) = u), with its comparisons, so it is the identity by DESC₁.
5. For a : ⊤ → Z₁ the same proof works with ∅ over Z₀.
6. *Generic sources.* [I, K(Z)] → (K(Z) × K(Z)) ×_{Z × Z} [I, Z] is a map of cartesian fibrations over the source copy of K(Z). By step 1, points of K(Z) are points of Z₀ or Z₁. So the map is invertible over Core(K(Z)), by (G-abs) and steps 2–5, and then everywhere by Lemma D⁻ (`rule-replacements.md` B.2). ∎

The same proof works for any bifibration H → X × Y in place of H_Z, with P glued by DESC₀ from a ↓ X, H_a and (f, u) ↦ f^*u, where f^* : H_x → H_a for f : a → x. The map a ↓ K(H) → P comes from DJ_L at 1_a. It gives a collage K(H) → I with fibres X, Y and crossing arrows H. This supplies the hom formula that `dj-over-l.md` §16.2 needed for cocartesian t only. No new rule is used.

**Proposition 2.** Given the other rules, (COLL) for every Z and (EF) for every W are equivalent, where (EF) is the conclusion of (EQ-pt).

*Proof.*
- *(EF) gives (COLL′).* κ_Z is fully faithful by Proposition 1. A point w of Z lies over 0 or over 1, since Core(I) has two points, so it lifts to K(Z).
- *(COLL) gives (SEG).* Let k : A → W lift to J on A₀ and A₁, with v : J → W fully faithful. Put M := A ×_W J. A fully faithful map is monic: full faithfulness lifts γ : v x ≅ v y, its inverse and both cancellations, uniquely (check, §2; no use of (EF)). So M₀ = A₀, M₁ = A₁, and H_M → H_A is an equivalence. Its inverse is a triple, so there is A → M over I. The composite A → M → A restricts to the identity triple, so it is the identity. M → A is monic and has a section, so M ≃ A and k lifts.
- *(SEG) gives (EF),* by `k-core-by-homs.md` §3, Step 2. That step is stated for every W and uses no induction. ∎

**So, is (COLL) just density restated?** At each finite level, yes:
- its *presentation* content, that the collage has the expected homs, is already derivable;
- its *new* content is (EF), and nothing else.

Density (D)^k is what (EF) gives by induction through homs at finite k. Conversely (D)_W gives (EF) at W, for every W: v is monic, points lift, and globes of dimension ≥ 1 lift by full faithfulness (check, §3). So (EF)^k ⟺ (D)^k at each finite k. For W with non-invertible cells at every level, (EF) ⟹ (D)_W is open. The cores do not need it.

**(EF) cannot come from the pseudo half of the rules.** r6's countable structure satisfies items 1–6 and all pseudo descent, and there the interval maps to the marked interval by a map that is fully faithful (the markings of the arrow objects agree after pulling back to the ends), bijective on points, and not an equivalence. The status relative to all of items 1–8 is r6's question.

### 4.1 (COLL) as a lemma of the kernel, without SUB and without a core

*Adapted from the researchers' note `conjectures/answered/invertibility-cores-exactness-r6-collage-without-sub-2026-12-22.md`, checked in `reviews/collage-without-sub-check-2026-12-22.md` (correct at argument level, R1–R6, which are included here).*

Propositions 1 and 2 use the core at two places: step 6 of Proposition 1 tests over Core(K(Z)), and the points of Z are sorted by Core(I). Neither is needed.

> **Lemma 4 (points over the arrow).** Let q : J → Z be a map with i_j : Z_j → J and q i_j ≅ z_j for the two fibre inclusions z_j. Then a generic w : ⊤ → Z lifts: there is a term ŵ : ⊤ → J with an `inv` cell e_w : q ŵ ⇒ w.

*Proof.*
1. For b : ⊤ → I let B_i(b) := ⊤_b ×_I ⊤_i, and c(b) : B₀(b) ⊔ B₁(b) → ⊤.
2. *c(0) and c(1) are `inv`.*
   - The ends of I are monic, by the meet argument of `truncation-of-initial-models.md` §5.2 (a sketch). So B₀(0) ≃ ⊤.
   - B₁(0) ≃ ∅. An equivalence of the two ends contains an arrow 1 → 0 over its parameter T. Glue the cocartesian family ∅ → ⊤ over d by (DESC₀). Its transport (FIB-tr) along that arrow is a map T → ∅, and ∅ is strict.
   - The coproduct unit laws finish it. The end 1 is the same.
3. *c(b) is `inv` for a generic b.* Let F := Full(I; b. c(b) inv), with l : F → I. Both ends lift by step 2, and d lifts by FULL's lifting rule. So the universal property of I gives r : I → F with l r ≅ 1. (FULL-mark) at the point r b gives c(l r b) inv. Transport it along l r b ≅ b.
4. Put b := p w. The pullbacks give w_j : B_j(b) → Z_j with z_j w_j ≅ w!. Set ŵ := [i₀ w₀, i₁ w₁] ∘ c(b)⁻¹. The comparisons q i_j w_j ≅ w! give e_w. ∎

No map I → ⊤ ⊔ ⊤ is used, and the lift is one term in the context of w.

> **Proposition 5.** κ_Z : K(Z) → Z is `inv` for every Z → I, by one use of (EQ-pt). So (COLL′), and with it (COLL), is a derived rule.

*Proof.* Lemma 4 at q := κ_Z is the second premise. For the first, consider

    Δ : [I, K] → (K × K) ×_{Z × Z} [I, Z],

over its **source** copy of K. Both sides are lax commas.

1. *Homs of a lax comma.* For u : P → C and v : B → C, the hom of u ↓ v from (p, r, f) to (p′, r′, f′) is the comma of v(–) f : B(r, r′) → C(u p, v r′) and f′ u(–) : P(p, p′) → C(u p, v r′). So its homs are again commas, with the two legs exchanged. A map of commas induced by a map of cospans with `inv` leg comparisons preserves the lifts at every level (Lemma C of `reviews/cores-r6-partial-answer-check-2026-12-22.md` §1A).
2. *Preservation from the action comparison.* Let T be a map over B between two such commas, and suppose that T(b_! h) ≅ b_! T(h) is `inv` **as a family over all pairs (h, b)**. Then T preserves the lifts at every level. The reason is that the hom of step 1 is also the comma of b ↦ b_! h, from B(r, r′) to the fibre over r′, and h′. In that form the hom map of T is a map of cospans, with leg comparisons the action comparison and an identity, so step 1 applies. An `inv` comparison at each point separately would not be enough. This is why K(Z) inverts the whole families over Q_s and Q_t.
3. *Descent over K.* A preserving map of fibrations over K that is `inv` over Z₀ and Z₁ is `inv`.
   - Over K⁰ this is DESC₁ with (DESC-cc). It holds in both variances, because K⁰ has a presentation for each: with Z₀ ← H pseudo and H → Z₁ lax, or the reverse with the cocone cell reversed. Eliminating the pseudo leg gives the same object in both cases, H ⊗ I with its ends attached to Z₀ and Z₁.
   - The two attachments along Q ⊗ D² → Q ⊗ D²_inv add no condition. Both fibrations are defined over K, so their transports are already invertible at the cell (Lemma L, Step 4, with L3, `dj-over-l.md` §§15.2–15.3). The attachment itself is the same for both variances, since D²_inv is unchanged when 1-cells and 2-cells are reversed.
4. *Reduction.* Δ is a preserving map of cartesian fibrations over the source K, by step 1. By step 3 it is enough to restrict the source to A := Z_j. That leaves d_A : (i_j ↓ 1_K) → (z_j ↓ κ), with A arbitrary and not only a point.
5. *The inverse of d_A.* View d_A over the **target** K, where both sides are cocartesian. Define θ back by step 3:
   - for A = Z₀, over Z₀ it is f ↦ i₀ f, and over Z₁ it is u ↦ λ_u. The second preserves lifts by step 2 and the family inverted over Q_t. They are glued by λ_u i₀ f ≅ λ_{u f}, the family inverted over Q_s;
   - for A = Z₁, the piece over Z₀ is ∅ by Lemma 4, step 2, and over Z₁ it is g ↦ i₁ g.
6. *Cancellations.* d_A θ ≅ 1 on each piece, compatibly over λ, so step 3 applies. θ d_A is a preserving endomap of i_j ↓ 1_K that fixes the identity section, so it is the identity by (tr-lift) and (tr-cc).
7. So d_A is an equivalence of objects, hence over A. This is the only point where the two variances meet, and it does not depend on either. By step 4, Δ is `inv`. ∎

- *Cells.* For the row's k-cells, apply Proposition 5 to Z ⊗ Dᵏ → Z → I. The crossing object is the one of the whole cylinder.
- *Evidence.* The instance is eqpt(κ; e₁; w. (ŵ, e_w, e₂)). e₁ contains the preservation evidence of steps 1–2, which is a recursion through all levels. By F4 (§5) it must be a finished certificate, with no open cyclic hypothesis under eqpt. It is, because K, κ and e₁ are built before w, and Δ is not used in its own proof.
- *Scope.* This instance is in row (II), as (EQ-pt) is: it holds in the coinductive model, and is not claimed in C with tower evidence.
- *What it rests on.* The meet argument (sketch), Lemma L Step 4 with L3, Lemma C, and the rules named. It does not show that (EQ-pt) is derivable.
- *What it changes.* Together with §2 the two results say different things. §2 says that (COLL) is true in the models. Proposition 5 says that the kernel proves it.

## 5. (EQ-pt) as the rule

> **Checked 2026-12-22** (`reviews/eq-pt-check-2026-12-22.md`): the rule holds. Its four additions F1–F4 are in the text below.

**Sound** in the coinductive model for all evidence, and in the inductive ambient C for evidence without towers. In C the map {0} → ℰ into the walking coinductive isomorphism meets both premises by towers and is not invertible. So (EQ-pt) belongs in row (II) of `kernel-soundness.md` §46.2, with every other rule that reads `inv` as an equivalence (F1).

**The cotensor must be lax** (F2). With the pseudo cotensor in the first premise the rule is false: ∂D² → D² meets both premises. A pseudo arrow with ends in ∂D² lies in ∂D², while in the lax cotensor the 2-cell is an arrow with constant ends that does not lift.

*Proof of soundness.* Taking fibres over a pair of points, the first premise says that Hom_J(x, y) → Hom_W(vx, vy) is an equivalence of (∞,ω)-categories. So Map(Dⁿ, J) → Map(Dⁿ, W) is an equivalence for n ≥ 1 once it is one for n = 0. At n = 0 it is an inclusion of components by full faithfulness, and it is surjective on components by the second premise. Globes detect equivalences. In enriched terms this is Rezk completeness (Gepner–Haugseng, arXiv:1312.3178). The second premise is read pointwise, which is allowed because the conclusion is a mark (`kernel-soundness.md` §44.3).

**Substitution, decidability.** Both premises are stable under substitution, since w is discharged. They are derivations that the evidence carries, as for (INV-pt) and FULL-uni. The head is eqpt(v; e₁; w. (j, e, e₂)). **No corecursive instance of a cyclic certificate may occur inside e₁ or e₂** (F4), the condition already imposed on ind (`kernel-soundness.md` §39.6). §9 looks at what happens without it.

**It gives (INV-pt), and with it (FULL-mark) at maps, for cells of every dimension.** Conventions: 𝒦(V, Z) has as k-cells the maps V ⊗ Dᵏ → Z, σ : Dᵏ → Dᵏ⁻¹ is the collapse, and [Dᵏ, Z] is the lax cotensor.

> **Proposition 3.** Let k ≥ 1 and let α be a k-cell of 𝒦(W, Z) with α ps and Γ, w : ⊤ → W ⊢ (w ; α) inv. Then α is `inv`, from (EQ-pt) and rules other than FULL. The faces of α may be lax.

*Proof.* Write α̂ : W → [Dᵏ, Z] for the transpose, and σ* : [Dᵏ⁻¹, Z] → [Dᵏ, Z] for the degenerate cells. Put J := W ×_{[Dᵏ, Z]} [Dᵏ⁻¹, Z], the pullback of σ* along α̂, and v : J → W.
1. *Maps into J.* h : V → W lifts to J iff (h ; α) inv.
   - If h lifts, h ; α is joined by an invertible cylinder to an identity cell σ*c, so it is `inv` by (S-conj).
   - If β := h ; α is `inv`, with source face c, there is an invertible 1-cell β → σ*c in 𝒦(V, [Dᵏ, Z]). It is the identity on the faces of β below the target, β⁻ on the target face, and the cancellation cell on top. Its components are `inv`, so it is `inv` by (LIFT-inv).
2. *σ\* is monic, so v is.* Over a point σ*c the fibre of σ* consists of c′ with an invertible θ : σ*c → σ*c′. The source face of θ is an invertible c → c′, so contract it. What remains is a target face τ with an invertible filler between τ and the identity. That is contractible. V is arbitrary, so this holds at every level.
3. *v is fully faithful.* Let Q := (J × J) ×_{W × W} [I, W], and let a : a₀ ⇒ a₁ be its generic 1-cell, in 𝒦(Q, W). Read it as a map ã : Q ⊗ I → W. The k-cell ã ; α of 𝒦(Q ⊗ I, Z) is determined by its restrictions along the generators of I (chapter 7's rule for ⟦D¹⟧, with parameters in Q). At the top cell of Dᵏ these are:
   - a₀ ; α and a₁ ; α, which are `inv` by step 1, because the ends of a lie in J;
   - the interchanger a ⊗ α, which is `inv` by (PS-fac), because α is the later factor and is ps.

   So ã ; α is `inv` by (LIFT-inv), and ã lifts to J by step 1. This gives a section of the comparison [I, J] → Q. The comparison is monic: [I, J] → [I, W] is monic, because v is; it factors through Q; and Q → [I, W] is monic, as a base change of v × v. A mono with a section is an equivalence.
4. *A generic point lifts*, by step 1 and the hypothesis at w.
5. (EQ-pt) makes v `inv`. So 1_W lifts to J, and α is `inv` by step 1. ∎

> **Corollary.** (FULL-mark) at maps. Let F := Full(L; x. (x ; α) ms) with inv ∈ ms and α ps, and let h = (u ; ι) : V → L. Then (h ; α) is `inv` by evidence.

*Proof.* ι ; α is ps by whiskering. For a generic w : ⊤ → F the point w ; ι ends in ι, so ((w ; ι) ; α) is `inv` by the clause at points. Proposition 3 at W := F gives (ι ; α) inv. Whisker with u, and use (S-conj) along the associativity cells. ∎

- *Where ps is used.* Only in step 3, at the interchanger a ⊗ α. For L = [I, Y] and α the universal lax arrow, that cell is not `inv`, v is not fully faithful, and the conclusion fails, as spec §6.8 says it must.
- *No circle.* The proof uses limits, cotensors, (LIFT-inv), (S-conj), (PS-fac) and (EQ-pt). It uses neither FULL, (INV-pt) nor Lemmas D^±. Proposition 1 above uses them, and nothing here uses Proposition 1.
- *Correction.* An earlier version did k = 1 with the marked cotensor P of pseudo arrows in place of [I, Z]. That works at k = 1. At k ≥ 2 no marked version is needed: σ* itself is not fully faithful, but its pullback along a ps cell is.

**What changes if the clause is dropped.**

| | With the clause at maps | With (EQ-pt) only |
|---|---|---|
| (h ; α) inv, h ending in ι | found by the judgment, by a syntactic match | by evidence, a fixed term in the evidence for α ps |
| (INV-pt) | derived, through FULL | derived, without FULL |
| Where the kernel assumes that points detect | the clause at maps | (EQ-pt), for maps, and cells follow |
| FULL | two clauses in (FULL-mark) | the clause at points only |
| Evidence layer | `can` feeds `ps` evidence to the clause | `can` feeds it to (PS-fac); one new evidence head, for (EQ-pt) |
| Gluing | row 48 | the row for (EQ-pt) below |

- *The loss* is the automatic mark. Every use of the clause that I found, in the spec and the notes, goes through (INV-pt), which is stated at evidence already (spec §3.3). So no derivation there has to change. In Rocq, a search for (INV-pt) finds only `rocq/Descent/FibTrPointwiseCC.v`, the example that shows ps is needed.
- *Decidability is not affected.* (EQ-pt) is applied only where the evidence names it, so the mark judgment gets no new search.
- *The other direction fails as far as I know:* the clause at maps does not give (EQ-pt), which is about 1-cells between objects and yields density.

**Canonicity row** (F3; the full argument is `reviews/eq-pt-check-2026-12-22.md` §3). Mark transfer for `inv`:
1. *Syntax.* v is `inv` by the rule, so Gv is an equivalence.
2. *First premise on totals.* G and the totals preserve pullbacks and the **lax** cotensors by disks, so X_J → X_W is fully faithful. G need not preserve the pseudo cotensor.
3. *Second premise.* A glued point of W̃ is a closed point w, a point x of X_W and a path s(x) ≅ [w]. Every x arises, because every point of GW is joined to a closed term. So X_J → X_W hits every point.
4. *Conclusion.* It is an equivalence by soundness in C. The glued premises are equivalences and not towers, so F1 does not arise.
5. *Diagrams.* At a vertex k, restrict to k/J, where k is initial, and use 1–4.

The rule produces only a mark, and its transport is that of `inv`. At a closed point w, v⁻(w) is joined by an `inv` cell to the supplied lift j[w].

This is easier than a row for (COLL), because no lift has to be chosen: `inv` data are unique up to contractible choice.

### Comparison

| | SUB narrowed to the k-cores | (COLL), k-cores derived | (EQ-pt), k-cores derived |
|---|---|---|---|
| Kind | former with 4 rules, schematic in k | one LIFT row | one rule concluding a mark |
| Mark clauses | (SUB-tail), read by (OBJ-k) | the two marks of the premise | none; (FULL-mark) at maps becomes derivable |
| k-cores | direct, for every k at once | T_k for each numeral k, with nested terms | the same as (COLL) |
| Density, detection of equivalences | not known | yes | yes, and directly |
| Profunctors X ⇸ Y as objects over I | K(H) and its homs only | equivalence with objects over I, maps included | the same, through (COLL) |
| Maps into a cone, a suspension or a collage | not by this rule | yes | yes, through (COLL) |
| Cost | the rules are already in the spec | a new object of triples in the premise | the T_k become opaque definitions, whose proofs (closure, monicity) are checked sketches |

- *Strength.* (EQ-pt) and (COLL) are equivalent (Proposition 2). Each gives (D)^k, hence the k-cores T_k, at every finite k. **The converse is open:** SUB's k-cores are not known to give (D)^k. r6's equivalence is about the terms T_k, not about SUB's former, which says nothing about a mono J → W. An earlier version claimed equal strength. So replacing SUB's k-cores by (EQ-pt) may strengthen the kernel.
- *What T_k rests on.* Closure of the k-test and monicity, which are checked sketches, and the groupoid core T_1 (§8).
- *What has to come first.* `grpd_k` must move to its cotensor datum s : [Dᵏ, X] → [Dᵏ⁻¹, X] (`grpd-datum.md` §7.1.4). T_k(X) is an initial-model term, so it is not a legal target for an operation on an INIT sort. `groupoid-core.md` §1.28 plans this.
- *Uniformity in k.* SUB takes the k-core of an object for all k by one schematic rule. With T_k each k has its own term. k is an external numeral in both, so this affects size only.
- *Directed J and dependent elimination.* None of the three gives a directed J. DJ_L already is one, for cocartesian families, and the all-map form is false (`dj-over-l.md` §16.10).
- *Worked example.* X, Y with a profunctor given by a bifibration H. With any of the rules, K(H) exists and has the right homs. To define a functor from an arbitrary Z → I into K(H) by its values on Z₀, Z₁ and the crossing arrows, one needs Z ≃ K(Z), so (COLL). With SUB alone no way to get this is known, except when Z is itself built as a collage.

## 6. The adjoint (EXP)

**(EXP)** For p : E → B cocartesian or cartesian, and Y → E, there is Π_p Y → B with maps W → Π_p Y over B corresponding to maps W ×_B E → Y over E.

- *As a row.* R : 𝒦_{/B}(W, Π_p Y) → 𝒦_{/E}(W ×_B E, Y), all θ admitted. A k-cell on the right must be a map out of (W ⊗ Dᵏ) ×_B E, **not** out of (W ×_B E) ⊗ Dᵏ. The two differ (the same point as the domain of E_v in spec §9.2), and the second reading would be unsound.
- *Sound.* In the ambient by Gepner–Heine (2608.02592, Theorem 1.8.11: a cocartesian fibration is exponentiable). In the coinductive model Π_p Y is complete when Y is: W → LW is ∞-surjective, so its base change along p is, and L inverts it.
- *What it gives.*
  - **(J1)**, mapping and iso objects over an arbitrary groupoid base (`universe-classifiers-higher.md` §3.3). Every map into a groupoid is a cocartesian fibration, so (EXP) applies, and FULL cuts out the isomorphisms. This removes the restriction to finitely presented test bases in Theorems A and A′ there. It is the best reason for (EXP).
  - Relative functor objects Fun_B(E, F) for E cocartesian over any B, and object-level limits of families along p.
  - The dual D_Z(X) of `truncation-from-homs.md` §8.2. That use is already served by (G-abs) and DESC^−.
  - (SUSP) at finite posets (`reviews/density-susp-posets-2026-12-22.md` §3), where maps into a suspension are computed by (COLL) without (EXP).
- *What it does not give.* Density, by any argument I know. It constructs objects, and (EQ-pt) detects equivalences, so neither replaces the other.
- *Narrower version.* (J1) needs only B a groupoid. That is a dependent product over a groupoid, the object form of (G-abs), and it may be derivable from less. This is open.

## 7. Status of the checks

| Part | Status |
|---|---|
| (EQ-pt): soundness, canonicity row, (D)^k | checked, `reviews/eq-pt-check-2026-12-22.md` |
| §2 Step 2, §3's finite premise, Propositions 1–3 | checked, `reviews/collage-rule-check-2026-12-22.md` |
| (EXP), §6 | unchecked |
| The groupoid core, §8 | checked, repairs applied and read a second time |
| The corecursive form, §9 | unchecked |

## 8. The groupoid core without SUB: (MIX-refl) and (MIX-iso) are derivable

> **Checked 2026-12-22 (`reviews/core-without-sub-check-2026-12-22.md`): the result holds, with four repairs, applied here.** The repairs are the proofs of Lemma 2, Lemma 3 and (MIX-iso), and the inner-gap case of (SUB-tail). I read each replacement proof again and agree with all four. Where I made a step explicit, the text says *added on second reading*.

*2026-12-22, answering `groupoid-core.md` §1.28. In-house, argument level. Notation of §1.6 there: Z/I is the lax cotensor, with maps X ⊗ I → Z; I\ᵐZ is the marked residual; Core(Y) := lim(Y →^{η} (Y ⊗ I)/I ←^{j} I\ᵐ(Y ⊗ I)); t_f := m ∘ (f, 1_I) : (W, I ▸ Y ⊗ I).*

*Names.* This section was written when SUB was a rule. Its (SUB-uni), (SUB-cons), (SUB-η) and (SUB-tail) for Core(Y) are the spec's derived (CORE-uni), (CORE-cons), (CORE-η) and (CORE-tail) (§6.9), and (SUB-lift) is (CORE-cons).

**Result.** Both rules follow from rules already in the spec, **at evidence**, for cells of every level, with lax families of any parameter object. (EQ-pt) is not used and does not have to be widened. So SUB-η and SUB-tail hold for Core(Y), and Core(Y) is `grpd_1` by the cotensor datum. §1.6 there says that SUB-tail does not follow because the gap-mark clauses never eliminate a mark. As clauses of the bare judgment that is right. The row (×-out) does eliminate it.

### 8.1 Three lemmas

**Lemma 1 (a gap mark can be used).** Let t : (W, I ▸ Z) have mix(W|I), and let θ be a j-cell of 𝒦(X, W), j ≥ 1, X arbitrary. Then the top cell of t ∘ (θ, 1_I) : X ⊗ Dʲ ⊗ I → Z, written t(θ ⊗ e), is `inv` as a (j+1)-cell of 𝒦(X, Z).

*Proof.* By (×-out) at level 0 there are t̂ : W × I → Z and an `inv` cell t̂ ∘ κ ≅ t. By (S-conj) it is enough that κ(θ ⊗ e) is `inv` in W × I. Its two projections are the top cell of X ⊗ Dʲ ⊗ I pushed through a map that forgets I, and through one that forgets X and Dʲ. Both are degenerate, so they are `inv` by (COH-inv). A cell into a product is `inv` when its projections are, by (LIFT-inv). ∎

No step looks at the points of X, so θ may be lax in X. The same proof works for blocks on either side of the gap, for two generic cells a, b in place of θ, e, and with I on the left.

*Limit of the lemma.* The two shape inputs must be next to each other. If an arbitrary input B stands between them, a cell at one and a cell at the other do not form a cell at one shape input, and "the mixed cell" is not a statement of the kernel. The first version of §8 overlooked this in three places.

**Lemma 2 (homs of a suspension).** Let ΣY be Y ⊗ I with its ends collapsed to s and t, and let φ : Y ⊗ I → ΣY. The transpose φ̂ : Y → Hom_{ΣY}(s, t) := {s} ×_{ΣY} (ΣY/I) ×_{ΣY} {t} is `inv`.

*Proof.* Let H := Hom_{ΣY}(s, t), let c : H ⊗ I → ΣY be its universal cell, and let c₀, c₁ be the constants at s and t. By DESC₀ glue P over ΣY from the fibres ⊤ and Y along the diagonal Y → Y × Y over Y. By DESC₁ for cocartesian maps there is a cocartesian θ : P → s ↓ ΣY over ΣY with θ_s(pt) = 1_s and θ_t = φ̂. Let ψ : H → Y be the transport tr_c of P along c (spec §9.2, (FIB-tr)).
1. *ψ φ̂ ≅ 1.* The cell c ∘ (φ̂ ⊗ I) is joined to φ by an `inv` cell. So by (tr-nat), ψ φ̂ is the transport of P along φ. By DESC₀ that is the second component of the diagonal, 1_Y.
2. *tr_c of s ↓ ΣY takes 1_s to 1_H.* The cell from 1_s to f over f with identity filler, for f generic in H, has cocartesian components and naturality cells with identity fillers. So it is distinguished, and (tr-cc) applies with W := H.
3. *φ̂ ψ ≅ 1.* θ is cocartesian, so (tr-map) gives an `inv` cell θ_t ψ ≅ tr_c(θ_s pt) = tr_c(1_s) ≅ 1_H. ∎

The proof does not use the uniqueness half of DJ_L, whose in-house argument (`dj-over-l.md` §12.4) goes by coinduction on homs and is not a kernel derivation. It does use that s ↓ ΣY → ΣY is cocartesian with the expected distinguished cells (DJ-cocart_L, a checked sketch).

**Lemma 3 (cells of the marked residual).** Let c be a k-cell of 𝒦(V, I\ᵐZ), k ≥ 1. If its evaluations at 0 and at 1 are `inv`, then c is `inv`.

*Proof* (uses (MIX-iso), whose proof below does not use this lemma). Testing c itself at e is not possible, because V stands between I and ⟦Dᵏ⟧ in (I, V, ⟦Dᵏ⟧ ▸ Z). So test j c, where j : I\ᵐZ → Z/I.
1. j c is a map V ⊗ Dᵏ ⊗ I → Z, with Dᵏ and I adjacent. It is `inv` by (LIFT-inv) for the cotensor: at 0 and 1 by hypothesis, at e by Lemma 1.
2. j c has the mark mix(V, ⟦Dᵏ⟧ | I), as a cut of the marked map of j. By (MIX-iso) its inverse and the cancellation cells have the mark too *(added on second reading: this is where (MIX-iso) is needed)*. So the rows (×-out) and marked evaluation act on all of its `inv` data, and give an `inv` cell c′ with the boundary of c and j c′ ≅ j c.
3. That comparison is `inv`, so it is marked by (MIX-iso). Uniqueness in the same two rows gives an `inv` cylinder c′ ≅ c. By (S-conj), c is `inv`. ∎

### 8.2 The two rules

**(MIX-refl)** *If t_f has mix(W|I), then f ∘ θ is `inv` for every cell θ of level j ≥ 1 of 𝒦(X, W).*

*Proof.* Consider the j-cell φ̂ ∘ f ∘ θ of 𝒦(X, ΣY/I). It is `inv` if its restrictions to 0, 1 and e are, by (LIFT-inv) for the cotensor. At 0 and 1 it is constant at s and t. At e it is φ applied to t_f(θ ⊗ e), which is `inv` by Lemma 1. So φ̂ ∘ (f ∘ θ) is `inv`. By Lemma 2 and (S-conj), f ∘ θ is `inv`. ∎

The order of the inputs matters and is right: a j-cell of 𝒦(X, ΣY/I) is a map out of X ⊗ Dʲ ⊗ I, the same order as in t_f ∘ (θ, 1_I).

**(MIX-iso)** *Let c be an `inv` k-cell, k ≥ 1, at a shape input in any gap of (U, V ▸ Z), and let its source face have the mark at the gap U|V. Then c, as a multimap with the further input ⟦Dᵏ⟧, has the mark at that gap. If ⟦Dᵏ⟧ stands in the gap itself, c has both mix(U, ⟦Dᵏ⟧ | V) and mix(U | ⟦Dᵏ⟧, V).* For k = 1 the source face is t in c : t ⇒ t′. Nothing is asked of t′.

*Proof.*
1. There is an `inv` cell θ from c to the degenerate cell on its source face: identities on the lower faces, c⁻ on the target face, and the cancellation cell on top (step 1 of Proposition 3). Here c is read as a multimap with input ⟦Dᵏ⟧, and θ has one more shape input ⟦D¹⟧ next to it.
2. The degenerate cell is the source face cut along a collapse of the slot into a neighbouring input, U ⊗ Dᵏ → U ⊗ Dᵏ⁻¹ or Dᵏ ⊗ V → Dᵏ⁻¹ ⊗ V (for k = 1, into U or V). So it has the mark by *closure*, with evidence cut(m; s). A slot in the gap may be collapsed to either side, which gives the two readings.
3. conj(θ⁻; …; cut(m; s)) of spec §8.1 gives c the mark. This is the form for multimaps, which allows the slot of θ in any gap. The *cells* form does not apply, because c and the degenerate cell are not parallel. ∎

For a slot at an end, read with the slot curried into the target (the *cells* clause), the degenerate cell is t followed by the constant map Z → Z/⟦Dᵏ⟧. By (×-out) for t it is joined by an `inv` cell to a cut along κ, so it has the mark by conj, and steps 1 and 3 are the same. (MIX-intro) is not used.

The related statement that t′ is marked when t is needs no proof: it is the evidence form conj(θ; e_θ; m) of spec §8.1.

### 8.3 SUB's rules for Core(Y)

- *(SUB-uni):* `groupoid-core.md` §1.6, no new rule.
- *(SUB-cons), at every level.* Let e : ι f ⇒ ι g be `inv`, f, g : V → Core(Y).
  1. Whiskering with η and conjugating by the cone cells gives an `inv` cell c : j pr₂ f ⇒ j pr₂ g into (Y ⊗ I)/I.
  2. As a multimap (V, ⟦D¹⟧, I ▸ Y ⊗ I) it has mix(V, ⟦D¹⟧ | I), by (MIX-iso) with the slot in the gap: its source face j pr₂ f is a cut along κ. So it factors through (V ⊗ D¹) × I. After the swap it gives c₂ : pr₂ f ⇒ pr₂ g with j c₂ ≅ c.
  3. c₂ is `inv`, because the rows take the `inv` data of c, all marked by (MIX-iso), to `inv` data (Lemma 3, step 2).
  4. (e, c₂) with that comparison is an `inv` cell ē : f ⇒ g over e, by (LIFT-inv) for the pullback.

  For a k-cell e replace ⟦D¹⟧ by ⟦Dᵏ⟧ and keep the boundary fixed.
- *(SUB-η)* is (SUB-cons) at ε, as in spec §6.9.
- *(SUB-tail).* Let θ be a j-cell of 𝒦(X, Core(Y)), j ≥ 1.
  1. t_ι has mix(Core(Y)|I): the cone cell joins it by an `inv` cell to the uncurrying of j pr₂, which is a cut along κ. Use conj.
  2. ι θ is `inv`, by (MIX-refl).
  3. So ι θ is joined by an `inv` cell e to a degenerate cell ι σ*u, with u the source face of θ (step 1 of Proposition 3, with the cylinder in the order X ⊗ Dʲ ⊗ D¹).
  4. (SUB-cons) lifts e to an `inv` cell θ ≅ σ*u, over X ⊗ Dʲ. So θ is `inv`, by (S-conj).
- *(SUB-lift).* At the profile of the core its premise makes β `inv`, so it is (SUB-cons).
- *(SUB-tail) at an inner gap.* Let C := Core(Y) and θ : (X, ⟦Dʲ⟧, X′ ▸ C), j ≥ 1. Carrying X′ along does not work: in X ⊗ Dʲ ⊗ X′ ⊗ I the inputs Dʲ and I are not adjacent. Instead:
  1. By the last-gap case C carries the cotensor datum at k = 1 (below). It carries it at k = 2 too: apply the last-gap case to the universal 2-cell *(added on second reading)*. So C is `grpd_2`.
  2. The *target* clause of spec §8.1 at p = q = 1 gives θ the mark mix(X, ⟦Dʲ⟧ | X′).
  3. So θ ≅ θ̂ ∘ κ with θ̂ : (X ⊗ Dʲ) × X′ → C. Swap the factors and restrict along κ. This gives θ♯ : (X′, X, ⟦Dʲ⟧ ▸ C) with the slot last, and θ♯ is `inv` by the last-gap case.
  4. So θ♯ is joined by an `inv` cell to the degenerate cell on its source face. That cell is marked by the target clause. By uniqueness in (×-out), θ̂ is joined by an `inv` cell to the map given by the source face of θ.
  5. Restrict back along κ. The result joins θ to its degenerate cell, as maps X ⊗ Dʲ ⊗ X′ → C. By uniqueness in the right row, their transposes X ⊗ Dʲ → C/X′ are joined by an `inv` cell *(added on second reading: the slot of the comparison has to come next to Dʲ before (S-conj) applies)*. By (S-conj) the transpose of θ is `inv`, and that is what `inv` means for θ at an inner gap (spec §8.1). ∎

**Core(Y) is `grpd_1`, once and for all.** Apply SUB-tail to one cell, the universal arrow λ of 𝒦(Core(Y)/I, Core(Y)). It is `inv`, so by step 3 above 1 ≅ d ∘ s on Core(Y)/I, with s the source and d the identities. That is the cotensor datum at k = 1 (`grpd-datum.md` §7.1.4). So the export problem of a rule about *every* cell disappears. The opaque definition Core carries one object mark, and cells into it are read by (OBJ-1). For any `grpd_1` object G, (OBJ-1) at every level and every gap follows from the core: G is a retract of Core(G) up to an `inv` cell (§5 of the check).

### 8.4 What this changes, and what it does not

- *K_A of `groupoid-core.md` §1.28 needs no new mark rule.* Its new primitive is (EQ-pt) alone. All of SUB and the clause "(FULL-mark) at maps" go.
- *The marks come by evidence,* apart from those read through the object mark of Core(Y). (MIX-refl) and (MIX-iso) themselves do not become clauses of the bare judgment.
- *No circle.* Used: (×-out), marked evaluation, the mix evidence forms conj and cut, (MIX-intro) in (SUB-uni) only, (LIFT-inv), (S-conj), (LAM-inv), (COH-inv), DESC₀ and DESC₁, (FIB-tr) and DJ-cocart_L at the closed point s. No SUB, FULL, (INV-pt) or (EQ-pt). The order is: rows and marks, Core(Y) with SUB-tail at the last gap, the datum of `grpd_1`, then the inner gaps, which use it through the target clause.
- *At k ≥ 2 one reading loses its derivation.* (OBJ-k) at a shape input in an inner gap rested on (SUB-tail) at every gap (`grpd-datum.md` §3.3). Without SUB's k-cores it was kept as the clause (OBJ-gap) until derived. **Since derived** at every k by GT′ (`reviews/globe-test-gt-check-2026-12-22.md` §§2–3, second reading PR 2345), and (OBJ-gap) is deleted from the spec (PR 2364). The proof above does not extend, because the target clause then needs p + q ≥ k. Owner: "Derive groupoid marks from the core" (S78).
- *Scope.* In C, evidence without towers only: (S-conj), conj and (MIX-intro) are in row (II) of `kernel-soundness.md` §46.2. Otherwise as for Theorem P: models where × is ⊗ with its mixed cells inverted, which is where (×-out) is sound. Strict models are excluded.
- *Still a cost of K_A:* `grpd_1` on INIT sorts changes to the cotensor datum, and the use rule of that datum above level 1 rests on `grpd-datum.md` §7.1.4 (Lemma F).

## 9. The corecursive form of (EQ-pt)

*Suggested by the check of (EQ-pt), F4. In-house, unchecked. Nothing needs it.*

If the evidence for the first premise may be (EQ-pt) again, for the comparison of v, and so on without end, the remaining premises say: points of W lift, and so do points of the first comparison, of its comparison, and so on. That is ∞-surjectivity.

- *Soundness.* It holds in the coinductive model, where ∞-surjective maps are invertible (Ozornova–Rovelli–Walde). It fails in C even with no tower in the inputs, at ℰ → ⊤. (EQ-pt) itself is sound in C there.
- *Gluing.* The argument of §5 does not carry over. Its step 4 applies soundness in C to the totals, and in C an ∞-surjective map need not be invertible. One would need the totals to be coinductively complete, or the kind of argument used for (INV-clock). Open.
- *Does it remove the bound on k?* Not from the hypotheses as they stand. For a mono v : J → W through which every globe lifts, the generic point of the n-th comparison lifts because the globes of dimension ≤ n do. So the corecursion uses the hypothesis at every n. "Every globe lifts" is one premise for each external numeral n, and a finite certificate can use only finitely many. It would need a hypothesis that is uniform in n and closed under passing to the comparison. For the k-cores k is a numeral, and the finite form is enough.

So I would keep the condition F4 and not add this form unless a use appears.
