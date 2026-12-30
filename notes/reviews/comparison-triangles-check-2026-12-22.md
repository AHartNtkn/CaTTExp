# Independent check of `comparison-triangles.md`

*Thread "Verify coherence for homwise Steiner diagrams", 2026-12-22, at the coordinator's request (ledger S83). Subject: `notes/comparison-triangles.md` §§2–4, the spec at 4ae03b5e (after PRs 1639, 1643 and 1644), and the Agda and native encodings of FULL, SUB and BREP. By hand, argument level. No Agda or checker run supports a verdict here.*

Composition is written in application order inside maps (ι ∘ f). For cells, βα means "α, then β", and ι·θ is θ whiskered by ι.

## 1. Verdict

**The proposal is correct, with four fixes.** Deriving η from full faithfulness works in FULL, SUB and BREP, in every dimension, with the right marks and no circularity. Every use of the primitive η that I found goes through. The canonicity argument is unaffected.

| Fix | What | Owner |
|---|---|---|
| **F1** | **The chosen inverses have the same gap.** ε⁻, η⁻, β⁻ and cone⁻ are separate primitives. The spec's rules give them no law at all, and Agda gives both laws with nothing relating the two. Use the inverses of (DES) instead | with the FULL, SUB and BREP edits |
| **F2** | **Fib data: right after PR 1644, but its reason was missing.** CF-1 now has τ_ℓ alone and says that τ_r is derived. For a general r that is false (§4 has a counterexample). For CF-1's r^♮ it is true, because of the identity arrows; §4 has the proof | proof supplied here; second reader wanted |
| **F3** | **Encodings.** Agda's and kcheck's Λ on cells, and ⟨–⟩ on cells in FULL, have only the boundaries Λc, Λc′ (or ⟨h⟩, ⟨h′⟩). The derived η needs arbitrary boundaries. SUB in Agda has them already, but not at every profile (E11) | the encodings' owners |
| **F4** | **Survey corrections** (§2): SUB's (SUB-cons) already gives the derived η, and BREP in Agda already has the triangle as a former at one-object targets | "Settle what the surface may identify" |

## 2. Question 1: where the gap is

**The criterion.** For an invertible f, the inverse with *one* law is a point of a contractible space. So is a lift through a map that is fully faithful at every level, together with its comparison. Data beyond that is free, and the possible values form a torsor:

| Data | Free part |
|---|---|
| (ε, η) of a full sub-object, no triangle | η is a torsor over the automorphisms of f |
| (ε, ε⁻) with no law | ε⁻ is a torsor over the automorphisms of ε's target |
| (ε, ε⁻, both laws), unrelated | the second law is a torsor over the double loops of the mapping space |
| adjunction with both triangles, unrelated | the second triangle is a torsor over the double loops at ℓ |

| Former | Gap? | Notes |
|---|---|---|
| FULL, η | **yes** | confirmed; the twist composes η with an automorphism |
| SUB, η | **yes** | same twist. (SUB-cons) is already full faithfulness for invertible cells between *arbitrary* f, g, so η is redundant: take ē at e = ε_{ι∘f} |
| BREP, η, Δ empty | no | horn form; (J2) is the triangle |
| BREP, η, Δ nonempty | **yes in the spec** | (C1) says Λ's naturality is compatible with β and η, which does not say π·η ≅ β. Agda's `BrepCoh` has the triangle `tri` at one-object targets, on maps |
| Agda's `uni` (Λc ⇒ f from a cylinder γ, general targets) | **yes** | its header lists no comparison of uni ▹ π with γ |
| ε⁻, η⁻, β⁻, cone⁻ | **yes, missed by the note** | F1 |
| (BREP-cone) | no, given (C2) | cone_h with its (C2) data is a cell between two model morphisms out of the initial model, and that space is contractible. So (C2) must stay part of the rule |
| DES; evidence `inv(…)` | no | bi-invertible: two inverses, one law each |
| (LIFT-inv) heads with their comparison | no | lift through a fully faithful map |
| DESC₀, DESC_{k+1} | no | gp(e) with its comparison is a point of a fibre of an equivalence, given that Fib(S) itself is right |
| **Fib(S) data**, hence DESC₀'s output and (LOC-fib)'s | **not any more** | without triangles (before PR 1639) a real gap; with both triangles (PR 1639) a gap one dimension up; with τ_ℓ alone (PR 1644) none, by §4 |
| grpd_k datum (s_X, ε_X) | no | a lift of 1 through ι : Sub → X, which is a monomorphism |
| trunc n witness, `trinit`, `trpd` | no | fillers in a truncated object |
| chapter 8 rows, (SLOT-coh), A1, C1′, (a′) | no | a cut with its comparison is a point of a fibre of an equivalence; the others are marks, and marks are properties |

I did not turn the ε⁻ twist into a counterexample to conservativity. It is the same mechanism, so it should be removed with η.

## 3. Question 2: the derivation

**FULL.** The rule: for parallel k-cells u, u′ of 𝒦(W, Full) (k ≥ 0, maps at k = 0) and α : ι·u ⇒ ι·u′, a lift ᾱ : u ⇒ u′ with an `inv` cell E_α : ι·ᾱ ≅ α; ᾱ is `inv` when α is.
- *Soundness.* A (k+1)-cell is a functor W ⊗ D^{k+1} → L. It factors through a full sub-object iff its objects do. The objects are pairs (object of W, end of D^{k+1}), and they lie on the boundary, which factors already. ι is a monomorphism, so the factorisation has the given boundary. So the rule needs no premise, whatever the marks ms are and whatever u and u′ are.
- *η.* η_f := the lift of ε_{ι∘f}, from ⟨ι∘f⟩ to f. Its triangle is E.
- *Premise.* ⟨ι∘f⟩ needs c(ι∘f∘w) ms. (FULL-mark) gives it bare.
- *Marks.* ε is `inv` by its head mark, so η is `inv` by (LIFT-inv). No evidence is needed. When α is `inv` only by evidence, (LIFT-inv) takes the evidence as (SUB-cons) does.
- *Uniqueness.* Let v, v′ be two lifts of α. E_{v′}⁻ˡ E_v : ι·v ⇒ ι·v′ lifts to v ⇒ v′, one dimension up. This also joins ⟨h⟩ built with two different pieces of evidence.
- *η on cells.* For a cell γ : f₀ ⇒ f₁, η_γ : η_{f₁}⟨ι·γ⟩ ⇛ γη_{f₀}. Applying ι and the triangles of η_{f₀}, η_{f₁} turns this boundary into that of ε_{ι·γ}. So η_γ is the lift of the conjugate of ε_{ι·γ}. The next dimension uses the triangle of η_γ in the same way.

**No circularity.** The order is: ι, (FULL-mark), ⟨–⟩ and ε on maps, lifts in dimension k+1 with their comparisons, then η. Neither the lift rule nor (LIFT-inv) mentions η.

**SUB.** Every ε is `inv`, so every lift above has an `inv` body, also for non-invertible γ. (SUB-cons), at every k, is enough. The premise of ⟨ι∘f⟩ is (SUB-mark) and (SUB-tail). The premises of the general lift (components of α at generic cells of W) make sense for arbitrary u, u′, since they mention only α and its boundary. The `grpd_k` atoms, defined from SUB, use (SUB-tail) and SUB-uni, not η.

**BREP.** η_f := Λ on cells of β_{π∘f}, with prescribed boundary Λ(π∘f), f. The horn form allows this boundary. The triangle is the comparison over Γ, Δ, and at a model σ it is the substitution instance: η_f does not mention Δ, and β_X[σ] is β_σ. The mark is (LAM-inv).

**The old kernel can already do this on maps.** For h : W → Full put t_h := (ι·η_h)ε_{ι∘h}⁻¹, an automorphism of ι∘h. For α : ι∘u ⇒ ι∘u′ put

    ᾱ := η_{u′} ⟨t_{u′}⁻¹ α t_u⟩ η_u⁻¹.

Then ι·ᾱ ≅ (t_{u′}ε_{ι∘u′})(ε_{ι∘u′}⁻¹ t_{u′}⁻¹ α t_u ε_{ι∘u})(ε_{ι∘u}⁻¹ t_u⁻¹) ≅ α. This is the triangle-free step of `brep-matching-and-nested-gluing-check-2026-12-22.md` §1.4, for FULL. So on maps the new rule constructs nothing new. It only removes the independent η.

**F1.** Take ε⁻ := ε⁻ˡ from (DES). Then ε⁻ε ≅ 1 is λ. The other law follows from ε⁻ˡ ≅ ε⁻ˡεε⁻ʳ ≅ ε⁻ʳ and ρ. On cells, the reversed cylinder is built from the forward one and these inverses, as `Binder/CylRev`, `CylInv` and `CylInvR` do on composites; I have not written it out in every dimension. If a primitive ε⁻ is kept, it must have exactly one law. The four inverse-law formers of `Binder/Full` and `Binder/Sub`, and `lawL`/`lawR` of `BrepCoh`, become derived terms.

## 4. The Fib data

Write θ := ε^♮ℓ^♮ ∘ ℓ^♮η, an endomorphism of ℓ^♮, and ρ := r^♮ε^♮ ∘ ηr^♮, an endomorphism of r^♮. So τ_ℓ : θ ≅ 1 and τ_r : ρ ≅ 1. I drop ♮ below.

**No triangle (before PR 1639).** This was more than a torsor's worth of freedom, since ε is then any endomorphism of r, and ℓ need not be a left adjoint at all.

**Both triangles (PR 1639).** Given r and a genuine left adjoint, (ℓ, η) and (ε, one triangle) are contractible. The other triangle is then a torsor over the double loops at ℓ. *Example:* X = ⊤ and E = K(ℤ, 2). The double loops at ℓ include π₂(Map(E, E), 1) ⊇ ℤ. Shifting one triangle by 1 gives a second point of Fib(⊤) with the same E and p, and no cell of Fib(⊤) over the identity of E joins the two.

**τ_ℓ alone (PR 1644).** The spec says τ_r is derived, citing the contractibility of half-adjoint data. That covers data for a map already known to be an adjoint. It does not show that τ_ℓ alone makes ℓ an adjoint.

*Counterexample for a general r.* Let A have one object a, with Map(a, a) = {1, e}, e² = e. Let B be A with one more object z, one map ε : a → z, εe = ε, Map(z, z) = {1} and no map z → a. Let ℓ : A → B be the inclusion, and r : B → A with r(z) = a and r(ε) = e. Then rℓ = 1; take η = 1, ε_a = 1 and ε_z = ε.
- ε is natural: at ε : a → z both sides are ε, since ε ∘ ℓr(ε) = εe = ε.
- τ_ℓ holds: ε_{ℓa} = 1.
- τ_r fails: r(ε_z) = e. And ℓ is not left adjoint to r, since Map(ℓa, z) has one element and Map(a, rz) has two.

*Proof for CF-1's r.* Here r sends an arrow f : x → y of E to (x, pf), and its cells are pseudo squares.
1. *ρ is the identity on the image of ℓ.* ρ_{ℓa} ∘ η_a = rε_{ℓa} ∘ η_{rℓa} ∘ η_a ≅ rε_{ℓa} ∘ rℓη_a ∘ η_a = r(θ_a) ∘ η_a ≅ η_a, and η_a is `inv`. So ρ_{ℓa} ≅ 1.
2. *At identity arrows.* Let a = (x, 1_{px}) = r(1_x), let λ = ℓa, and let i be the source component of η_a. The square s := (i, λi) : 1_x → λ has r(s) ≅ η_a, because a map out of (x, 1) in the comma is determined by its source component. By naturality ρ_λ ∘ r(s) ≅ r(s) ∘ ρ_{1_x}. By 1, and since r(s) is `inv`, ρ_{1_x} ≅ 1.
3. *At any f : x → y.* Use the squares m := (1_x, f) : 1_x → f and n := (f, 1_y) : f → 1_y. Naturality at m and 2 give ρ_f ∘ r(m) ≅ r(m), whose source component says that the source component of ρ_f is ≅ 1. Naturality at n and 2 give r(n) ∘ ρ_f ≅ r(n), whose target component says that the target component of ρ_f is ≅ 1. So ρ_f is `inv`.
4. *The adjunction.* Let F(φ) := rφ ∘ η_a and G(g) := ε_z ∘ ℓg, between Map(ℓa, z) and Map(a, rz). Then GF(φ) ≅ φ ∘ θ_a ≅ φ by τ_ℓ, and FG(g) ≅ ρ_z ∘ g. By 3, FG is an equivalence, and GF ≅ 1, so F and G are inverse equivalences, naturally in z. So ℓ is left adjoint to r with unit η, and FG ≅ 1 at g = 1_{rz} is τ_r. ∎

All of this is read at generalised elements W → [⟦D¹⟧, E]^♮, which include the identity arrows. The naturality cells used are those of η and ε^♮, which are `inv`. At the levels of CF-hom the statement is dual (right adjoint, `inv` counit), and the same proof works with source and target exchanged.

*Contractibility.* Once ℓ is a left adjoint, transformations ℓr ⇒ 1 correspond to endomorphisms of r. Restricting those along ℓ is an equivalence onto endomorphisms of rℓ ≅ 1, because r is a localisation with section ℓ. So (ε, τ_ℓ) is contractible, and the Fib data is contractible over (E, p).

## 5. Question 3: uses of the primitive η

Replace each old former by a derived term *of the same type*. Old derivations then translate head by head, so a use survives if the former has a translation.

| Old former | Translation |
|---|---|
| η_f, η on cells | §3 |
| η⁻, inverse laws | (DES), §3 F1 |
| Agda's `tri` and its mate | E, at σ by substitution |
| Agda's `natWE` (Λ's naturality against η) | a lift: both sides have joined images under π, by `natWB` and the triangles |

I looked at these users:
- **Prop. B.1** (INIT from BREP): step 3 uses η at π_{η_L} and at 1; the model-morphism cells of step 5 use η's compatibility with Λ's naturality. Both translate.
- **`archive/brep-uni-y.md`**: uses η on 2-cells, its law and `tri`. All translate, and `tri` stops being an extra rule.
- **`grpd-datum.md`** §7.1, (v) and Lemma D: (v) already uses the horn form with prescribed boundary; the rest uses η up to an `inv` cell.
- **`r222-full-kernel.md`** §4 steps 4–5, **`brep-bound-context`**, **`archive/uniform-l-ord-closure.md`**, **`universe-classifiers-higher.md`**: η up to an `inv` cell only.
- **`groupoid-core.md`** Prop. H: ē := η_g⟨e⟩η_f⁻¹ has ι·ē ≅ e only with the triangles. As written, with the primitive η, that step has the gap. With the derived η it is right, and (SUB-cons) being a rule of its own, nothing depended on it.
- **Semantics** (`full-any-mark.md`, `marks-soundness.md`, `groupoid-core.md`): η is interpreted as an identity, and so are the lifts of identities.
- **The surface**: a user's `etaf` or `eta` elaborates to the derived term.

**Encodings (F3).**
- `Binder/Full` and kcheck's `Cmp::Uni` type ⟨α⟩ between ⟨a⟩ and ⟨b⟩ only. `Binder/Brep` types Λα between Λ∂⁻α and Λ∂⁺α only. Each needs the form with a prescribed boundary, as `Binder/Sub`'s `introC` (s, t arbitrary) has.
- `Binder/Sub` can drop η now wherever `introC` accepts ε. At profiles where the level-2 component premise applies (for example Sub(L; [], [inv]; ∅) at k = 1), an `inv` body does not yet form the lift (ledger E11). There the primitive η can go only after E11.
- η^C of `Binder/Sub` goes the same way, as the lift of ε^C one dimension up.

## 6. Question 4: canonicity (kernel-soundness §38.5)

**Unaffected, and slightly simpler.**
- The response reads former 8 "including the triangle", and its formula for θ_c uses π_σ·η_f ≅ β_σ(π∘f). The old rules did not state this; PR 1550's step without the triangle covered it. With the derived η it is the comparison cell, so the reading matches the rule.
- There are fewer heads to interpret. The new one is the general lift. In the glued model, displayed Full keeps all cells between the displayed points that pass the test, so its displayed homs are the pullback of L's displayed homs along Full(u, u′) → L(u, u′). A displayed α and a syntactic (ᾱ, E) therefore have a displayed lift over them, with its comparison. SUB is the same for `inv` cells, since its sub-object contains every equivalence with retained boundary. For BREP this is the universal property on cells, already used.
- The rest of §38.5's open list does not mention η.

Part III treats Fib(S) as the space of fibrations. That needs the Fib data to be contractible over (E, p), which §4 shows for the present rule.

## 7. Open items

1. Spec: FULL and SUB's general lifts, derived η in FULL, SUB and BREP, inverses from (DES). Owner: "Settle what the surface may identify".
2. A second reader for §4's proof that τ_ℓ alone suffices. *Done 2026-12-22: correct* (`desc-by-construction-check-2026-12-22.md` §5).
3. Agda and kcheck: F1 and F3. FULL and SUB: "Prove SUB's binder laws". BREP: "Encode BREP β on cells and telescopes". E11 is already owned.
4. Conservativity with derived comparisons, item (c) of the note: still open there.

## Second reading of §4 (2026-12-23, "Verify the repaired inner interchange proof")

*The second reader asked for in ledger S83, by hand, argument level.* **Correct.** I redid each step.

- *Step 1.* Uses naturality of η at η_a, then r applied to θ_a. Right.
- *Step 2.* r(s) has source component i, and a map out of (x, 1_{px}) is determined by its source component. So r(s) ≅ η_a, which is `inv`, and it can be cancelled.
- *Step 3.* This gives that both components of ρ_f are identities, so ρ_f is `inv`. It does not yet give ρ_f ≅ 1, and the text claims only the first. That is enough for step 4.
- *Step 4.* GF ≅ 1 and FG an equivalence make G a two-sided inverse, so FG ≅ 1. At g = 1_{rz} this is τ_r.
- *Contractibility.* r is a localisation, so End(r) ≃ End(1_A) by restriction along r, and restriction along ℓ gives the same. So (ε, τ_ℓ) is a point of a contractible space.
- *The counterexample for a general r* is right: the source component argument of step 2 has no analogue there, since B has no arrows playing the part of 1_x.
