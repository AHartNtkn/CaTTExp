# (LOC-fib) from descent for cartesian fibrations

*2026-12-23, ledger E32. By "Rewrite the kernel summary sheet". By hand, argument level. **Checked** in `reviews/localisation-from-descent-check-2026-12-23.md`: correct, with repairs R1–R4, applied here. It answers the last open remark of `reviews/kernel-smuggling-review-2026-12-22.md` §4: (LOC-fib) concludes four things at once. Notation: I = ⟦D¹⟧, D = D_{2,3,…}. All commas are lax. F ↓ G has objects (e, d, v : Fe → Gd) and arrows (m, n, φ : Gn ∘ v ⇒ v′ ∘ Fm), as in `k-core-inputs.md` Lemma 1.*

## 0. Outcome

(LOC-fib) takes a fibration q : G → C and a marking w : W → [I, G]^♮ that is vertical (ν) and stable under transport (τ). With L := Loc_w(G) and u : G → L, its four conclusions are:

| | Conclusion |
|---|---|
| (a) | q_L : L → C is `cocart` |
| (b) | u is preserving, that is, a map of Fib(C) |
| (c) | Loc_{w_X}(X ×_C G) → X ×_C L is `inv` for every a : X → C |
| (d) | a preserving map f : G → G′ with f ∘ w ≅ w′ ∘ g induces a preserving map L → L′ |

> **Theorem.** All four follow from the other rules: descent at v = − ((DESC₀) and (DESC_{k+1}) on `inv` θ, and (DESC-univ)), (FIB-tr) with (tr-lift), limits, and certificates. The localisation itself is a pushout, so a BREP term.

So (LOC-fib) at v = + is not needed, and by D neither is (LOC-fib) at v = −, which uses (DESC-univ) at v = +.

**What this changes elsewhere.** Until now (DESC-univ) at v = − was recorded as derived, by a retract argument that uses (LOC-fib) (`truncation-from-homs.md` §8.4 item 2). The two derivations cannot both be used. The choice is between (DESC-univ) at v = − and (LOC-fib) at both variances. The first is one mark clause, and it is the D-image of a clause that the kernel has anyway. So it is the one to keep.

**Why this is a net reduction.** Every descent rule of the sheet is one schema with a sign v ∈ {+, −}. The instance at − is the D-image of the one at +, and the checker checks it by dualizing. So (DESC-univ) at both signs is one rule.

| | Primitive before, besides (DESC₀), (DESC_{k+1}), (FIB-tr) | Primitive after |
|---|---|---|
| counted as schemas | (DESC-univ), (LOC-fib) | (DESC-univ) |
| counted by sign | (DESC-univ) at +, (LOC-fib) at + and − | (DESC-univ) at + and − |

- *By either count one item goes.* Nothing is added to the text of the kernel: the sheet already states (DESC-univ) at both signs, and only its record as "derived at v = −" changes.
- *What goes is the larger rule.* (LOC-fib) has two side conditions (ν, τ) and four conclusions, one of them a whole fibration structure. (DESC-univ) marks one comparison map as `inv`.
- *Both signs are needed, as far as I know.* (DESC-univ) at − gives (LOC-fib) at +, and at + it gives (LOC-fib) at −. To get the sign − of (DESC-univ) back from the sign +, the retract argument uses (LOC-fib) at +, which is what the sign − was needed for. No derivation of one sign from the other is known without (LOC-fib), and none is known to be impossible.

**Why this was missed.** `universe-classifiers-higher.md` §11.1 found that (CF-1) for L follows from universality along cartesian fibrations, and that (CF-hom) seemed to need the hom objects of a localisation, which no finite rule computes. That is right if one starts from transport along *pseudo* families. Here one starts from transport on the *lax* comma, which (FIB-tr) gives for G. A 2-cell γ : b ⇒ q h is then an arrow of the lax comma, so the lifts of 2-cells, and of all higher cells, are values of the same map α (Lemma A). No hom object of L is computed. The kernel also had no v = − block when §§11–14 there were written.

## 1. Lax transport gives a fibration

For p : E → X put TE := p ↓ X, a map over X by the target, with
- η : E → TE, e ↦ (e, 1);
- μ : TTE → TE, ((e, v), w) ↦ (e, w ∘ v).

A **transport** on p is a map α : TE → E over X with two `inv` cells over X:
- υ : α η ≅ 1;
- a : α ∘ Tα ≅ α ∘ μ.

No equation between υ and a is asked for.

**From a fibration.** If p is `cocart`, then (FIB-tr) at the universal lax cell of [I, X] gives α. The cells υ and a are fillers of (tr-lift) between distinguished cells, so they are `inv`. A preserving map f commutes with the α's up to an `inv` cell, by the derived (tr-map).

> **Lemma A.** If p has a transport (α, υ, a), then p is `cocart`. Let f : E → E′ be a map over b : X → X′, with transports α, α′ and an `inv` cell f ∘ α ≅ α′ ∘ Tf over X′. Then f sends distinguished families to distinguished families. At b = 1 it is preserving.

*Proof.* It is a certificate. Its first stage has two templates: "a map over a base with a transport is `cocart`", and its D-image, "a map with a cotransport β : X ↓ p → E is `cart`". The data (α, υ, a) are arguments of the template, and the recursive call supplies new ones, with evidence built from the old (`inst j σ` in (FIB-coind)). The later stage has one `dist` template at each variance: for f, b, α, α′ as in the statement, any first-stage evidence for p and p′ and a distinguished family θ, the family f θ is distinguished (`former-certificates.md` §9).

*The lift.* λ_{(e,v)} := α(1_e, v, 1) : (e, 1) → (e, v), read from e by υ. It lies over v.

*Naturality, (M).* Let (m, n, φ) : (e, v) → (e′, v′) be an arrow of TE. The two paths (e, 1) → (e, v) → (e′, v′) and (e, 1) → (e′, 1) → (e′, v′) compose to (m, n v, φ) and (m, v′ ∘ pm, 1), and φ is a 2-cell from the first to the second. So α gives

    λ_φ : α(m, n, φ) ∘ λ_{(e,v)} ⇒ λ_{(e′,v′)} ∘ m   over φ,

and it is `inv` when φ is.

*The factorisation.* For χ : e → e″ over v, (χ, 1, 1) : (e, v) → (e″, 1) is an arrow of TE. Put s(χ) := α(χ, 1, 1) : α(e, v) → e″, using υ at e″. It is vertical.
- s(χ) ∘ λ_{(e,v)} is α of (χ, v, 1) = η(χ), so it is χ up to an `inv` cell.
- For g : α(e, v) → e″ vertical, s(g λ) ≅ g ∘ ω with ω := s(λ_{(e,v)}).
- *ω is `inv`.* The arrow ((1_e, v, 1), 1) : ((e, 1), v) → ((e, v), 1) of TTE goes to (λ, 1, 1) under Tα and to the identity of (e, v) under μ. The naturality of a at it is an `inv` cell between ω, composed with `inv` cells at both ends, and an identity.
- *ω ≅ 1.* By the first item ω λ ≅ λ. So ω ≅ s(λ) ≅ s(ω λ) ≅ ω ∘ ω, and ω is `inv`.

So χ ↦ s(χ) and g ↦ g λ are mutually inverse up to `inv` cells, naturally in every family.

*(CF-1).* ℓ^♮ := λ on the marked comma. It lands in [I, E]^♮ by (M). The unit is υ. ε^♮ at χ is (1, s(χ)). Its naturality cells are `inv`, because s(χ) is α of a family that is pseudo in χ. The triangle τ_ℓ at (e, v) asks for a cell of arrows, (1, ω) ≅ 1 with a filler. The pair (1, ω) is `inv` because both parts are, and Improvement (I) of `k-core-inputs.md` changes ε^♮ by an `inv` cell so that the triangle holds. So χ is distinguished iff s(χ) is `inv`.

*(CF-hom).* At the generic pair x, y let H := Hom_E(x, y) and K := Hom_X(px, py). For h in H and γ : b ⇒ p h put

    β(h, γ) := α(h, 1, γ) ∘ λ_{(x,b)},      (h, 1, γ) : (x, b) → (y, 1).

This is a map K ↓ H → H over the source b, made of α, λ and one composition. It is a cotransport on the hom map:
- *Unit.* At γ = 1, (M) gives β(h, 1) ≅ λ_{(y,1)} ∘ h ≅ h.
- *Associativity.* Let h₁ := β(h, γ) and δ : b′ ⇒ b. Then (h, 1, γδ) = (h, 1, γ) ∘ (1, 1, δ). Also (h₁, 1, δ) = (α(h, 1, γ), 1, 1) ∘ (λ_{(x,b)}, 1, 1) ∘ (1, 1, δ). Under α the first factor is α(h, 1, γ), by υ, and the second is ω ≅ 1. So β(h₁, δ) ≅ α(h, 1, γ) ∘ α(1, 1, δ) ∘ λ_{(x,b′)} ≅ β(h, γδ).

So the hom map is an instance of the other template, over the pair object. Its lift cells are the λ_φ of (M).

*(CF-wh).* This is the `dist` template at f := whiskering, over the base change K × K′ → K″ given by whiskering in X. A cell h₁ ⇒ h over γ is distinguished iff the induced h₁ ⇒ β(h, γ) is `inv`. So the claim is β(k ∘ h, γ₂ * γ) ≅ β(k, γ₂) ∘ β(h, γ), naturally. The right side is α of the path

    (x, 1) → (x, b) → (y, 1) → (y, b₂) → (z, 1)

in TE, and the left side is α of (x, 1) → (x, b₂b) → (z, 1). Both paths compose to (kh, b₂b, γ₂ * γ) up to coherence.

*Maps.* f takes λ to λ and s to s up to `inv` cells, since both are values of α. So it keeps the condition "s(χ) is `inv`". The same cell shows that f commutes with β, so the argument repeats on homs. ∎

*Remarks.*
- Together with (FIB-tr), Lemma A says that `cocart` is the same as having a transport on the lax comma. This does not make (FIB-tr) derivable. It settles the first cost named in `detection-rules.md` §3: a rule that concludes `cocart` may supply the lax lift instead of the tower.
- This is not the "full lax adjoint" that spec §9.2 rejects. No lax counit on [I, E] is asked for, and the lift cells λ_φ are not `inv` in general.
- In 2-category terms T is a lax-idempotent monad, which is why no equation between υ and a is needed.

## 2. The four conclusions

Let q : G → C be `cocart` with its transport (α, υ, a), and L := Loc_w(G). The pushout L has the property that maps out of L, with their cells, are maps out of G that invert w. Being inverted is a condition, so no further cells have to be matched.

> **Lemma B.** Let q : G → C be any map with a vertical marking w (neither τ nor `cocart` is needed). For every map a : X → C, the comma q_L ↓ a is the localisation of q ↓ a at the arrows (w(z), 1, 1) : (x, d, v) → (x′, d, v), one for each z in W and v : q w(z) → a d.

*Proof.* q_L ↓ a → L is `cart` by Lemma 1 of `k-core-inputs.md`. By (DESC₀) and (DESC_{k+1}) at v = −, it is glued from its restrictions to the pieces of the pushout L, and (DESC-univ) at v = − says that the glued object is their colimit. Over G the restriction is q ↓ a. Over W × I and W × ⟦J⟧ it is a product with I or ⟦J⟧, since the marked arrows are vertical (ν). ∎

**(a).** Take a = 1_C, so TL = Loc(TG).
- *α_L.* u ∘ α : TG → L sends the marked arrow (w(z), 1, 1) to u of the transport of w(z) along v. This is `inv` by step R below, so u inverts it. So u ∘ α factors through α_L : TL → L, with an `inv` cell α_L ∘ Tu ≅ u ∘ α.
- *υ_L.* α_L η u ≅ α_L Tu η ≅ u α η ≅ u. Both sides are maps out of L, so this extends to α_L η ≅ 1.
- *a_L.* Lemma B at a := the source map [I, C] → C gives q_L ↓ a = TTL and q ↓ a = TTG, so TTL = Loc(TTG), and a_L is found in the same way.

*Step R: from points to the family.* Let P be the lax comma of W → C with C, and t : P × I → G the transport of w(z) along v. τ says that t factors through w over the marked comma W ×_C [I, C]^♮, which has the same points as P and fewer arrows. So u t is `inv` at every point of P. It is a map P × I → L, so its naturality cells are `inv`. So it is distinguished for L → ⊤, and the derived (tr-cc) over ⊤ makes it `inv`. This is a use of (tr-lift) over ⊤, that is, of the principle that a cell which is `inv` at points and has `inv` naturality is `inv`.

All of this is over C. So q_L has a transport, and it is `cocart` by Lemma A.

**(b).** The cell α_L ∘ Tu ≅ u ∘ α makes u preserving, by Lemma A. The evidence that G came with and the evidence that Lemma A gives for G define the same distinguished cells (`former-certificates.md` §9.2).

**(d).** Let f̄ : L → L′ be the induced map. The maps f̄ α_L and α_{L′} Tf̄ out of TL agree on TG, because f commutes with α, and u, u′ do by (b). So they agree, and f̄ is preserving by Lemma A. This is at every level. The spec's remark that the levels ≥ 2 do not follow from the *statement* of (a)–(c) is about distinguished cells of L. It is not needed here.

**(c).** Let κ : Loc(a*G) → a*L be the comparison, and u_a : a*G → Loc(a*G).
- *A map back.* q ↓ a → a*G, (e, d, v) ↦ (α(e, v), d), followed by u_a, inverts the marked arrows of Lemma B, by τ and step R, with Loc(a*G) in place of L. So it gives ψ : q_L ↓ a → Loc(a*G). Let j : a*L → q_L ↓ a be (l, d) ↦ (l, d, 1), and κ′ := ψ ∘ j.
- *κ κ′ ≅ 1.* κ ψ and (l, d, v) ↦ (α_L(l, v), d) agree on q ↓ a, so they agree. At v = 1 the second is the identity, by υ_L.
- *κ′ κ ≅ 1.* On a*G it is (e, d) ↦ u_a(α(e, 1), d) ≅ u_a(e, d), by υ. Both are maps out of Loc(a*G). ∎

So base change along a point, L_c ≃ G_c[W_c⁻¹], follows too. The earlier remark that a point is not a fibration is true. The comma C ↓ c → C is one, at v = −, and transport retracts G ↓ c onto the fibre G_c.

**Tests.**
- *C = ⟦D¹⟧.* G is the cylinder of t : A → B, and W is W_A over 0 and W_B over 1, with t(W_A) in W_B. (c) at 0 and 1 gives A[W_A⁻¹] and B[W_B⁻¹], and the transport is the induced map. If t(W_A) is not in W_B, the construction of α_L fails at exactly the arrows w(z) in W_A, as it should.
- *The false variant* (`universe-classifiers-higher.md` §14.4): G = I × D² → I, with the 2-cell (0 → 1, α) marked. Transport along the arrow from 0 → 1 to the identity of 1 sends the marked cell to (1, α), which is not marked. So τ fails for it, and α_L is not defined.

## 3. Colimits along preserving maps

The argument of (a) uses only that L is a pseudo colimit, that its pieces are fibrations and that the maps between them are preserving.

> **Corollary C.** Let E₁ ← E₀ → E₂ be preserving maps of fibrations over C, and L the pseudo pushout of the total objects. Then L → C is `cocart`, the legs are preserving, L is the pushout in Fib(C), and it commutes with base change along every a : X → C.

*Proof.* As in §2. The new point is that a cell between maps out of a pushout needs a 3-cell over E₀. The comparisons f α ≅ α Tf, υ and a are all fillers of (tr-lift) between distinguished cells with given composites, so (tr-lift) at k = 1 supplies those 3-cells. For the universal property in Fib(C): a cell of maps out of L is `cc` if its restrictions to the E_i are, because its mixed cells with λ are cells between maps out of TL, and those are `inv` when their restrictions are. On homs the same holds with β in place of λ. ∎

So for colimits along preserving maps the total object needs no localisation. This gives the total-space formula that `k-core-inputs.md` §5 does not claim, and it agrees with item 4 of the list at `groupoid-core.md` l.823. `universe-classifiers-higher.md` §12.4 says that Fib(C) → ⋆/C does not preserve pushouts. For preserving maps it does.

Theorem 7 of `k-core-inputs.md` uses (LOC-fib), its functoriality included, so it now rests on §2. Nothing here uses Theorem 7.

## 4. No circle

| Used here | Does it use (LOC-fib)? |
|---|---|
| (DESC₀), (DESC_{k+1}) on `inv` θ, and (DESC-univ), at v = − | no, as rules. The derivations in `kernel-duality.md` §4.2 ("Universality", "Maps at μ = all") and `truncation-from-homs.md` §8.4 do, so they may not be quoted here |
| (FIB-tr), (tr-lift), the derived (tr-cc), (tr-map) | no |
| `k-core-inputs.md` Lemma 1 | no: a certificate over limits |
| pushouts, (LIFT) and (LIFT-inv) for them, I → ⟦J⟧ inverting | no |

(DESC-univ) at v = − is also not derived from (DESC_{k+1}) at v = − in the rule set B of `kernel-shortcuts.md` §4.1, since B keeps (DESC-univ) at both variances. In the set A it would be derived from descent for all maps, which does not use (LOC-fib) either.

## 5. Status

Checked (§§1–4). (LOC-fib) is out of the kernel at both variances since 2026-12-23, and (DESC-univ) is a rule at both. (DESC-univ) at v = − is sound over every base (`reviews/desc-univ-minus-model-check-2026-12-23.md`). The rows for (LOC-fib) in `kernel-soundness.md` become a derived lemma: "Prove the whole kernel sound".
