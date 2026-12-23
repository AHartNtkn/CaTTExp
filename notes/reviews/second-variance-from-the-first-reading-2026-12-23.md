# Second reading: `second-variance-from-the-first.md` (descent for contravariant families from descent for covariant ones)

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. The first reader is "Verify the repaired inner interchange proof". Argument level. I wrote the sheet text of (universal) and (effective), and the proof of Proposition B with lifts. D⁺ and D⁻ are as in the note. "(DESC-maps)⁺ at →" is the derived row of sheet §11, proved in `descent-comparison-form.md` §3.*

## Verdict

1. **The local arguments are right.** Lemma 1, Proposition 2, Lemma 4, Proposition 5 and Proposition 6 hold as written, given their inputs. There are four precisions (V1–V4).
2. **As a derivation of D⁻ from D⁺ it is circular, through (DESC-maps)⁺ at →.**
   - Lemma 1 uses Lemma 2 of `universal-from-descent.md`. That lemma and its Lemma 1 use (DESC-maps) at →.
   - (DESC-maps) at → is not a rule. Its proof uses **(universal)⁻ at →** in §3.3 step 1: "E ×_S [I, S] → E is cartesian over the source, so by (universal)⁻ it is the collage of its parts". A collage is a gluing along an arrow, so this is the case → and not the case ≡.
   - It also uses **the cartesian image of Lemma 2** there: "the other end is the cartesian image". That is (effective)⁻ at → over ⊤, giving that {0} → I is a cartesian fibration. It is used again in §3.3 step 2.
   - So Proposition 2, which proves (universal)⁻ at →, depends on (universal)⁻ at →.
3. **Proposition B and (universal)⁻ at ≡ are not a problem.** Every use of the cartesian variance at ≡ is covered by `equivalences-without-directed-descent.md` §3 (last structures), which uses no descent. The proof of Proposition B with lifts uses (universal)⁻ only at ≡ (§1b of `reviews/descent-proof-with-lifts-check-2026-12-23.md`), so it is fine.
4. **The circle is closed** by `descent-is-effectivity.md` §4 (PR 3359), read in §5 below. My own plan in §3 is superseded by it.

## 1. The steps

**Lemma 1 ✓ (V1).**
- C₁ is a cocartesian fibration over E₁, as a composite: f ↓ E₀ pulled back along (v, y) ↦ h(v^*y), over A ↓ E₁ → E₁.
- (v, y) ↦ v^*y is a functor on A ↓ E₁, by the uniqueness of cartesian lifts. In the kernel that is j⁻ for E₁, read at ⟦D¹⟧-points. Say so, since it is where the cartesian structure of E₁ enters.
- The transport formula and the gluing map k ↦ (1, k) are right. The vertical condition holds.
- Ψ: step 1 uses w ∘ χ ≡ χ₂ ∘ w̃ and that transports in F compose ((tr-comp)). Steps 2 and 3 give both composites, ρΨ ≡ 1 on 𝒜 and Ψρ ≡ 1 on the maps of fibrations. Unlike step 3 of Lemma 3 in `universal-from-descent.md`, this needs no comparison κ, because the second composite is taken on all maps of fibrations. ✓
- *Inputs:* Lemma 2 of `universal-from-descent.md` for L⁻(h), and (DESC-maps) over L⁻(h). Both lead to (DESC-maps)⁺ at →. That is the circle of the verdict.

**Proposition 2 ✓, given Lemma 1.** The arrows are counted by property P of cartesian lifts. The cores come from §4 of `universal-from-descent.md`, step 2.
- **V2.** That step uses "{0} → I is a cartesian fibration" and that pulling back to an end preserves the pseudo pushouts of L⁻(h). The second is (universal) at ≡ in both variances, so it is fine. The first is (effective)⁻ at → over ⊤, or Lemma 2 of `descent-comparison-form.md` read at v = −. It needs its own derivation from D⁺ (§3).

**Corollary 3 ✓.**

**Lemma 4 ✓ (V3).** The proof of Proposition 5 of `fibrations-from-cells.md` builds α⁻, ℓ and the inverse of P from transports of a covariant family. It uses no descent. The extra entry, Inv of the comparison of σ along B, is kept by transport along B⁻ because the two transports of R commute. That is a cell of R, which is covariant in both variables, so it is available. The classifier B comes from `directed-classifier.md`. Its use of D⁻ was removed by `equivalences-without-directed-descent.md`, which is itself unread (§§2–4). **V3:** cite that dependency explicitly, since it carries the claim "D⁺ only".

**Proposition 5 ✓.** It uses Corollary 3 and (T), so it is inside the circle only through Proposition 2.

**Proposition 6 ✓ (V4).** Steps 1–4 each give an equivalence.
- **V4.** The composite has to be φ ↦ tr_φ, and the note asserts this without showing it. It holds: by Lemma 4 the transport of the pullback of El⁻ along a cell is precomposition with that cell, and steps 2 and 3 identify maps out of L⁻(u^*) by their values on the generating arrows, which are the components of tr_φ. Add this line.

**(effective)⁻ ✓**, given Propositions 2 and 6.

## 2. The citation check that was asked for

| Citation | D⁻ used? |
|---|---|
| (universal)⁻ at ≡ (`equivalences-without-directed-descent.md` §3) | no. Last structures |
| Proposition B, part 1, with lifts | only (universal)⁻ at ≡, which is fine |
| `universal-from-descent.md` Lemmas 1, 2 | **yes, indirectly.** They use (DESC-maps) at →, whose proof uses (universal)⁻ at → and the cartesian image of Lemma 2 |
| `universal-from-descent.md` §4, cores | **yes, indirectly.** {0} → I as a cartesian fibration |
| the classifier (`directed-classifier.md`) | not directly. The removal of D⁻ there rests on `equivalences-without-directed-descent.md` §§2–4, unread |
| the opposite category (`wanted-rows-second-batch.md` §4) | D≡ and D→ (table of `equivalences-without-directed-descent.md` §4) |
| `fibrations-from-cells.md` Prop. 5 | no |

## 3. A repair to try

Both uses of D⁻ in the proof of (DESC-maps)⁺ at → can probably be replaced with D⁺ and the lift form.
- **{0} → I is a cartesian fibration.** It is the inclusion of a sieve. Its cartesian structure is trivial once one knows that every arrow of I with target at 0 lies in {0}. That fact follows from Lemma 2 of `descent-comparison-form.md` at the end 1, which is D⁺, together with (Ends) and Hom_I(1, 0) ≃ ∅ (`collage-equivalence-new-kernel.md`). So α⁻ := the identity, ℓ := 1, and j⁻ holds because Q⁻ has the same points as L⁻.
- **§3.3 step 1 without the collage.** Step 1 only reduces the invertibility of c_n to its values at generating arrows. Instead, show directly:
  - c_n is invertible at every point (e, w) of E ×_S [I, S]. Lemma 5 decomposes a crossing w; Lemma 2 at the end 1 and the sieve above cover the arrows within an end.
  - Its naturality cells are invertible at every arrow. They are coherences of (tr-comp), invertible by Lemma N.
  - A lax cell with invertible components and invertible naturality cells at every arrow is invertible. That is R2 of the α-lift check, used for all arrows and not only for generating ones. It needs to be checked that R2 is stated in that generality.

  With this, (DESC-maps)⁺ at → uses D⁺, (universal)⁻ at ≡ and the lift form only, and the circle is gone.

I have not written these out. They are the next step if the note is to be adopted.

## 4. Items

| Item | Owner |
|---|---|
| The circle through (DESC-maps)⁺ at →; the repair of §3 | the author ("Check the strict inner interchange proof"), or this thread if asked |
| V1–V4 | the author |
| A reading of `equivalences-without-directed-descent.md` §§2–4, on which the classifier's "D⁺ only" rests | open; the coordinator |
| Taking the sign out of (universal) and (effective) | after the circle is closed |

## 5. Addendum: the repair in `descent-is-effectivity.md` §4 (PR 3359)

*Read at the coordinator's request, in place of writing my own repair. It covers the same two places as my §3, and its proofs are better than my plan.*

**Lemma 4 (the end 0) ✓.**
- Step 1 uses Lemma 4 of `descent-comparison-form.md` with h := η and h := 1. That lemma uses only the end-1 half of Lemma 2, (effective)⁺ and Lemma 3, and Lemma 3 is Proposition B with (universal)⁻ at ≡ only. L(1) ≃ q^*F₀ is (universal)⁺ for the base change q^*F₀. Its transport along c is 1, since q(c) is an identity.
- Step 2: k₁ and k_t are the identity at the end 0, and points over (y, 0) are points of the end 0, by the ends clause of (effective)⁺. ✓
- Step 3 needs (x, 0) ↓ S as a fibration. That is S₁, by (lift) at arrows, which is on the sheet. ✓
- My plan wanted S ×_I {0} ≃ A and could not get it without the circle. Lemma 4 goes around this: it gets the arrows directly from the transport of a free fibration. ✓

**Consequences ✓.**
- The homs of I come from Lemma 4 at A = ⊤, from the end-1 half of Lemma 2, and from (arr). (arr) uses Lemma 5 of `descent-comparison-form.md`, whose end-0 input is now Lemma 4. So (Ends) holds.
- {0} → I is a cartesian fibration, which matches the sieve argument of my §3.
- The core of S: the full image J is monic by Lemma 4. The multimap (ι₀, ι₁, c) into J gives a section, so J ≃ S. ✓

**Lemma 5 (testing a cell) ✓, with one precision.** "The monic map E′ → [I, E′]" has to be the object of *invertible* arrows of E′. That object is ≃ E′ and monic in [I, E′] by Lemma E⁺ (≡-cells form a sub-object of arrows). An arrow of [I, E′] between two invertible arrows lies in it iff its filler is invertible. That is what the proof uses. With that reading the proof is (T). ✓

**§3.3 step 1, replaced ✓.** The arrow (a, b, φ) of J is (1, b, 1) ; (1, 1, φ) ; (a, 1, 1), up to coherence.
- At (1, b, 1) the square is (tr-comp).
- (1, 1, φ) has source and target with the same ends p e and s₁, so it stays in one of the three parts, where steps 2 and 3 make θ invertible as a whole. Step 3 says "naturally in w", which is what "as a whole" needs.
- For (a, 1, 1), the split of a into its lift and a vertical arrow is N3, in families. ✓

**Is the circle closed?** Yes.
- (DESC-maps)⁺ at → now uses (effective)⁺, (universal)⁺, (universal) at ≡ in both variances (last structures, no descent) and (lift) at arrows. That holds at both types, since the case ≡ uses (effective)⁺ over ⊤ at → only.
- Lemma 1 of `second-variance-from-the-first.md`, Lemma 2 and §4 of `universal-from-descent.md` ({0} → I is now proved), and the classifier rest on nothing at v = −.
- **The classifier does not use the open case of localisation.** `directed-classifier.md` §1 localises the *base* X_∞ at the e_n. These are indexed by K × ℕ, a groupoid, and the families descend by (DESC) at ≡. The case left open by the reading of `equivalences-without-directed-descent.md` is the localisation of a *family* at a family of arrows that is not indexed by a groupoid. That is Proposition B′ in general, and the classifier does not use it.

So `second-variance-from-the-first.md` stands as a derivation of D⁻ from D⁺, with V1–V4 above. The sign can leave (universal) and (effective).
