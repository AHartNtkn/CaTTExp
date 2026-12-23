# Check of `g-abs-uses.md` §5 and §7

*2026-12-23, thread "Check kernel derivations and research answers". This is an independent reading by hand, at argument level. I did not write the note. It covers §5 (Theorem 1, Corollaries 2 and 3) and the parts of §7 that were not checked before. The model of §6 and the truncated case of (W) are checked in `g-abs-uses-s6-check-2026-12-23.md`.*

## Verdict

- **§5 holds**, with three precisions, P1–P3. The cell form of (INV-grpd) is derivable without (G-abs), and so is (GLB) on the left, given (CONN).
- **§7 holds as stated, except one claim.** §0 item 5 says the form for maps "reduces to one statement about groupoids, (W)". That reduction is **not shown**, and I could not supply it (W1). The uses that remain, (Det), (Det°), T2 and (T-hom-pt), are maps over a groupoid between objects that are not groupoids. They need (W_G), which is (INV-grpd) for maps, and not (W).
- The sketch of the monic case needs its induction hypothesis restated (W2). With that, it goes through.
- The argument that no countermodel is an ∞-topos model read at global points is correct (W3).

**For the spec change.** The evidence supports one change: replace (G-abs) by (INV-grpd) as a mark rule in its form for maps, which is (W_G), and derive the form for cells by §5. It does not yet support replacing (G-abs) by (W) alone. That needs a positive answer to question 2 of `archive/conjectures/retired/pointwise-equivalences-over-a-groupoid.md`, which already asks it.

## 1. §5, Theorem 1

The idea is correct. A template cannot have the premise "`inv` at a generic g", so FULL turns that premise into an object F_θ. The template then carries a section s : G → F_θ.

**The body is legal.** By the sheet §6, FULL takes a term c(x) of type A over Γ, x : ⊤ → L, and the type may depend on x. The sheet's own examples, κ_{C(x)} for `grpd_k`, are of this kind. Here c(g) := θ ▹ (V_g → V), with V_g the pullback along g.

**Component.** A generic point v of V has image ḡ in G. FULL-mark at the composite ḡ ; s ; ι gives that θ restricted to V_{ḡ s ι} is `inv`.

- **P1.** The step from V_{ḡ s ι} to V_{ḡ} has to be written out. ε_s : ι s ≅ 1 gives an `inv` cell between the points ḡ s ι and ḡ. The pullback is the all-marked limit, so this cell induces an equivalence V_{ḡ s ι} ≃ V_ḡ over V, and (S-conj) moves the mark along it. "By (FULL-mark) and (S-conj)" is this step.

Then v lifts to V_ḡ, and θ_v is `inv`, hence distinguished by `former-certificates.md` §8.1.

**Naturality.** The fibre (V₁)_g of V₁ = [I, V]_T over g is [I, V_g]_{T_g}. Both are limits of the same diagram, by pasting: an arrow that is vertical over T maps to an identity of G. By §8.2 of `former-certificates.md`, N_θ restricted there is the naturality cell of θ|_{V_g}. That cell is `inv` by (INV-fac), so the premise of (FULL-uni) at 1_G holds at a generic w, through w ; s ; ι and P1. The member is then the template at (N_θ, s′ := ⟨1_G⟩).

- **P2.** The member lives in the hom fibration, whose base is T₁ (pairs over T), not T. The template needs V₁ → T₁ → G. Take T₁ → T → G through the source. It agrees with the V₁ → T → G used for the fibre, and Corollary 2 makes the same choice explicitly. This should be said in the proof.
- **P3.** Evidence. The evidence that s′ needs is (FULL-mark), (S-conj) and (INV-fac) at finitely many cells. No corecursive instance feeds a cell, so the completeness condition of spec §9.2 holds. F_{N_θ} occurs in the substitution of the member only as the type of the parameter s′. That is a type built from earlier parameters, which a template context allows.

*Sanity check in a model.* Take G = T = ⟦D¹⟧ and V = T. Then V₁ consists of identities only, and the theorem says that θ is `dist` once its two components are. That is right, since naturality is tested only along vertical arrows. In parametrized spectra the conclusion holds by the third fact of §6.

## 2. §5, Corollaries 2 and 3

**Corollary 2 holds.**

- [I, V] ≃ [I, V]_G over G uses G's `grpd_1` datum: [I, G] ≃ G, and the pullback along it.
- The fibre of [I, V] over g, through the source, is then [I, V_g] up to this equivalence. N_α is `inv` there by (S-conj) along the equivalence.
- (tr-cc) over 1_V, with χ := 1 and χ′ := α, then gives α `inv`. Both are `dist`: 1 by §8.1, and α by the theorem.

**Corollary 3 holds**, and it is simpler than Step 3 of `primitive-rules.md` §2.

- G := T needs no groupoid, so Core(T) is not used.
- The second premise of the claim is a judgment with A : ⋆ and a : ΣA → W generic. Substituting A := V_g, the fibre at the generic g, and its canonical map is a substitution in the context Γ, g. That is allowed.

*Used:* FULL at `inv` tests, (FIB-coind), (tr-lift), (tr-cc), (INV-fac), (S-conj), the all-marked pullback, and (CONN) through the certificate for Z → ⊤. I found no hidden use of (G-abs), (INV-grpd), (EQ-pt) or (GLB).

## 3. §7, the form for maps

**W1. The reduction to (W) is not shown.** (W) concerns a map of groupoids. The uses that remain are:

- (Det) and (Det°): a map of cocartesian fibrations over Core(S), whose total objects are arbitrary;
- T2's second sentence: W is not a groupoid;
- (T-hom-pt): r : E_G → … is a map between objects that are not groupoids.

These are (W_G): p : A → B over a groupoid G, with p_g `inv` at a generic g, and A and B arbitrary. I tried three routes from (W) to (W_G), and none closes.

1. *(EQ-pt).* A generic point of B lifts, from p_g⁻¹ at the generic point. Full faithfulness is p¹ over A × A. Lemmas D⁺ and D⁻ reduce it to p¹ over Core(A × A). There p¹ is a map over a groupoid between hom objects, Hom_A(x, y) → Hom_B(px, py) over Hom_G(qx, qy). That is (W_G) again, one level up, and the regress never ends.
2. *Coinduction.* The regress cannot be made a cyclic certificate. D⁺ consumes the inverse from the level above to build cells, and a corecursive instance may not feed a cell (spec §9.2, "The evidence").
3. *Cores of cotensors.* (W) does give each Core([Dⁿ, A]) → Core([Dⁿ, B]) `inv`, over Core([Dⁿ, G]) ≃ G, with fibres the cores of the fibres. But no rule concludes p `inv` from all n at once.

So §0 item 5 should say: what is left is the form for maps, (W_G), and (W) is its case for groupoids. §8 item (d) should then read "(G-abs) to (INV-grpd)", with (W) only if outbox question 2 comes back positive. The outbox prompt asks for (W_G) and for its equivalence with (W), so it is already the right prompt.

**W2. The monic case: the induction hypothesis.** The claim is that a monic p over G with B `grpd_k` is `inv`. The sketch inducts with a hypothesis that reads like "monic into a `grpd_{k−1}` object, through which points lift". That statement is false at k ≥ 2: Core(B) → B is monic, and every point lifts. The induction has to keep the form "over a groupoid, `inv` on fibres":

- *Hom step.* Hom_A(x, y) → Hom_B(px, py) is a monic map over the groupoid Hom_G(qx, qy). Its fibre over u : qx → qy is `inv`. To see this, take a cocartesian lift ℓ : x → x′ of u in A → G. It exists and is `inv`, because the base is a groupoid. p ℓ is `inv`, hence cocartesian in B. Composing with ℓ identifies the fibres over u with Hom_{A_{g′}}(x′, y) → Hom_{B_{g′}}(px′, py). That map is `inv` because p_{g′} is.
- *Over Core(A × A).* p¹ is monic, because [I, p] is. It is a map over the groupoid Core(A × A) ×_{G×G} [I, G], with fibres the hom maps above. The total object is `grpd_{k−1}` for k ≥ 2.

With this hypothesis, the step goes: the induction over Core(A × A), then D⁺ and D⁻ over A × A, then (EQ-pt). The base case k = 1 is Lemma GM. So the sketch is right once it is restated this way.

**W3. No countermodel of the ∞-topos kind: correct.**

- In parametrized spectra, the counit (S, 0) → (S, E) is an effective epimorphism. Its Čech nerve has spectra ΩᵐE, and the colimit returns E.
- D = ΔΓB is the colimit of its points, so descent makes f over D invertible from its fibres.
- Pullback along an effective epimorphism is conservative.

The same argument gives (W_G), which agrees with §6 ("(INV-grpd) holds by the third fact").

**W4.** The claim that f is ∞-connected (image and iterated diagonals) is correct. So is the remark that this is not enough by itself.

**W5.** "What still needs the form for maps" agrees with the table of §3.

## 4. Open items

| Item | Owner |
|---|---|
| P1–P3 and W2 written into `g-abs-uses.md` | "Check the strict inner interchange proof" (author) |
| §0 item 5 and §8 (d): (W_G) in place of (W) (W1) | the same |
| Spec change (G-abs) → (INV-grpd) for maps, with the cell form derived by §5 | the same; this check finds no obstacle to it |
| (W_G) from (W), or a countermodel | `archive/conjectures/retired/pointwise-equivalences-over-a-groupoid.md`, question 2 |
