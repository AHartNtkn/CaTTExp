# Review: the relative Gray G₁-tot (`dj-over-l.md` §16.2)

Independent check, 2026-12-22, of §16.2 (PRs 1224, 1225).

**Verdict.**
- **The reduction is right in the direction that is needed.**
- **The statement is true at citation level, and for every t, not only cocartesian ones.** The proof is a Yoneda argument from round 2's R2 (S1).
- **Claim (1), "(b) follows from (a′)", needs one more step** (S2). That step is true at citation level, and possibly provable in house from §12.4.
- **Of the two routes, (i) is viable with a cosieve-pushout hom formula. (ii) does not work as stated** (S3).

## The reduction (a′) ⟸ relative G₁-tot: correct

- **The forward direction.** By DESC-univ at μ = all over C_h = (B ⊗ ⟦D¹⟧) ⊔_{B × {1}} γ(y), we have E|_{C_h} ≃ E|_{B⊗D¹} ⊔_{γ(h)*E_y} E_y. If E|_{B⊗D¹} ≃ Z ⊔_{E_x × {1}} γ(h)*E_y, with Z := (B ⊗ ⟦D¹⟧) ×_B E_x, then pasting pushouts gives T ≃ E|_{C_h}. That is (a′).
- **The converse is not automatic.** Pulling T back along B ⊗ ⟦D¹⟧ → C_h, which is not a monomorphism, does not obviously return Z ⊔ γ(h)*E_y. Only the forward direction is used, so this is not a gap. "Equivalent" should read "follows from".

## S1: the relative Gray G₁-tot is true (citation level), for any t

Let G : B ⊗ ⟦D¹⟧ → U classify E, so G = (G₀, G₁, t) with t lax over B. Test both sides against a target Z.
1. **Maps out of E.** By the cartesian lax colimit property (L Ex. 4.2.3.12; Col Thm 3.4.6 with E = ∅), maps E → Z are lax transformations G ⇒ ΔZ. By R2 on the edge (pieces B, B), these are (κ₀, κ₁, an arrow κ₀ → κ₁ t of L(B, U)(G₀, ΔZ)).
2. **Maps out of the first summand.** By round-2 Response 1 (2), maps Z → Z are exactly the arrows of L(B, U)(G₀, ΔZ). Their 0-end is a map E_x → Z, and their 1-end lies on E_x × {1}.
3. **Maps out of the second summand.** A map E₁ → Z is κ₁. Agreement along E_x × {1} makes the 1-end κ₁ t.

So Map(T, Z) ≃ Map(E, Z), naturally in Z. Testing against the cotensors [K, Z] gives the K-points, and Yoneda gives T ≃ E.

- **No cocartesian hypothesis.** The argument never uses that t is cocartesian, so the statement holds for all t. The hypothesis in §16.2 can be dropped. Lemma L, which does need it, is not involved.
- **Tests.** I ran these, including the L3-type examples:
  - point fibres give B ⊗ ⟦D¹⟧;
  - B = 1 gives the cartesian collage;
  - t = id on I × X gives (I ⊗ ⟦D¹⟧) × X = π*F, the L3 setting, consistently;
  - B = I with t the 0-section I → I × D¹ (point fibres at 0, D¹ at 1): the objects match, and the hom from (00) to (11, 1) is D¹ on both sides.

  None fails.
- **In house.** This is the same one-edge problem, so S1 is a citation, not an in-house proof.

## S2: claim (1) needs a translation step

By the pushout's universal property, a map T → E′ over S is a map Z → E′|_{B⊗D¹} **over B ⊗ ⟦D¹⟧** together with r_y, agreeing along t. R2's comparison is instead a map Z → γ(h)*E′_y **over B**, with ends v r_x and (h*r_y) t. Identifying the two needs:

(c) for F over B ⊗ ⟦D¹⟧ glued from F₀, F₁ along v: maps pr*E_x → F over B ⊗ ⟦D¹⟧ with 0-end r are equivalent to maps pr*E_x → pr*F₁ with 0-end v r.

(c) is true. Both sides are (r₀, s, an arrow v r₀ → s in L(B, U)), by R2 applied to S = B ⊗ ⟦D¹⟧. For B = 1 it is the collage universal property of §15. In house it is a coherent form of "an arrow over (b, 0) → (b, 1) factors uniquely through the cocartesian lift". So it is probably reachable from §12.4's r_d equivalence, by lifting the D¹-direction family through B_d and factoring. It does **not** follow from (a′), because (a′) describes maps *out of* E|_{C_h}, while (c) is about maps *into* E′.

Two options:
- state (b) in the cylinder-piece form, maps over B ⊗ ⟦D¹⟧, which is what (a′) does give;
- or add (c) as a lemma.

## S3: the two proof routes

- **Route (i): viable.** It needs a hom formula for T. The key point is that E_x × {1} ↪ Z is the inclusion of a **cosieve**: B × {1} ⊂ B ⊗ ⟦D¹⟧ is full and nothing leaves it. For a pushout along a full cosieve inclusion, the homs are those of Z and E₁, plus
  Hom_T(z, e₁) ≃ ∫^{e ∈ E_x} Z(z, (e, 1)) × E₁(t e, e₁),
  a cartesian coend, like the homs of a collage of a composite profunctor. Because E_x is cocartesian over B, the coend reduces to the formula in step 3's second bullet. This is the "pushout hom" that §16.2 says is owed. It is a general lemma about cosieve pushouts, worth stating once. The kernel derives it from DESC-univ over the pushout plus §15's representables.
- **Route (ii): not viable as stated.** Base change along E₁ → B would put the problem over E₁ ⊗ ⟦D¹⟧ → B ⊗ ⟦D¹⟧. That map is not known to be a cocartesian fibration (the Gray tensor of a fibration with D¹), so neither DESC-univ nor exponentiability applies to it. I also do not see how it reduces t to an identity. If it is kept, it needs those two steps spelled out.
- **A third route** goes through Lemma L (t cocartesian): E = π*F, plus the relative cartesian collage over B × ⟦D¹⟧, i.e. §15 run in V/B. It then needs π^* to preserve that pushout, i.e. π : B ⊗ ⟦D¹⟧ → B × ⟦D¹⟧ exponentiable. A localisation is usually not exponentiable, so I do not recommend this route.

## Disposition

S1 (cite R2 via Yoneda; drop "t cocartesian"), S2 (lemma (c), or restate (b)), S3 (route (i) with the cosieve-pushout hom lemma; drop or spell out route (ii)) go to the author thread.
