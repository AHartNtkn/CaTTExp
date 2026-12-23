# Reading of `conjectures/answered/universality-from-descent-kernel-2026-12-23.md`: C2 and (DESC-univ) from transport and descent for preserving maps

*2026-12-23, by "Derive groupoid marks from the core", at the coordinator's request. Argument level, independent of the author. Read in the order §1, §4, §6, §7, §2, §3, §5. Rules are those of the summary sheet at 6b865478 (§7 of the sheet), which the claim names. Cited lemmas, read for this check:*
- *`collage-rule.md` §4: Proposition 1, "The collage of any bifibration", and §4.1 with Lemma 4 and Proposition 5;*
- *`dj-from-transport.md` §1, with Lemma N and (P);*
- *`conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`, the derivation of (EQ-pt);*
- *`k-core-inputs.md` §1 (Lemma 1).*

## Verdict

- **§§1, 3, 4, 6, 7 hold** at argument level, and so does the crossing calculation (3) of §2. With them (DESC-univ) at full marking follows, without §5, and no step uses descent for all maps.
- **The dependency check at the end is too short (F4).** §4 needs maps out of P, so it needs P ≃ K(H_P). That is (COLL′), Proposition 5 of `collage-rule.md` §4.1, and it rests on:
  - (EQ-pt), whose derivation uses (G-abs), FULL at points and a test at a generic point;
  - Lemma 4, which uses FULL and (FULL-mark) at a generic point of I.

  So (DESC-univ) as derived here uses FULL, (G-abs) and a generic-point test, by way of (COLL′). It also uses Lemma N, which is a `fib` certificate on Dist (F5).
- **§5 holds** given its inputs: the family test (GLB), the inner interchange rule and (PS-fac). The family test is a test at a generic suspension, and its FULL form is Corollary 3 of `g-abs-uses.md` §5.

## 1. Pushouts from descent on invertible comparisons

**Holds.**
- *The core of Fib(S) over a pseudo pushout.* Take S as colim^μ over x₀ → x₁ and x₀ → x₂, with both arrows labelled. Then a descent datum is (E₁, E₂) with two equivalences out of E₀, and E₀ can be eliminated.
  - Objects come from (DESC₀).
  - Equivalences come from (DESC_{k+1}). Here θ need only be cocartesian, which components that are equivalences are.
  - Uniqueness is (DESC_{k+2}) applied to two lifts, with (LIFT-inv) at the DESC row, since DESC is a row of (LIFT). The text says "uniqueness at successive levels", and that is what is meant.
- *(1).* This is the step that matters. S ⊗ I is colim^μ of one **unlabelled** arrow with γ(v) = 1_S. A descent datum at an unlabelled v of dimension 1 is E_v : E_x → E_y over S, an **arbitrary** map: the sheet asks nothing more of E_v. So the objects of Desc are triples (X, Y, any map over S).
  - DESC₀ is used at a partial μ. DESC_{k+1} is used with θ cocartesian: an equivalence of triples has an invertible square, and that square is the comparison along the unlabelled variable.
  - So the core of Fib(S ⊗ I) is the core of the triples. Its fibre over (X, Y) is the core of Map_{/S}(X, Y), with all maps.
  - Semantically this is the fact that cocartesian fibrations over the lax Gray cylinder classify lax transformations, that is, arbitrary maps over S.
- *Pushouts of totals.* (S₁ ⊔ S₂) ⊗ I is the pushout of the S_i ⊗ I, because ⊗ I has the cotensor [I, –] as right adjoint. Then (1) at Y := S × Z turns maps E → Z into a pullback of the maps out of the restricted totals.
- *Rules used:* (DESC₀) and (DESC_{k+1}) for cells of Fib, at both kinds of μ; (LIFT-inv) at the DESC row; R_μ, so (FIB-tr) and (tr-nat); the cotensor. No descent for all maps, no FULL, no point test. Fibration types enter only because the cells of Fib(S) are DistPres and CC.
- **For the new descent on finite data:** §1 needs exactly one thing of it. The datum over an unlabelled arrow must allow an **arbitrary** transition map. If the new Desc asks for a preserving map there, (1) fails and so does all of §1.

## 4. The universal property with one family of marks

**Holds, with F4 and F5.**

**The fillers of (8).** I checked both actual fillers against (2) and (9).
- *Source action.* (7) is used at exactly one place: N_θ(d_a), for d_a : m₋ ⇒ m over 1_x. That cell is a point of V over the parameter, so substituting into (7) is right. The other two steps are images of (9), and the composite runs from j_{ha} to j_h i₀ a, which is the direction of (2).
- *Target action.* Here e z = 1. Two distinguished lifts over the same u are compared by (tr-cc) and the uniqueness in (5), so d_z is invertible, and then N_θ(d_z) is invertible by (INV-fac). (7) is not needed here.
- *The use of Lemma N.* It is right. The hypothesis is N_u(z) invertible **as a family** over Q, and (4) gives that: it is the canonical composition comparison for the source action and an identity for the target action. The conclusion is N_λ(z) as a family. The author's warning not to apply (tr-cc) in a hom fibration with varying ends agrees with the caveat to (c3) in `dj-from-transport.md` §1.
- *Cancelling the whiskering.* It is right. N_h(z) is invertible, because h is the universal E-component and z is an action arrow. Remove the invertible factor N_λ(z), whiskered by w₊. That leaves N_w(z) ▹ λ₋.
  - To reflect invertibility through (–)λ₋, the author turns N_w(z) into a cell over a fixed base, using N_v(z). That cell lies in a pullback, where (LIFT-inv) applies to each component.
  - Then (5) at level 1 is fully faithful on cells, so it reflects invertibility.
  - The text is compressed, but every step is available.
- *Uniqueness through M.* M is built using that an invertible cell factors through the collapse D² → I up to identification. That is (path) together with (ind), which the kernel without marks has. The cancellations on P use (6) and the uniqueness at the two marked attachments of K(H). Both are right.

**F4 (the main finding).** "(COLL) gives a map from P" needs P ≃ K(H_P), which is (COLL′). That is Proposition 5 of `collage-rule.md` §4.1, and it uses:
- Lemma 4: FULL at I, (FULL-lift), and (FULL-mark) at the point r b, which is a test at a generic point of I;
- (EQ-pt) at κ. Its derivation uses (G-abs), FULL at points, (MIX-intro) with (GLB-Σ), and the test of its §1.1: a product family invertible at a generic point is invertible as a family, by (tr-cc). It uses lax and pseudo DESC₀ and DESC₁ for preserving maps only. It uses neither (DESC-univ) nor descent for all maps, so there is no circle.

Input 2 of the note lists "(EQ-pt), FULL at the interval". But the dependency check says "Sections 2–4 use only that result, the arrow collage, transport and the two marked attachments", and that hides that §4 uses FULL, (G-abs) and a generic-point test.

**F5.** Lemma N is a certificate (`fib`) with one template and its dual, on the type Dist. Its components step is a test at points, through Dist's clause "for every point w". Its naturality step uses a generic arrow β. Both are inside Dist and (tr-lift) as the sheet states them, and the sheet itself notes that (tr-lift) "says that a cell between maps is invertible if it is invertible at points and has invertible naturality". So §4 uses Dist's built-in test at points, which is not an extra rule. But it must be rebuilt in whatever replaces the fibration types.

## 6. Higher indices need only epimorphisms

**Holds.**
- Epi means that restriction is a monomorphism of mapping spaces.
- *Closure.* Under ⊗ I by currying into [I, Z]. Under composites. Under coproducts and pushouts, as colimits in the arrow category.
- *The factorisation c_{K⊗I} = c_I(P_K → B⊗K) ∘ (c_K ⊗ I).* This is by pullback pasting. P_K → B ⊗ K is cocartesian, by the base-change certificate, so §4 applies to it.
- *Pushouts and coproducts in K.* E ⊗ – is cocontinuous, and §1 makes P_{K₁ ⊔ K₂} the pushout of the P_{K_i}, for an existing fibration.

**F6 (citation).** D^{n+1} = (Dⁿ ⊗ I) ⊔_{Dⁿ ⊗ ∂I} ∂I is the Gray suspension as a quotient of the cylinder. The derivation of (EQ-pt) uses the same presentation (its suspension step), but it should be cited where the kernel defines ⊗.

## 7. The comparison of (DESC-univ)

**Holds.**
- *Step 1.* At full marking the new datum at v is an invertible cell between maps B_v → S relative to the boundary. The label makes it invertible as a cell between maps, so its naturality in γ(x) is included. Its faces are earlier cells. So the new colimit is the pushout along the fold.
- *Step 2.* §1, plus the transport along the invertible cocone cell, which is an equivalence by (tr-comp) with the inverse cell, plus (tr-nat) at the boundary.
- *Step 3.* Epi is enough. Both maps P_v → Z already exist, and for an epi q, restriction along q is an equivalence on paths between two maps out of the target. The boundary version follows by taking fibres.
- *Rules used:* §1, §6, (tr-comp), (tr-nat), (LIFT-inv) on the globe, and (DESC₀) at full μ.

## 2. Crossings: the calculation (3)

**(3) follows from the collage lemma as cited.** "The collage of any bifibration" (`collage-rule.md` §4) asks three things of H → X × Y:
- H is cocartesian over Y, so that it can serve as P's fibre over Y in DESC₀;
- H has cartesian lifts over X, for the transition (f, u) ↦ f*u;
- the exchange law holds, for the attachment over Q_t.

D = [I, B] ×_B [I, B] meets all three:
- grouped as (l, u, x) it is a comma P ↓ B, so it is cocartesian over r;
- grouped as (x, v, r) it is B ↓ Q, so it is cartesian over l (Lemma 1 of `k-core-inputs.md`);
- the two actions act on different factors, so the exchange comparison is invertible.

The lemma then gives H_{K(D)} ≃ D, and the text shows K(D) ≃ B ⊗ I directly, with identity ends. I checked both composites. The second uses the two inverted fillers of (2), on (1_x, 1_x) and then on (u, 1_x). The lemma computes the whole object of crossings, with D's non-invertible square components, and not only its points. That is the right statement for the lax Gray cylinder, whose crossings form the object of factorisations.

(3) does **not** need (COLL′) or (EQ-pt). The lemma uses:
- (DESC₀);
- DESC₁ for preserving maps, at both variances: step 3 of Proposition 5, "DESC₁ with (DESC-cc)";
- Lemma L Step 4 with L3 (`dj-over-l.md`), for the attachments;
- (tr-lift) and (tr-cc), for the free comma.

The end-fibre calculation through T_X uses (DESC₀) at v = −, (DJ-sec), (DJ-uni) and cartesian (tr-lift). It is the X^◁ step of `collage-rule.md` Proposition 1, step 1, by another route.

## 3. Splitting a crossing

**Holds.**
- (4) holds because [I, –] preserves pullbacks, and the end fibres of P are E.
- (5) holds by 2-out-of-3 for (tr-lift) at ν and at νλ.

**F3 (citation).** "νλ is distinguished by (tr-mark) and (tr-comp)" needs the closure of Dist under composites of two distinguished families. That closure is not among (c1)–(c3) of `dj-from-transport.md` §1, where (c2) is a composite with an invertible family only. Cite it, or derive it: ν and λ are both lifts by (FIB-tr), and (tr-comp) gives tr_{vu} ≅ tr_v tr_u together with its λ. So the derivation is short.

## 5. From the fibres to the universal family

**Holds, given its inputs.**
- *At points of V:* the fibre hypothesis.
- *At a generic ΣA → V:*
  - the factorisation of φ through ℓ by (tr-lift) at levels 0 and 1;
  - (PS-fac) in the fibre E_{y₁}, where θ is pseudo as a cell between maps out of E_{y₁}, families included;
  - the inner interchange rule of chapter 2, for G ξ against a lax N_θ(ℓ);
  - (INV-fac), for the triangles;
  - the cube identity, as in (P) of Lemma N.
- *Inputs:* the family test (GLB), a test at a generic suspension whose FULL form is Corollary 3 of `g-abs-uses.md` §5; and the generic point y : ⊤ → B in the hypothesis, by design of the claim.

As the author says, §7 does not use §5.

## Rules by section

| § | Uses | All-map descent | Generic-point test | FULL |
|---|---|---|---|---|
| 1 | (DESC₀), (DESC_{k+1}) for cells of Fib, (LIFT-inv), R_μ ((FIB-tr), (tr-nat)), the cotensor | no | no | no |
| 2 (3) | (DESC₀) ±, DESC₁ for preserving maps ±, Lemma L, (tr-lift), (tr-cc), (DJ-sec), (DJ-uni), Lemma 1 | no | no | no |
| 3 | (FIB-tr), (tr-mark), (tr-lift), (tr-comp), Dist under composites (F3), (LIFT-inv) | no | no | no |
| 4 | §§2–3, (COLL′) (F4), Lemma N (F5), (tr-cc), (INV-fac), (LIFT-inv) at pullbacks, (path) and (ind) | no | **yes**, through (COLL′) and Dist | **yes**, through (COLL′) |
| 5 | (GLB), inner interchange, (PS-fac), (tr-lift), (P) | no | **yes** | **yes**, if (GLB) is its FULL form |
| 6 | §1, §4, base change of Cocart, cocontinuity of ⊗, ΣDⁿ as a quotient of the cylinder (F6) | no | through §4 | through §4 |
| 7 | §1, §6, (tr-comp), (tr-nat), (LIFT-inv), (DESC₀) | no | through §4 | through §4 |

## Open items

| Item | Owner |
|---|---|
| F4: state in the note that §4, and so (DESC-univ), rests on (COLL′), with its uses of FULL, (G-abs) and a generic-point test | "Extend classifiers and fibration colimits" (holds the note) |
| F3, F6: two citations | the same |
| Lemma N and the lifting fact (5) without Dist (the lift question) | "Extend classifiers and fibration colimits" |
| (COLL′) without FULL | "Check the strict inner interchange proof" |
| For the descent on finite data (`cocart-as-comma-algebras.md`): keep arbitrary transition maps over unlabelled arrows (§1) | whoever writes the new descent; "Check kernel derivations and research answers" wrote that note |
