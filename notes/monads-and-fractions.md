# Monads with all higher coherence, monadicity, and fractions

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof". Argument level. **§§1–3 are read and hold; §§4–6 read against the sheet of 2026-12-23 in `reviews/monads-and-fractions-4-6-check-2026-12-23.md`: they hold, and its points M-1 to M-4 are written in. Lemma M and the proof of Theorem 3 are read and hold (`reviews/monads-and-fractions-lemma-m-theorem-3-check-2026-12-23.md`), with its corrections N-1 and N-2 written in.** (First check: `reviews/monads-and-fractions-check-2026-12-23.md`, points applied.) It closes the gaps of `wanted-results-additions.md`. Uses `directed-classifier.md`, `wanted-rows-derivations.md` §§2–3, and the encode–decode lemma of `descent-and-what-it-gives.md` §2.*

## 0. Outcome

| Question | Answer |
|---|---|
| A monad on C with all higher coherence, as finite data | **Yes**: an object D with a left adjoint j : C → D that hits every object. The coherence cells are the composition of D (§1) |
| Its object of algebras | **Yes**, for any such monad, with its free–forgetful adjunction (§3) |
| Monadicity | **Yes**, with the colimits stated through algebras (§4). The form with split simplicial objects is Theorem 2a, for (∞,1)-categories |
| Homs of C[W⁻¹] by fractions | **Yes**, when W acts on fractions by equivalences (§5). For 1-categories the Ore conditions give this |
| New rules | none |

## 1. What a monad is

The usual data T, η, μ need an associativity cell, a pentagon, and so on, without end. Those cells say that Kleisli arrows c → T c′ compose associatively. So take the Kleisli object as the datum:

> **Definition.** A monad on C is an object D with a map j : C → D such that
> 1. j has a right adjoint U;
> 2. j hits every object: D is the full image of Core(C) → C → D.

- It is finite data, and both conditions are properties. For 1, a right adjoint is a universal arrow at each object of D (`wanted-rows-derivations.md` §3).
- T := U j, η is the unit, and μ is the counit between j and U. Every coherence of T is a coherence of two maps and two cells with the triangle laws.
- Hom_D(j c, j c′) ≃ Hom_C(c, T c′).

*It is the right notion.* For (∞,1)-categories, monads on C are equivalent, by the Kleisli construction, to the essentially surjective left adjoints out of C ([Henry–Meadows, arXiv:2106.02706](https://arxiv.org/abs/2106.02706), stated in the introduction, proof in its §7). On the side of algebras, monads are equivalent to monadic right adjoints ([Haugseng, arXiv:2002.01037](https://arxiv.org/abs/2002.01037), Theorem 1.2 and Corollary 5.8, numbers checked in the arXiv version; for objects alone also Lurie, *Higher Algebra*, §4.7.3).

*Every adjunction gives one.* For L ⊣ R with L : C → E, let D be the full image of L on objects. L factors through D by (FULL-uni) (`core-and-points-operations.md` §2A). D → E is fully faithful, so R restricted to D is still right adjoint.

*From T, η, μ with laws.* Let C be a 1-category with T, η, μ and the three laws. The object C^T of algebras is a limit, with entries x : W → C, a : T x → x and the two laws. Put free(c) := (T c, μ_c), and let D be the full image of free : Core(C) → C^T. By the usual computation, composing with η_c is an equivalence Hom(free c, (x, a)) ≃ Hom_C(c, x), with inverse f ↦ a ∘ T f. For a 1-category the three laws are all that this uses. So there is a universal arrow at each object of C^T. By the dual of `wanted-rows-derivations.md` §3 this gives the left adjoint C → C^T, with its action on arrows f ↦ T f. It factors through D by (FULL-uni), and D is the monad. ∎ For an n-category the same works with the finitely many further cells in the definition of an algebra and its maps.

This follows the same pattern as the classifiers: a condition takes the place of an operation with coherence.

## 2. Families over a fixed base

`directed-classifier.md` works with a base object D in addition.

> Let K be a groupoid and M → K × D a family whose members M_k → D are cartesian fibrations. There is an object P whose homs are Hom_P(k, k′) = maps M_k → M_k′ over D that preserve lifts. Maps I → P are the families over I × D, covariant in I and contravariant in D, whose members over Core(I) are merely equivalent to some M_k.

*Proof.* The same, with E a sort over X × D, and T_n(k, x) := the maps M_k → E_n(x) over D that preserve lifts. Read a family over X × D as a **fibration E → X together with a map E → D**, whose fibres E_x → D are cartesian and whose transports preserve lifts. It is not a fibration glued over (T ⊗ I) × D, since that is not (T × D) ⊗ I.
1. The fibration over X is glued along arrows as in `directed-classifier.md`, and the encode–decode of its §2 concerns X only.
2. The map to D is glued from maps on the pieces. This needs that the total object over the glued base is the glue of the total objects, which is (COLL′) (`descent-and-what-it-gives.md` §6).
3. The two conditions are fibrewise, so they are checked on the pieces. ∎

*Representables.* Take K := Core(D) and M_d := D ↓ d. By Yoneda Hom_P(d, d′) ≃ Hom_D(d, d′). The family of all commas gives D → P, fully faithful and hitting every object, so D ≃ P by (E′), which is (gen). So **an arrow of D, or a map into D, is the same as one between families of representables.**

## 3. Algebras

Let j : C → D be a monad. An algebra with carrier x : C is a contravariant family over D whose restriction along j is the representable C ↓ x.

*Why.* Such a family P has P(j c) ≃ Hom_C(c, x). An arrow j c → j c′, that is c → T c′, acts by Hom_C(c′, x) → Hom_C(c, x). At c := T x, c′ := x, and the arrow j T x → j x given by the counit, the identity of x goes to a map a : T x → x. The laws of a, with all coherence, are the functoriality of P.

*The object of algebras, EM.*
1. The members of these families are the fibres P(j c) ≃ Hom_C(c, x), so they come from one given family. By the cartesian form of `directed-classifier.md`, Theorem 2, contravariant families over D with such fibres are maps D → B⁻ for an object B⁻. *The cartesian form* has the same proof with the arrows g reversed. (DESC) at → and the encode–decode lemma hold in both variances, and the other inputs have no direction.
2. Put K := Core( Fun(D, B⁻) ×_{Fun(C, B⁻)} Core(C) ), where Core(C) → Fun(C, B⁻) is x ↦ C ↓ x. This is the groupoid of algebras.
3. EM is the object of §2 for the family over K × D. Its arrows are the maps of families over D, which are the maps of algebras.

> **Proposition 1.** Maps W → EM are families over W × D, covariant in W and contravariant in D, together with x : W → C and an equivalence of the restriction along j with C ↓ x. The map U : EM → C, P ↦ x, has the left adjoint c ↦ D ↓ j c. The full image of that left adjoint is D.

*Proof.* The first part is the universal property in §2, with §2's remark on representables applied to C: a map x : W → C is the same as a family of representables. A map D ↓ j c → P over D is, by Yoneda, an element of P(j c) ≃ Hom_C(c, x). That is the adjunction. The composite is f ↦ U f ∘ η_c: the equivalence P(j c) ≃ Hom_C(c, x) is natural in maps of algebras, by the first part at W = I, and at P = D ↓ j c it sends 1_{j c} to η_c. So η_c is a universal arrow in the sense of `wanted-rows-derivations.md` §3. The last sentence is the remark on representables, for D. ∎

So a monad is recovered from its algebras.

## 4. Monadicity

Let L ⊣ R with L : C → E, and let D ⊂ E be its monad, with inclusion ι. The comparison κ : E → EM sends e to the family Hom_E(ι –, e). Its carrier is R e.

> **Lemma M (test on the objects j c).** Let m : F → G be a map of fibrations over D, of either variance. If the pullback of m along Core(C) → D is an equivalence, then m is an equivalence.

*Proof.* Let O be the locus of the d in Core(D) at which m is an equivalence: the last structure over Core(D) with inverse data for m on the fibre. It is monic. Let M be the full sub-object of D on O. By hypothesis Core(C) → Core(D) factors through O. D is the full image Img(g) of g : Core(C) → D (§1), so it is the initial object over D that contains Core(C) and has all arrows of D. M → D is fully faithful and receives Core(C) through O, so it is another such object, and there is a map D → M over D. A fully faithful map with a section is an equivalence. Hence M ≃ D, and by (img) O ≃ Core(D). So m is an equivalence over Core(D), and then everywhere, by Theorem 1 of `equivalences-without-directed-descent.md` §2. That theorem holds over any base, with directed arrows, because m commutes with transport. ∎

> **Theorem 2.** κ is an equivalence if and only if
> 1. R reflects equivalences;
> 2. for each algebra P the colimit of ι weighted by P, written |P|, exists in E, and the map x → R|P| from the carrier of P is an equivalence.

*Proof.* Suppose 1 and 2. By the definition of a weighted colimit, Hom_E(|P|, e) ≃ Hom_EM(P, κ e). So κ has the left adjoint P ↦ |P|, by `wanted-rows-derivations.md` §3. Its unit P → κ|P| is a map of families over D. At j c it is Hom_C(c, x) → Hom_C(c, R|P|), an equivalence by 2. So the unit is an equivalence, by Lemma M. By the triangle law κ sends the counit |κ e| → e to an equivalence, and so does R = U κ. By 1 the counit is an equivalence.
Conversely, let κ be an equivalence. Then |P| := κ⁻¹ P. And U reflects equivalences: this is Lemma M again. ∎

*Compared with Beck's theorem.* There the colimits are split coequalisers, or split simplicial objects. For a 1-category |P| is the coequaliser of L T x ⇉ L x, and it is split after R, so Theorem 2 gives Beck's theorem. For (∞,1)-categories |P| is the colimit of the simplicial object L Tⁿ x, as follows.

*Theorem 2a was added on 2026-12-23 by "Rewrite the kernel summary sheet". It is **read** and holds (`reviews/theorem-2a-monadicity-reading-2026-12-23.md`): it is HA 4.7.3.5 with the same conditions.* C and E are (∞,1)-categories. A simplicial object Y of E is **split after R** if R Y extends along Δᵒᵖ → Δ_⊤ᵒᵖ, [n] ↦ [n] ⋆ ⊤, where Δ_⊤ is the category of nonempty finite ordinals and maps that keep the last element.

> **Theorem 2a (split simplicial objects).** κ is an equivalence iff R reflects equivalences, and every simplicial object of E that is split after R has a colimit, which R keeps.

*Proof.*
1. *Split objects.* Let X : Δ_⊤ᵒᵖ → C, with value x at the ordinal ⊤ with one element. Its restriction to Δᵒᵖ has the colimit x, and every functor keeps this colimit. The maps [n] ⋆ ⊤ → d in Δ_⊤ are the maps [n] → d in Δ, so the comma of the functor Δ → Δ_⊤ over d is Δ/d, which has a last object. So Δᵒᵖ → Δ_⊤ᵒᵖ is final. And ⊤ is first in Δ_⊤, since a map out of it goes to the last element.
2. *The resolution of an algebra.* Let P be an algebra with carrier x. The adjunction F ⊣ U between C and EM is a map from the free adjunction into a classifier that contains C and EM. By Theorem 1 of `last-literature-rows.md` its value on endomorphisms of EM is a functor on Δ₊ᵒᵖ, n ↦ (F U)ⁿ. At P it gives a simplicial object P_• with P_n = F Tⁿ x and a map to P. The P_n are free, so they are in D. By the same theorem U P_• extends to Δ_⊤ᵒᵖ, with value x at ⊤.
3. *P is the colimit of P_•, formed in families over D.* Let Q be the family over D with fibre the colimit of the P_n(d). At j c it is the colimit of Hom_C(c, U P_n), which is Hom_C(c, x) by 1. So Q → P is an equivalence at each j c, and by Lemma M everywhere.
4. *So |P| is the colimit of the ι P_n in E:* Hom_EM(P, κ e) is the limit of the Hom_EM(P_n, κ e) ≃ Hom_E(ι P_n, e), by Yoneda over D. And R ι P_• = U P_• is split with value x. So if the condition of the theorem holds, |P| exists and x → R|P| is an equivalence. Theorem 2 applies.
5. *Conversely* let E = EM, and let Y_• be split after U with value x. The family over D with fibre the colimit of the Y_n(d) is Hom_C(–, x) along j, by 1. So it is an algebra with carrier x. It is the colimit of Y_• in EM, and U keeps it. ∎

This is J. Lurie, *Higher Algebra*, Theorem 4.7.3.5. For E and C with 2-cells that are not invertible it is not claimed.

*Example.* Groups over sets: E has the coequaliser of the two maps between free groups on T x and x. The underlying set of it is x. A map of groups that is a bijection is an isomorphism.

## 5. Fractions

Let W be a family of arrows of C. An arrow c → y of C[W⁻¹] should be a class of pairs c ← c′ → y, with c′ → c in W.

**Data for c:** an object N with a map s : N → C such that s sends all arrows of N to arrows that become invertible in C[W⁻¹], N′ ≃ ⊤, and N has a point over c. Here N′ is the localisation of N at all its arrows. (It is the free groupoid |N| if the 2-cells of N are invertible. In general N′ still has directed 2-cells.) *Example:* N is the category of all w : c′ → c in W, with the arrows v of C over c between them. From w v ≡ w′ one sees that v becomes invertible. N has the terminal object 1_c.

**The family.** Let H be the fibration over C that is free on s ↓ C with its vertical cells (n, f s(v)) → (n′, f), for v : n → n′ in N, made invertible, that is, the localisation of the family s ↓ C at these arrows. The arrows are vertical, and transport along g : y → y′ sends the one at (v, f) to the one at (v, f ; g). So by Proposition B′ of `lost-results-still-wanted.md` §2.3 (with `localisation-of-families.md` §1, since the parameter (v, f) runs over an object with directed arrows), H is a fibration, s ↓ C → H preserves transport, and H has the universal property among fibrations over C. Its elements over y are the pairs (n, s(n) → y), up to arrows of N.

> **Theorem 3.** If the transports of H along W are equivalences, then Hom_{C[W⁻¹]}(c, y) ≃ H_y.

*Proof.* Theorem 11 of `standard-results-written-out.md` §7 reduces this to one property of H, with the point u := (n₀, 1), where n₀ is the point of N over c: *for every fibration F over C that inverts W, the maps H → F that preserve transport are the points of F_c, by their value at u.* That theorem rests on Lemma 10 there: C[W⁻¹] is the pushout of G ← G ⊗ I → C for the family w : G ⊗ I → C, G any object, and pullback along γ : C → C[W⁻¹] is an equivalence from families over C[W⁻¹] to families over C that invert W, with their maps.
1. *Maps out of s ↓ C.* By the Yoneda theorem at a general map (`fibrations-from-cells.md` §5, at q := s), they are the maps z : N → F over s, and z gives (n, f) ↦ f_! z(n).
2. *Maps out of H.* The map of z inverts the arrow at (v, f) iff f_! inverts the comparison s(v)_! z(n) → z(n′). This holds for all f iff it holds for f = 1. So maps H → F are the z that send every arrow of N to a lift, that is, the maps of fibrations 1_N → s*F over N.
3. *These are the points of F_c.* F ≃ γ*F̄ by Lemma 10. s sends every arrow of N to one that is invertible in C[W⁻¹], so s*F inverts every arrow of N. N′ is the localisation of N at the family of all its arrows, ev : [I, N] ⊗ I → N. So Lemma 10, at N and G := [I, N], says that s*F is the pullback of a family F″ over N′, and that maps 1_N → s*F are maps 1 → F″ over N′ ≃ ⊤. These are the points of F″, by their value at any point of N. At n₀ this is F_c. ∎

*N′ ≃ ⊤ if N has a terminal object t.* The arrows to t are a cell from 1_N to the constant map at t. Its components become invertible in N′. Its naturality 2-cells are invertible already in N, because Hom(n, t) ≃ ⊤. So in N′ the cell is invertible, and η : N → N′ is ≡ to a constant map. By the universal property so is 1 on N′.

This is the form of the calculus of fractions in Cisinski's book *Higher Categories and Homotopical Algebra*, §7.2 (read in the author's online version of July 30, 2026). His Theorem 7.2.8 is this statement for (∞,1)-categories: colim over s : z → x of Hom_C(z, y) ≃ Hom_{C[W⁻¹]}(γ x, γ y).
- *The condition is the same.* His Definition 7.2.6 asks that W(x) → C is W-local, which means that the functor y ↦ colim Hom_C(z, y) sends the maps of W to invertible ones (7.2.7). That is our hypothesis on H.
- *The data for c are a little more general here.* His W(x) has a final object over x, and the maps to it lie over W (Definition 7.2.2). So all its arrows become invertible in C[W⁻¹], and W(x) localised at all its arrows is ⊤. Theorem 3 uses only these two facts and a point over c.

**The Ore conditions give the hypothesis, for 1-categories.** Let C be a 1-category, and take C[W⁻¹] as a 1-category too, so that only families of sets F′ occur. Suppose W contains identities and composites, and:
- (O1) for t : y → y′ in W and h : c′ → y′ there are v : c″ → c′ in W and k : c″ → y with t k ≡ h v;
- (O2) if t f ≡ t g for f, g : c′ → y and t in W, then f v ≡ g v for some v in W.

Then H_y may be taken to be the set of pairs (w : c′ → c in W, f : c′ → y), where (w, f) ~ (w v, f v) whenever w v is in W. By (O1) and (O2), two pairs are related iff they agree after one such step on each side. Let t : y → y′ be in W. The transport is (w, f) ↦ (w, t f).
- *Surjective.* Given (w, h) over y′, take v, k from (O1). Then (w, h) ~ (w v, h v) ≡ (w v, t k).
- *Injective.* If (w, t f) ~ (w₁, t f₁), pass to a common w₂ with t f v ≡ t f₁ v₁. By (O2) f v and f₁ v₁ agree after one more step. So (w, f) ~ (w₁, f₁).

A map of sets that is injective and surjective is an equivalence, with effective quotients (`descent-and-what-it-gives.md` §4.10). ∎ *Example:* for the derived category, C is the homotopy category of complexes and W the quasi-isomorphisms, and (O1), (O2) are the usual arguments with cones.

*Not covered:* that the same H computes the homs of C[W⁻¹] as an (∞,1)-category. This is true, and it needs that a filtered colimit of sets is a set.

*That H_y is the localisation of the fibre of s ↓ C at y* is the second half of Proposition B′. Theorem 3 does not use it. A user who computes H_y does.

## 6. Coherent adjunctions

An adjunction, given as an equivalence L ↓ E ≃ C ↓ R over C × E, has all coherence, since it is one equivalence of families. The data (unit, counit, two triangle laws) give that equivalence. Two such data for the same L that give the same equivalence can still differ in the second triangle cell. So a user who wants "the" adjunction uses the equivalence, or the unit alone with the property that it is universal. With this the row has an answer, and the free adjunction is not needed.

## 7. To check

| Point | Why |
|---|---|
| Lemma M, and the proof of Theorem 3 | read 2026-12-23, both hold. N-1 and N-2 are written in |
| The condition in Cisinski §7.2 | checked in the source 2026-12-23: Definitions 7.2.2 and 7.2.6, Theorem 7.2.8 |
| Theorem 2a, Beck's theorem through split simplicial objects | done (`reviews/theorem-2a-monadicity-reading-2026-12-23.md`): it holds |
