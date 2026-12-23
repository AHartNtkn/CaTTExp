# Monads with all higher coherence, monadicity, and fractions

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof". Argument level. **§§1–3 are read and hold; §§4–6 read against the sheet of 2026-12-23 in `reviews/monads-and-fractions-4-6-check-2026-12-23.md`: §§4, 6 hold, §5 needs M-1 to M-4** (`reviews/monads-and-fractions-check-2026-12-23.md`, points applied). It closes the gaps of `wanted-results-additions.md`. Uses `directed-classifier.md`, `wanted-rows-derivations.md` §§2–3, and the encode–decode lemma of `descent-and-what-it-gives.md` §2.*

## 0. Outcome

| Question | Answer |
|---|---|
| A monad on C with all higher coherence, as finite data | **Yes**: an object D with a left adjoint j : C → D that hits every object. The coherence cells are the composition of D (§1) |
| Its object of algebras | **Yes**, for any such monad, with its free–forgetful adjunction (§3) |
| Monadicity | **Yes**, with the colimits stated through algebras (§4). The reduction to split simplicial objects is not done |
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

> **Theorem 2.** κ is an equivalence if and only if
> 1. R reflects equivalences;
> 2. for each algebra P the colimit of ι weighted by P, written |P|, exists in E, and the map x → R|P| from the carrier of P is an equivalence.

*Proof.* Suppose 1 and 2. By the definition of a weighted colimit, Hom_E(|P|, e) ≃ Hom_EM(P, κ e). So κ has the left adjoint P ↦ |P|, by `wanted-rows-derivations.md` §3. Its unit P → κ|P| is a map of families over D. At j c it is Hom_C(c, x) → Hom_C(c, R|P|), an equivalence by 2. Every object of D is some j c, so the unit is an equivalence. By the triangle law κ sends the counit |κ e| → e to an equivalence, and so does R = U κ. By 1 the counit is an equivalence.
Conversely, let κ be an equivalence. Then |P| := κ⁻¹ P. And U reflects equivalences: a map of families over D is one if it is one at each j c. ∎

*Compared with Beck's theorem.* There the colimits are split coequalisers, or split simplicial objects. For a 1-category |P| is the coequaliser of L T x ⇉ L x, and it is split after R, so Theorem 2 gives Beck's theorem. For ω-categories |P| is the colimit of the simplicial object L Tⁿ x. That is a statement about infinite diagrams, not needed for the theorem, and not done.

*Example.* Groups over sets: E has the coequaliser of the two maps between free groups on T x and x. The underlying set of it is x. A map of groups that is a bijection is an isomorphism.

## 5. Fractions

Let W be a family of arrows of C. An arrow c → y of C[W⁻¹] should be a class of pairs c ← c′ → y, with c′ → c in W.

**Data for c:** an object N with a map s : N → C such that s sends all arrows of N to arrows that become invertible in C[W⁻¹], |N| ≃ ⊤, and N has a point over c. *Example:* N is the category of all w : c′ → c in W, with the arrows v of C over c between them. From w v ≡ w′ one sees that v becomes invertible. N has the terminal object 1_c.

**The family.** Let H be the fibration over C that is free on s ↓ C with its vertical cells (n, f s(v)) → (n′, f), for v : n → n′ in N, made invertible. It is an initial model with transport data. Its elements over y are the pairs (n, s(n) → y), up to arrows of N.

> **Theorem 3.** If the transports of H along W are equivalences, then Hom_{C[W⁻¹]}(c, y) ≃ H_y.

*Proof.* By the hypothesis and (DESC) at ≡, H comes from a fibration over C[W⁻¹]. By the encode–decode lemma it is enough that maps H → F′, for a fibration F′ over C whose transports along W are equivalences, are the points of F′_c.
1. s ↓ C is free on s, so maps s ↓ C → F′ are maps z : N → F′ over s.
2. Such a map makes the vertical cells invertible exactly when z_{n′} ≡ s(v)·z_n for all v : n → n′ in N.
3. The pullback of F′ to N has invertible transports, since s sends arrows to arrows that F′ inverts. By (DESC) at ≡ it comes from |N| ≃ ⊤. So it is the constant family F′_c, and the z of step 2 are the constant ones, that is, the points of F′_c. ∎

This is the form of the calculus of fractions in Cisinski's book *Higher Categories and Homotopical Algebra*, §7.2 ("Calculus of fractions"). As I remember it, the condition there is also that the colimit formula sends W to equivalences.

**The Ore conditions give the hypothesis, for 1-categories.** Let C be a 1-category, and take C[W⁻¹] as a 1-category too, so that only families of sets F′ occur. Suppose W contains identities and composites, and:
- (O1) for t : y → y′ in W and h : c′ → y′ there are v : c″ → c′ in W and k : c″ → y with t k ≡ h v;
- (O2) if t f ≡ t g for f, g : c′ → y and t in W, then f v ≡ g v for some v in W.

Then H_y may be taken to be the set of pairs (w : c′ → c in W, f : c′ → y), where (w, f) ~ (w v, f v) whenever w v is in W. By (O1) and (O2), two pairs are related iff they agree after one such step on each side. Let t : y → y′ be in W. The transport is (w, f) ↦ (w, t f).
- *Surjective.* Given (w, h) over y′, take v, k from (O1). Then (w, h) ~ (w v, h v) ≡ (w v, t k).
- *Injective.* If (w, t f) ~ (w₁, t f₁), pass to a common w₂ with t f v ≡ t f₁ v₁. By (O2) f v and f₁ v₁ agree after one more step. So (w, f) ~ (w₁, f₁).

A map of sets that is injective and surjective is an equivalence, with effective quotients (`descent-and-what-it-gives.md` §4.10). ∎ *Example:* for the derived category, C is the homotopy category of complexes and W the quasi-isomorphisms, and (O1), (O2) are the usual arguments with cones.

*Not covered:* that the same H computes the homs of C[W⁻¹] as an (∞,1)-category. This is true, and it needs that a filtered colimit of sets is a set.

*That H_y is the localisation of the fibre of s ↓ C at y* is fibrewise localisation, `universe-classifiers-higher.md` §3.2. Theorem 3 does not use it. A user who computes H_y does.

## 6. Coherent adjunctions

An adjunction, given as an equivalence L ↓ D ≃ C ↓ R over C × D, has all coherence, since it is one equivalence of families. The data (unit, counit, two triangle laws) give that equivalence. Two such data for the same L that give the same equivalence can still differ in the second triangle cell. So a user who wants "the" adjunction uses the equivalence, or the unit alone with the property that it is universal. With this the row has an answer, and the free adjunction is not needed.

## 7. To check

| Point | Why |
|---|---|
| Theorem 3, step 3 | that |N| ≃ ⊤ gives constancy |
| The condition in Cisinski §7.2, as §5 states it | from memory. The section is the right one, its text was not read |
| *Not done, and no row needs it:* Beck's theorem through split simplicial objects. The functor n ↦ L Tⁿ x on the simplex category has infinitely many coherences, and it has to come from a universal property | recorded here |
