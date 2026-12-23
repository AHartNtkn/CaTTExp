# The remaining wanted results: a derivation or a named obstruction for each

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level, **unchecked**. Input: (DESC-po) and (DESC-lax) in both variances and for arbitrary fibrations (H1 and H6 of `reviews/homs-of-glued-objects-check-2026-12-23.md`), (gen), (img), (eqv), and the finite telescope of a fibration (`descent-from-algebras.md` §1).*

## 0. Outcome

| Row of `wanted-results.md` §3 | Answer |
|---|---|
| Coproducts stable under pullback; a family over a colimit piece by piece | **Yes**: descent, and (U1) of `universality-new-kernel.md` |
| Quotients of sets are effective | **Yes, for every equivalence relation**: `homs-of-glued-objects.md` §3.10, checked. (DESC-trunc) is not needed |
| Families by recursion on ℕ | **Yes** when the step is positive, as for Aⁿ (§1). For other steps, such as E ↦ functions from E to Bool, **not derivable**, by a countermodel |
| A right adjoint from a universal arrow at each object | **Yes** (§3), given (F⁺) of §2 |
| An object is an n-category if its homs are (n−1)-categories | **Yes** (§4), given (F⁺) |
| The object of finite sets; BAut(F) for a set F | **Yes** (§5), with no truncation and no (J2) |
| BAut(F) for an n-type F, n ≥ 1 | **Obstruction named** (§6): coherent actions of the group of F, or (DESC-trunc) |
| The (∞,k)-core, k ≥ 2 | the object: **Yes**. That it is a sub-object: one lemma is missing (§7) |
| Yoneda; Kan extension | `yoneda-kan-and-quotients.md` |

**One change to a rule is proposed**, and no new rule. (F) is the entry of a cone with source W ×_G A over a groupoid G. In (F⁺) the base G is arbitrary and A → G is a fibration. (F) is the special case, since every map to a groupoid is a fibration.

## 1. Families by recursion on ℕ

Let A₀ be an object and S(X) a step built from X by the sources that an initial model allows, applied in each fibre over ℕ. Example: S(X) = A × X. It may depend on n.

    F := μ( X over ℕ;   z : A₀ → X over 0;   s : S(X) → X over succ )

> F over 0 is A₀, and F over n + 1 is S(F) over n. F is the only such family, up to equivalence.

*Proof.*
1. The structure map A₀ ⊔ S(F) → F is an equivalence, by the usual argument for initial models. Over ℕ, the left side lies over 0 and over succ.
2. ℕ ≃ ⊤ ⊔ ℕ by (0, succ). Coproducts are disjoint and stable, so pulling back along 0 and along succ gives the two claims.
3. If F′ has the same property, it is a model, so there is a map F → F′. The locus of the n at which it is an equivalence is an entry of the shape F over the groupoid ℕ. It contains 0 and is closed under successor, so it is ℕ. ∎

**The limit of this row.** If X stands in the step as the source of a function object, F is not an initial model. `full-subobjects.md` §6 gives a model without such families: ω-categories with fewer than ℶ_ω cells, and the step E ↦ (E → Bool). Descent, (gen) and (img) hold there too, since glued families, cores and images are not larger than their inputs. So a rule for these families would be a new assumption about size. No row of the list asks for one.

## 2. A map of families is an equivalence if it is one over the core

> **Theorem 1.** Let M, N be fibrations over P, both of the same variance, and m : M → N a map of fibrations. If m is an equivalence over Core(P), then m is an equivalence.

This is what "check it at each object" means for a family. P is any object.

**The shape it uses.**

> **(F⁺)** An entry of a cone over W may have the source W ×_P N, where k : W → P is an earlier entry and N → P is a fibration, of either variance.

- *Sound.* W ↦ W ×_P N preserves colimits of objects over P. In Cat_ω this is universality for a fibration, which `universality-new-kernel.md` (U1) also derives for pseudo pushouts.
- *The condition on N → P is needed.* For P = [2] and N = {0, 2} with the arrow 0 → 2, pulling back does not preserve [2] = [1] ⊔ [1]. This N → P is not a fibration.
- *Which rule it is.* It is one rule with (F). It does not say that maps over P in the lax sense are represented, only maps W ×_P N → C.

*Proof of the theorem.*
1. Let Y be the universal object with k : W → P and inverse data for m over it: s, s′ : W ×_P N → W ×_P M over W, and cells of type ≡ saying that s and s′ are inverses of m on the two sides. Y → P is monic, because inverse data on two sides is a property (`invertible-cells-by-coherence.md` §2.1).
2. *Y → P is fully faithful.* Let h : W ⊗ I → P have both its ends in Y. Pull M, N and m back along h. By (DESC-lax), a map of fibrations over W ⊗ I is a pair of maps m₀, m₁ over W with a cell h_N m₀ ≡ m₁ h_M. Here m₀ and m₁ are equivalences, so their inverses commute with h_M and h_N as well, and they glue to an inverse of m over W ⊗ I. So h lifts to Y. The lift is unique since Y → P is monic.
3. By hypothesis Core(P) → P lifts to Y. By (E′), that is (gen), Y → P is an equivalence. So m has inverse data over all of P. ∎

"m is a map of fibrations" is needed in step 2: without it the two inverses need not commute with transport.

> **Corollary 2 (full faithfulness can be tested on objects).** Let f : P → B be such that [I, P] → P² ×_{B²} [I, B] is an equivalence over Core(P)². Then f is fully faithful. If also Core(B) → B lifts to P, then f is an equivalence.

*Proof.* Both sides are cartesian over the source copy of P and cocartesian over the target copy, and the map preserves transport.
- Restrict the source to Core(P). Theorem 1 over the target copy gives an equivalence over Core(P) × P.
- Theorem 1 over the source copy gives it over P × P.
- The last sentence is (E′). ∎

This is the statement (E″) of `core-and-points-operations.md` §2A, which had no derivation there.

## 3. A right adjoint from a universal arrow at each object

I write the left adjoint. The right adjoint is the same with arrows reversed. *Example:* U : Mon → Set, and the free monoid on each set.

**Given:** U : D → C. Over Core(C), with ι : Core(C) → C: a map L₀ : Core(C) → D and an arrow η₀ : ι → U L₀. They are universal: composing with η₀ is an equivalence L₀ ↓ D → ι ↓ U over Core(C) × D.

> Then U has a left adjoint L : C → D, with L ι ≡ L₀ and unit restricting to η₀.

*Proof.*
1. Let K be the object of triples (c, d, f : c → U d) with pseudo squares as arrows. It is a limit, made with the function object for ×. Let g := (ι, L₀, η₀) : Core(C) → K, and P := Img(g). Write c, d, f for the three projections on P. The map g is monic, since its composite with the projection to C is ι. By (img), Core(P) ≃ Core(C).
2. *f is universal over all of P.* The map m : d ↓ D → c ↓ U, v ↦ U v ∘ f, goes between cartesian fibrations over P and preserves transport. Over Core(P) it is an equivalence, by hypothesis. By Theorem 1 it is one over P.
3. *c : P → C is fully faithful.* An arrow of P from p to p′ is a pair u : c → c′, v : d → d′ with U v ∘ f ≡ f′ ∘ u. For given p, p′ and u, the v with this cell are the fibre of m at f′ ∘ u, which is contractible by step 2. As maps: [I, P] → P² ×_{C²} [I, C] is a pullback of m.
4. Core(C) → C lifts to P by j : Core(C) → P. By (E′), c is an equivalence.
5. Put L := d ∘ c⁻¹ and η := f ∘ c⁻¹. Step 2 says that composing with η is an equivalence L ↓ D → C ↓ U over C × D. That is the adjunction. ∎

*In step 3* the square is given by a cell of type ≡ between two composites W ⊗ I → C, while K asks for a pseudo square. That the two agree is (C1′), which the rule set has.

## 4. An object is an n-category if its homs are (n−1)-categories

Let K → U be a map to a groupoid. Define, by recursion on the numeral n:
- K is `trunc (−2)` over U if K → U is an equivalence;
- K is `trunc n` over U if its homs [I, K]_U, taken over Core(K) ×_U Core(K), are `trunc (n − 1)` over that object.

> **Theorem 3.** If K is `trunc n` over U, n ≥ −1, then [Dⁿ⁺¹, K]_U → [∂Dⁿ⁺¹, K]_U is monic. In words: two parallel (n+1)-cells of K agree, with any parameters.

So the definition by homs over the core gives the usual one, and the wanted row holds with either.

*Proof.* Induction on n.
- *n = −1.* The homs over the cores are contractible. By Theorem 1 in each variable, as in Corollary 2, [I, K]_U ≃ K ×_U K. So any two objects with the same image in U are joined by exactly one arrow. The arrows back and forth are inverse, so by (eqv) [I, K]_U ≃ K, and K → U is monic.
- *n ≥ 0.* Let H := [I, K]_U over K ×_U K. An (n+1)-cell of K is an n-cell of H, and the same for boundaries. So the claim is about r : [Dⁿ, H] → [∂Dⁿ, H], with cotensors taken over K ×_U K. By induction r is monic over Core(K) ×_U Core(K). "Monic" says that the diagonal of r is an equivalence, and that is a map of fibrations in each variable. By Theorem 1 in each variable, r is monic. ∎

The converse holds too: restrict to the core. This closes the open filler statement of `core-and-points-operations.md` §2A.

## 5. Finite sets, and BAut(F) for a set F

Let F be a set and G := Iso(F, F). G is a set. The construction is that of `homs-of-glued-objects.md` §3.10, with "x is related to a" replaced by "an isomorphism from F to the fibre at x". It replaces `universe-classifiers.md` Theorem A, whose proof used descent along a truncation.

**The signature.** Sorts X over ℕ, and T and E over X with sets as fibres. Read T_n(x) as Iso(F, E_n(x)). For every n:
- j : ⊤ → X_n and i : X_n → X_{n+1};
- ρ : G → T_n and ε : F → E_n, both over j; i_T and i_E over i;
- operations t·h in T_n(x), for h in G, and t(a) in E_n(x), for a in F, both given on generators:
  ρ(k)·h ≡ ρ(k h), i_T(t)·h ≡ i_T(t·h), ρ(k)(a) ≡ ε(k a), i_T(t)(a) ≡ i_E(t(a));
- for t in T_n(x), a cell g_t : j ≡ i x in X_{n+1};
- over g_t: ρ(h) ≡ i_T(t·h) and ε(a) ≡ i_E(t(a)).

> **Claim, for every n.** (a) t·1 ≡ t, (t·h)·k ≡ t·(h k), and (t·h)(a) ≡ t(h a). (b) h ↦ t·h is an equivalence G → T_n(x), and a ↦ t(a) an equivalence F → E_n(x). (c) ρ : G → T_n(j) and ε : F → E_n(j) are equivalences.

*Proof by induction,* with the locus made in stages, as in the check of §3.10.
- *n = 0.* X₀ = ⊤, T₀ = G, E₀ = F.
- *n + 1.* X_{n+1} is X_n with a new point, glued along T_n. Glue a family over it by (DESC-po): T_n on X_n and G at the new point, with the equivalence h ↦ t·h of (b) at t. Likewise E_n and F, with a ↦ t(a). The two operations are defined on the pieces. They agree over the glue by (t·h)·k ≡ t·(h k) and (t·h)(a) ≡ t(h a). The fibres are sets, so no further coherence is asked. The result has the universal property of (T_{n+1}, E_{n+1}). (a), (b) and (c) hold on both pieces. ∎

**The classifier.** Let B be the sequential colimit of the X_n, with T and El glued from the T_n and E_n.
1. *(j ≡ y) ≃ T(y) over B.* B is a groupoid, by recursion into its core. T is the free family on ρ(1) over j: this is H4 of the check, with T_n in place of its T_n, ℕ in place of A × ℕ, and T_n → ℕ → T_{n+1}, t ↦ ρ(1). The cell over g_t at h = 1 says that this composite is i_T.
2. *T(y) ≃ Iso(F, El_y)* by t ↦ t(–). The locus of the y where this holds is monic over B and contains j, by (c). So each X_n maps to it, and so does B.
3. *El is univalent:* (y ≡ y′) → Iso(El_y, El_{y′}) is an equivalence. At y = j it is 1 with 2. The locus of the y where it holds is again all of B.
4. *B is connected:* the locus for any property that holds at j is all of B.

> **Theorem 4.** Let I be a groupoid. Maps I → B are the same as families E → I such that ‖Iso_I(F, E)‖₋₁ over I is I, by pullback of El.

*Proof.* Given E, let Cl → I be the object of pairs of y in B and an isomorphism E_i ≅ El_y. It is a limit with entries of shape F. By 3 it is monic over I. An isomorphism F ≅ E_i gives a point of Cl over i. So Iso_I(F, E) → Cl, and since Cl is monic, I ≃ ‖Iso_I(F, E)‖₋₁ → Cl. So Cl ≃ I, and I → B is its projection. It is unique because Cl → I is an equivalence. ∎

**Finite sets.** Everything above works over a groupoid of parameters K, for a family F → K with sets as fibres. Take K = ℕ and F = Fin, the family with n elements over n. The result is ∐ₙ BAut(Fin n). A map from I to it is a family over I with a map I → ℕ whose value is the number of elements. That number is determined by the family, since Fin n ≅ Fin m implies n = m, by induction. ∎

*What it uses:* (DESC-po), recursion, (F), and truncations as initial models. It uses no truncation of B, no (DESC-tr), and no estimate about joins (J2).

## 6. BAut(F) for a type F that is not a set

The construction of §5 fails at one place. The operation t·h must be associative to define T_{n+1}. For a set that is one equation. For a 1-type it is a cell, and that cell must satisfy the pentagon in T_{n+1} again. In general the signature needs a coherent action of G on T.

> **Obstruction.** An initial-model signature for "T is a family of n-types with a coherent action of G". For a fixed numeral n it should be finite, since the cells above level n + 2 hold by themselves. I have not written it for n = 1.

Two other ways, each with its own gap:
- *Finite joins.* For each numeral k, the stages A₀, …, A_k can be built one after the other, with T_k := Iso(F, E_k) by (F). No action is needed, and the researchers' proof of (J2) applies (`conjectures/answered/universe-free-deloopings-analysis-2026-12-22.md`). But only A_{n+2} truncated classifies, and E_{n+2} must be carried to the truncation. That is (DESC-trunc) of `yoneda-kan-and-quotients.md` §1: a family of n-types over C extends to ‖C‖_{n+1}.
- *All stages at once* need a recursion on ℕ whose step uses functions out of E_k. By §1 this is not an initial model. The countermodel there does not show that this case is impossible.

*Is it wanted?* The list has the row for n-types. Its examples, finite sets and structures on sets, are covered by §5. I propose no rule for the rest.

## 7. The (∞,k)-core

*The object.* Core_k(Y) is the limit with one entry |W|_k → Y, where |W|_k is W with inverses added for all cells above dimension k: the inversion clause of `core-and-points-operations.md` §2C, for the generic (k+1)-cell. It needs no descent. That Core_k(Y) has only invertible cells above dimension k is immediate, as for k = 1 there.

*What is missing for k ≥ 2.* That Core_k(Y) → Y is monic. For the core this used Lemma 0, "a cell is inverted in at most one way", at the generic arrow. The lemma it rests on, E⁺ of `invertible-cells-by-coherence.md` §4, is about two cells of type ≡ with the same arrow. It should apply with a (k+1)-cell in place of an arrow, since a cell of any level is an arrow of 𝒦(W ⊗ Dᵏ, Y) relative to its boundary. I have not written out the part "relative to its boundary".

## 8. To check, and owners

| Item | Owner |
|---|---|
| (F⁺): soundness, and its wording with the condition on sources of `core-and-points-operations.md` §2C | reader requested from the coordinator |
| Theorem 1, step 2, and Corollary 2 | the same |
| §3, step 3; §4, the case n = −1 | the same |
| §5: the induction, and that the signature is legal | the same |
| §7: Lemma 0 for higher cells | this thread, next |
| §6: the signature for n = 1 | this thread, after §7 |
