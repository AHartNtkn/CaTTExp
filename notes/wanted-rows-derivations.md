# The remaining wanted results: a derivation or a named obstruction for each

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level, **unchecked**. Input: the one descent rule (DESC) of `descent-and-what-it-gives.md` §1, called (DESC-po) at ≡ and (DESC-lax) at → below, (gen), (img), (eqv), and the finite telescope of a fibration (`descent-from-algebras.md` §1).*

> **Checked:** §§1–4 and 7 in `reviews/wanted-rows-derivations-check-2026-12-23.md`, §5 in `reviews/baut-classifier-check-2026-12-23.md`. The points of both are written in.

## 0. Outcome

| Row of `wanted-results.md` §3 | Answer |
|---|---|
| Coproducts stable under pullback; a family over a colimit piece by piece | **Yes**: `descent-and-what-it-gives.md` §§1, 4.11 and 5 |
| Quotients of sets are effective | **Yes, for every equivalence relation**: `descent-and-what-it-gives.md` §4.10, checked. (DESC-trunc) is not needed |
| Families by recursion on ℕ | **Yes** when the step is positive, as for Aⁿ (§1). For other steps, such as E ↦ functions from E to Bool, **not derivable**, by a countermodel |
| A right adjoint from a universal arrow at each object | **Yes** (§3), given (F⁺) of §2 |
| An object is an n-category if its homs are (n−1)-categories | **Yes** (§4), given (F⁺) |
| The object of finite sets; BAut(F) for **every** groupoid F | **Yes** (§5), with no truncation, no coherence of actions and no (J2) |
| The (∞,k)-core, k ≥ 2 | **Yes**, for every k (§7) |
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

> *2026-12-23: a shorter proof, without descent at →, is `equivalences-without-directed-descent.md` §2 (unread). It gives Corollary 2 as well.*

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
1. Let K be the object of triples (c, d, f : c → U d) with pseudo squares as arrows. It is a limit, made with the function object for ×. Let g := (ι, L₀, η₀) : Core(C) → K, and P := Img(g). Write c, d, f for the three projections on P. The map g is monic: a cell g a ≡ g b is u : a ≡ b, v : L₀ a ≡ L₀ b and a cell joining U v ∘ η₀ a to η₀ b ∘ u. Contract u. By universality of η₀ the pairs (v, cell) form a contractible object. So Core(C) → Core(K) is monic too, and by (img), Core(P) ≃ Core(C).
2. *f is universal over all of P.* The map m : d ↓ D → c ↓ U, v ↦ U v ∘ f, goes between cartesian fibrations over P and preserves transport. Over Core(P) it is an equivalence, by hypothesis. By Theorem 1 it is one over P.
3. *c : P → C is fully faithful.* By Corollary 2 it is enough to see this over Core(P)². There W is a groupoid, so W ⊗ I = W × I, and by Theorem 1 of `product-comparison.md` at I (not (C1′)) a pseudo square over W is two arrows W ⊗ I → C joined by a cell of type ≡. So an arrow of P from p to p′ is a pair u : c → c′, v : d → d′ with U v ∘ f ≡ f′ ∘ u. Given u, the pairs (v, cell) are the fibre of the hypothesis at f′ ∘ u, which is contractible.
4. Core(C) → C lifts to P by j : Core(C) → P. By Corollary 2, c is an equivalence.
5. Put L := d ∘ c⁻¹ and η := f ∘ c⁻¹. Step 2 says that composing with η is an equivalence L ↓ D → C ↓ U over C × D. That is the adjunction. ∎

## 4. An object is an n-category if its homs are (n−1)-categories

Let K → U be a map to a groupoid. Define, by recursion on the numeral n:
- K is `trunc (−2)` over U if K → U is an equivalence, and `trunc (−1)` if it is monic;
- K is `trunc 0` over U, a family of sets, if K → [∂D², K]_U, x ↦ (1_x, 1_x), is an equivalence;
- for n ≥ 1, K is `trunc n` over U if its homs [I, K]_U, taken over Core(K) ×_U Core(K), are `trunc (n − 1)` over that object.

*Why the recursion starts at sets.* An earlier version went from −1 to 0 by homs too. That gives posets and not sets: the homs of the walking arrow are ⊤ or ∅. (Found in the check, §5.)

> **Theorem 3.** For n ≥ 0, K is `trunc n` over U if and only if [Dⁿ, K]_U → [∂Dⁿ⁺², K]_U, f ↦ (1_f, 1_f), is an equivalence.

The right side is the usual definition, with any parameters: every cell above dimension n is an identity, and parallel (n+1)-cells agree.

*Proof.* Induction on n; n = 0 is the definition. For n ≥ 1 let H := [I, K]_U over K ×_U K.
1. A k-cell of H is a (k+1)-cell of K, and the same for boundaries. So the map dₙ of the theorem for K is dₙ₋₁ for H, with cotensors over K ×_U K.
2. Both sides are fibrations in each variable, and dₙ₋₁ preserves transport: transport in a cotensor is taken pointwise, and dₙ₋₁ is restriction along a map of shapes.
3. By induction over the groupoid Core(K) ×_U Core(K), the homs there are `trunc (n − 1)` iff dₙ₋₁ is an equivalence there.
4. By Theorem 1, once in each variable as in Corollary 2, this holds iff dₙ₋₁ is an equivalence over K ×_U K. ∎

## 5. Finite sets, and BAut(F) for every groupoid F

Let F be a groupoid of any truncation level, and G := Iso(F, F). The construction is that of `descent-and-what-it-gives.md` §4.10, with "x is related to a" replaced by "an isomorphism from F to the fibre at x". It is the join construction, with the classifier and its family built together as one initial model.

*An earlier version* had an operation t·h, for the action of G, in the signature. That needs coherence cells up to the level of F, and it stopped at 1-types. The operation is not needed: the condition "t′ is t ∘ h" can be a parameter of the relation, stated through the family E.

**The signature.** Sorts X over ℕ, and T and E over X. Read T_n(x) as Iso(F, E_n(x)). For every n:
- j : ⊤ → X_n and i : X_n → X_{n+1};
- ε : F → E_n over j, and i_E : E_n → E_{n+1} over i;
- ρ : G → T_n over j, and i_T : T_n → T_{n+1} over i;
- evaluation: t(a) in E_n(x), for t in T_n(x) and a in F, with ρ(h)(a) ≡ ε(h a) and i_T(t)(a) ≡ i_E(t(a));
- for t in T_n(x), a cell g_t : j ≡ i x in X_{n+1}, and over it τ_{t,a} : ε(a) ≡ i_E(t(a));
- for t, t′ in T_n(x), h in G and **w : t′(–) ≡ t(h –)**, a cell σ : ρ(h) ≡ i_T(t′) over g_t;
- a relation χ : evaluating σ at a gives τ_{t, h a} followed by w_a, up to the two laws of evaluation.

The sources are limits of the sorts. The cell w is a cell between maps F → E_n(x), with F fixed, so its object is a cotensor of the sort E. So the signature is of the ordinary kind.

> **Claim, for every n.** For t in T_n(x) the map t(–) : F → E_n(x) is an equivalence, and T_n(x) → Iso(F, E_n(x)), t ↦ t(–), is an equivalence.

*Proof by induction.* The claim says that maps of total objects over ℕ are equivalences, so it is a locus in ℕ, with no quantifier. The locus is made in two stages, one for each part. "From recursion alone" is Lemma S of `descent-and-what-it-gives.md` §3.1: a stage is the initial model of its own entries. Evaluation has its source at its own stage, so steps 2, 4 and 5 are read together, as one universal property of (X′, T′, E′, ev′).
- *n = 0.* X₀ = ⊤, E₀ = F, T₀ = G.
- *n + 1.*
  1. From recursion alone, X_{n+1} is X_n with a new point, glued along T_n by g.
  2. Glue E′ over X_{n+1} from E_n on X_n and F at the new point, along the equivalence t(–) at t. A map out of E′ is (i_E, ε) with τ. So E_{n+1} ≃ E′.
  3. Glue T′ from T_n on X_n and G at the new point. At t the glue G → T_n(x) sends h to the t′ with t′(–) ≡ t(h –). It exists and is an equivalence by the claim at n.
  4. A map out of T′ is a pair (i_T, ρ) with a cell for each (t, h). By the claim at n, (t, h) and (t, t′, h, w) are the same data. So the cell is σ, and T_{n+1} ≃ T′.
  5. Evaluation on T_{n+1} is a map out of T′ × F. It is given by its values on ρ and i_T and its cell over σ. That cell is χ. Nothing more is asked, whatever the level of F.
  6. The claim at n + 1 holds on X_n by the claim at n, and at the new point since T and E are G and F there. The points of X_{n+1} where it holds are a locus, monic over X_{n+1}, that contains both pieces. So it is everything. ∎

**The classifier.** Let B be the sequential colimit of the X_n, with T and El glued from the T_n and E_n.
1. *B is a groupoid,* by recursion into its core.
2. *T(y) ≃ Iso(F, El_y),* since it holds on each X_n.
3. *(j ≡ y) ≃ T(y) over B.* By descent, a map T → F′ over B is a map out of coeq(1, i_T) on ⊔ T_n. The cell σ at t′ = t, h = 1, w = refl says that i_T is the composite T_n → ⊤ → T_{n+1}, t ↦ ρ(1). As in §4.10 of `descent-and-what-it-gives.md`, the coequaliser is that of 1 and succ on ℕ, which is ⊤. So T is the free family on ρ(1) over j. Lemma 1 there gives the claim.
4. *B is connected:* the locus ‖j ≡ y‖₋₁ of y in B contains j and is monic, so each X_n maps to it, and it is all of B.
5. *El is univalent:* (y ≡ y′) → Iso(El_y, El_{y′}) is an equivalence. At y = j it is 3 with 2, and by 4 it holds for all y.

> **Theorem 4.** Let I be a groupoid. Maps I → B are the same as families E → I such that ‖Iso_I(F, E)‖₋₁ over I is I, by pullback of El.

*Proof.* This is Theorem A′ of `universe-classifiers-higher.md`. Given E, let Cl → I be the object of pairs of y in B and an isomorphism E_i ≅ El_y. Its entries are maps W ×_I E → W ×_B El over W and back. The sources are of shape (F) and the target is a pullback, so no function object between two varying fibres is needed beforehand. By 5 it is monic over I. An isomorphism F ≅ E_i gives a point of Cl over i. So Iso_I(F, E) → Cl, and since Cl is monic, I ≃ ‖Iso_I(F, E)‖₋₁ → Cl. So Cl ≃ I, and I → B is its projection. It is unique because Cl → I is an equivalence. ∎

**Finite sets.** Everything above works over a groupoid of parameters K, for a family F → K of groupoids. Take K = ℕ and F = Fin, the family with n elements over n. The result is ∐ₙ BAut(Fin n). A map from I to it is a family over I with a map I → ℕ whose value is the number of elements. That number is determined by the family, since Fin n ≅ Fin m implies n = m, by induction. ∎

*What it uses:* (DESC-po), recursion, (F), and the propositional truncation in the statement.

*Why this does not contradict §1.* The recursion E ↦ (E → Bool) has a step that uses functions **out of** E. Here Iso(F, E_n) is only the *result* of the Claim. The signature has functions F → E_n into the sort, which are allowed.

## 6. Descent along a truncation

(DESC-trunc) of `yoneda-kan-and-quotients.md` §1 was wanted for effective quotients and for BAut(F). Neither uses it now. I know of no other row that does. *2026-12-23:* coverings of a general groupoid use it, and it is a theorem: `wanted-rows-second-batch.md` §5.1.

## 7. The (∞,k)-core

*The object.* Core_k(Y) is the limit with one entry |W|_k → Y, where |W|_k is W with every cell of dimension k + 1 made of type ≡: the inversion clause of `core-and-points-operations.md` §2C for the generic (k+1)-cell. It needs no descent. That it has only invertible cells above dimension k is immediate, as for k = 0 there (the groupoid core).

*It is a sub-object of Y.* The proof is item 5 of `core-and-points-operations.md` §2C. It needs one lemma in place of "the constant map Y → [I, Y] is monic":

> **Lemma 0ₖ.** The map [Dᵏ, Y] → [Dᵏ⁺¹, Y] that sends a cell to its identity is monic.

*Proof.* Let a, b : W → [Dᵏ, Y].
1. A cell of type ≡ between 1_a and 1_b is a family of cells of type ≡ on the boundary of Dᵏ, two cells c₀, c₁ : a ≡ b over it, and a filler |c₀| ≡ |c₁| up to units.
2. The boundary of b is made of variables, since b is a generic k-cell. So the family on the boundary can be contracted, from the lowest dimension up. After that a and b have the same boundary, and c₀, c₁ : a ≡_B b for a cell type B.
3. Lemma E⁺ of `invertible-cells-by-coherence.md` §4 is stated for every cell type B, since (coh) and (eqv) are. So (c₁, filler) is joined to (c₀, refl).
4. What is left is one cell a ≡ b. ∎

Then the equaliser E of two extensions |W|_k → Y has [Dᵏ, E] → [Dᵏ⁺¹, E] an equivalence, as in item 5 there. So E is a model, the two extensions agree, and Core_k(Y) → Y is monic. ∎
