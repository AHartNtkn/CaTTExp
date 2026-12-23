# The object of a family's fibres and the functors between them

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level, **checked** (`reviews/directed-classifier-check-2026-12-23.md`), with its points R1, P1, P2 written in. This is the directed form of `wanted-rows-derivations.md` §5. (DESC) is the rule of `descent-and-what-it-gives.md` §1, at → and at ≡. (F⁺), Theorem 1 and Corollary 2 are in `wanted-rows-derivations.md` §2.*

## 0. Outcome

Let K be a groupoid and F → K any family of ω-categories. There is an object B with a map j : K → B and a fibration El → B such that

1. El over j(k) is F_k;
2. Hom_B(j k, y) ≃ Fun(F_k, El_y), so **Hom_B(j k, j k′) ≃ Fun(F_k, F_k′)**: functors, natural transformations and higher ones;
3. every object of B is merely equivalent to some j(k);
4. **maps I → B are the fibrations E → I each of whose fibres is merely equivalent to some F_k**, for every object I.

*Example.* K = ℕ and F = Fin: B is the category of finite sets. With F the family of the ordinals [n], B is the simplex category without a list of its relations. No universe is used: B is made from the given family only.

**What stops a stronger version.** Fun is the function object for ×, so natural transformations are pseudo. With lax transformations there is no such object. For lax α : f ⇒ f′ and β : g ⇒ g′, the two composites of α and β differ by a cell that need not be invertible, while inside an object of the kernel interchange holds. So this is a fact about ω-categories, and not a missing rule.

## 1. The construction

*The idea.* In the groupoid version each stage adds a new point and joins it by cells of type ≡ to every x for which an isomorphism F ≅ E(x) is known. Here each stage adds a new copy of K, and an **arrow** from k to x for every functor F_k → E(x). At the end the new copies of K are identified with the old ones.

**The signature.** Write Hom_F → K × K for the family of the Fun(F_k, F_k′), a limit with entries of shape F. Sorts X over ℕ, E over X, and T over K × X. Read T_n(k, x) as Fun(F_k, E_n(x)). For every n:
- transport data that makes E_n → X_n and T_n → K × X_n fibrations: α, its unit cell, and inverse data for α·ρ. All of these have a sort, or a limit of sorts, as target;
- j : K → X_n and i : X_n → X_{n+1};
- ε : F → E_n and ρ : Hom_F → T_n over j; i_E and i_T over i, preserving transport;
- evaluation t(a) in E_n(x), preserving transport, with ρ(h)(a) ≡ ε(h a) and i_T(t)(a) ≡ i_E(t(a));
- **an arrow g_t : j(k) → i(x) in X_{n+1}** for t in T_n(k, x). As an entry, g is a cell of type → between the maps j ∘ pr and i ∘ pr from T_n to X_{n+1}, with T_n on the left of ⊗. So it has a 2-cell at every arrow of T_n;
- **the law** g_{u·t} ≡ i(u) ∘ g_t for an arrow u of X_n: inverse data, two one-sided inverses, for the 2-cell that g already has at the lift t → u·t. A separate cell of type ≡ beside it would leave an extra loop;
- τ_{t,a} : g_t·ε(a) ≡ i_E(t(a)), where g_t·– is transport;
- for t in T_n(k′, x), t′ in T_n(k, x), h in Fun(F_k, F_k′) and w : t′(–) ≡ t(h –), a cell σ : g_t·ρ(h) ≡ i_T(t′);
- the relation χ between σ, τ and w, as in the groupoid version.

A vertical cell t ⇒ t′ of T_n gives a 2-cell g_t ⇒ g_t′, by naturality of g. So the homs of X_{n+1} have the higher cells they should.

> **Claim, for every n.** T_n(k, x) → Fun(F_k, E_n(x)), t ↦ t(–), is an equivalence over K × X_n.

*Proof by induction.* Stages are computed by Lemma S of `descent-and-what-it-gives.md` §3.1. Steps 3 to 5 are read together, as one universal property of the stage.
- *n = 0.* X₀ = K, E₀ = F, T₀ = Hom_F.
- *n + 1.*
  1. X_{n+1} is glued from X_n and K along the arrows g. The law for g says that g is pseudo at the lifts in T_n. So X_{n+1} is the lax pushout of K ← T_n → X_n with those 2-cells inverted.
  2. *Fibrations over X_{n+1}.* By (DESC) at → one over the lax pushout is a pair (P over K, Q over X_n) with an arbitrary map m : T_n ×_K P → Q over X_n. Inverting the 2-cells is a gluing at ≡. It asks that m preserve the transport of T_n and Q. (H5 of the check of the homs note does this step for a 2-cell.)
  3. E_{n+1} is (F, E_n) with m = evaluation. The entries ε, i_E, τ say this.
  4. T_{n+1}(k, –) is (Fun(F_k, F_–), T_n(k, –)) with m(t, h) the t′ such that t′(–) ≡ t(h –). It exists by the claim at n, and (t, h) and (t, t′, h, w) are the same data. So the entries ρ, i_T, σ say this, and χ gives evaluation on it.
  5. The map T_{n+1} → Fun(F_k, E_{n+1}) is a map of fibrations over X_{n+1}. It is an equivalence on both pieces, so it is one, since the inverses glue. ∎

**The object B.** Let X_∞ be the sequential colimit, with T_∞ and E_∞. Put e_n := g_{ρ(1_k)} : j_{n+1}(k) → i j_n(k), the arrow of the identity functor. Let B be the localisation of X_∞ at all the e_n. Transport along e_n is the identity F_k → F_k on E, and composition with it on T. So both families have invertible transport along e_n, and by (DESC) at ≡ they come from families El and T over B.

## 2. The homs of B

> **Theorem 1.** Hom_B(j k, y) ≃ T(k, y) ≃ Fun(F_k, El_y).

*Proof.* The second part is the Claim. For the first, by the encode–decode lemma, T has to be the free fibration on ρ(1) over j. Let F′ be a fibration over B. By descent a map of fibrations T → F′ is a family of maps f_n : T_n → F′ over X_n, compatible with i_T.
1. *f is determined by its values z_n := f_n(ρ(1)).* The cell σ at h = 1 gives i_T(t) ≡ g_t·ρ(1). So f_n(t) ≡ f_{n+1}(i_T t) ≡ g_t·z_{n+1}.
2. *The z_n are determined by z₀.* By 1 at t = ρ(1), z_n ≡ e_n·z_{n+1}, and e_n is invertible in B.
3. *Every z₀ occurs.* Define z_{n+1} by z_n ≡ e_n·z_{n+1}, and f_n(t) := g_t·z_{n+1}.
   - It preserves transport, by the law for g.
   - It is compatible: f_{n+1}(i_T t) = g_{i_T t}·z_{n+2}. Now i_T t ≡ g_t·ρ(1), so the law for g gives g_{i_T t} ≡ i(g_t) ∘ e_{n+1}. Hence f_{n+1}(i_T t) ≡ g_t·e_{n+1}·z_{n+2} ≡ g_t·z_{n+1} = f_n(t).
   - f_n(ρ(1)) = e_n·z_{n+1} ≡ z_n.
4. The same with cells in place of maps gives uniqueness. So maps T → F′ are maps K → F′ over j. ∎

*Objects of B.* Let G ⊂ Core(B) be the part of the y that are merely equivalent to some j(k). The full image of G in B contains every j_n(k), and all arrows between its objects. So each X_n maps to it, and so does B. By (img), G = Core(B).

*Homs between any two objects.* Hom_B(y, y′) → Fun(El_y, El_y′), by transport, is an equivalence for y, y′ in Core(B): the pairs for which it holds are a locus that contains y = j(k), and every y is merely one of these.

## 3. What B classifies

> **Theorem 2.** For every object I, pullback of El gives an equivalence between maps I → B and fibrations E → I such that each fibre over Core(I) is merely equivalent to some F_k.

*Proof.* Given E, let Cl be the universal object of triples: u in I, y in B, and an equivalence E_u ≅ El_y. Its entries are maps W ×_I E → W ×_B El and back over W, preserving transport, so they are of shape (F⁺). Let c : Cl → I be the projection.
1. *c is fully faithful over the core.* An arrow of Cl over v : u → u′ is an arrow y → y′ whose transport is v's transport E_u → E_u′, read through the two equivalences. By §2, Hom_B(y, y′) ≃ Fun(El_y, El_y′), so there is exactly one. By Corollary 2, c is fully faithful.
2. *c hits every object.* Being fully faithful, c is monic. Over Core(I) the fibre is merely equivalent to some F_k = El_{j k}. So Core(I) → I lifts to Cl.
3. By (E′), c is an equivalence. The other projection gives I → B, and the equivalence E ≅ pullback of El. ∎

*Corollaries.*
- **BAut.** For groupoids F_k, Core(B) classifies families over groupoids. For one F it is BAut(F) of `wanted-rows-derivations.md` §5. That section is still the shorter way to it.
- **Diagrams of small things.** The function object Fun(C, B) has as its objects the fibrations over C with fibres in the family. With F := the family of the homs of C, all representables of C are among them. So a user has "functors from C to small sets" for any given small family of sets, which is what presheaf arguments over a small base use.
- **Closure.** If the family F is closed under an operation, such as ×, up to a given equivalence, then B has that operation, by Theorem 2 applied to the glued family over B × B.

## 4. Points settled by the check

- *Fun(F_k, E) → X is a fibration.* The transport is (a, (φ, u)) ↦ α(φ(a), u), curried. Its source is a product F_k × (…), so the lifts are pseudo-natural along F_k by construction.
- *The equivalences in Cl* are given by two one-sided inverses, so that being an equivalence is a property.
- *Lax transformations.* Their composition is a functor out of the Gray tensor of the homs, and not out of the product. So no object of the kernel has them as its homs.
- *No universe.* F is fixed before B is built, and B classifies only families whose fibres are among the F_k.
