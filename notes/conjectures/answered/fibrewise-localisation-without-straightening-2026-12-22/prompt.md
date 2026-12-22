# Fibrewise localisation of cocartesian fibrations of (∞,∞)-categories without straightening

## Setting and definitions

Work in the (∞,1)-category ∞Cat of (∞,∞)-categories (flagged or not, as you prefer; say which), with the lax Gray tensor ⊗ and its oriented enrichment. Dⁿ is the walking n-cell. "Pseudo finite colimits" means colimits in the (∞,1)-category ∞Cat indexed by finite (∞,1)-categories, as opposed to lax or oriented colimits.

**Fibrations** (Gepner–Heine, *Fibrations in oriented category theory*, arXiv:2607.18418, §3.2). For φ : C → D write φ_{X,Y} : Mor_C(X,Y) → Mor_D(φX,φY).
- A 1-morphism f : X → Y of C is *φ-cocartesian* if, for every Z ∈ C, the square formed by Mor_C(Y,Z) → Mor_C(X,Z) over Mor_D(φY,φZ) → Mor_D(φX,φZ) is a pullback.
- For n ≥ 2, an n-morphism α is *φ-cocartesian* if, for every pair of 1-morphisms X → α(0), α(1) → Y of C (identities included), the whiskered (n−1)-morphism of Mor_C(X,Y) is φ_{X,Y}-cocartesian (Def. 3.2.2). So the recursion also whiskers by higher cells inside the hom-objects.
- φ is an *anticocartesian fibration* if, for every k ≥ 1, every square (D^{k−1} → C, D^k → D), with the source inclusion on the left, has a filler by a φ-cocartesian k-morphism (Def. 3.2.6).
- φ is a *cocartesian fibration* if φ^{co} is anticocartesian, and a *cartesian fibration* if φ^{op} is anticocartesian (Def. 3.2.9). Here co is defined so that Mor_{C^co}(X,Y) = Mor_C(X,Y)^{op} (Def. 2.2.11).

*Inductive form* (Prop. 3.2.12, applied to φ^{co}). φ is a cocartesian fibration iff the following three conditions hold.
- (a) φ is a 1-cocartesian fibration. Equivalently (Cor. 3.2.11), Fun(D¹,C) → C ×_{Fun({0},D)} Fun(D¹,D) has a fully faithful left adjoint whose colocal objects are the φ-cocartesian 1-morphisms.
- (b) Every φ_{X,Y} is a **cartesian** fibration. Its hom maps are in turn cocartesian fibrations, and so on, alternating.
- (c) For all X′ → X and Y → Y′, the functor Mor_C(X,Y) → Mor_C(X′,Y′) sends φ_{X,Y}-cartesian morphisms to φ_{X′,Y′}-cartesian ones.

The *distinguished cells* of a cocartesian fibration φ are its φ^{co}-cocartesian cells.

**Fibrewise localisation.** Let q : G → C be a cocartesian fibration. Let W be a class of 1-morphisms of G, each lying over an identity of C (i.e. lying in a fibre), and stable under cocartesian transport: for w : x → x′ in W over c and f : c → c′, f_!w ∈ W. Let L := G[W⁻¹] be the pushout G ⊔_{W×D¹} W, where W is the space of morphisms in W and W × D¹ → G is evaluation. Let q_L : L → C be the induced map.

(Optional generalisation: W also contains n-cells that lie over identity cells and are stable under whiskering by cells of G and under the transports of the hom fibrations. L then also inverts the top cell along ∐_n W_n × Dⁿ → W_n × Dⁿ⁻¹.)

**Known.**
- For (∞,1)-categories, q_L is a cocartesian fibration, G → L preserves cocartesian morphisms, and L_c ≃ G_c[W_c⁻¹] (Hinich, *Dwyer–Kan localization revisited*, arXiv:1311.4128, Prop. 2.1.4). Hinich states this more generally, for a marked base. The proof uses the cocartesian model structure and straightening.
- For (∞,∞)-categories the same is expected to follow by straightening (Gepner–Heine, arXiv:2607.18418): compare G[W⁻¹] with the unstraightening of c ↦ G_c[W_c⁻¹], as in Hinich's proof. We know of no reference that states it. Gepner–Heine, arXiv:2608.02592, Thm. 1.8.5, identify lax colimits with Grothendieck constructions localised at the cocartesian lifts of *base* cells, which is a different localisation.
- Clause (a) for q_L follows by the 1-categorical argument in Chevalley form. The inclusion G → q ↓ C, x ↦ (x, 1), has a left adjoint over C. This adjunction descends along the localisation by its universal property, provided that localisation commutes with forming the comma q ↓ C = G ×_C Fun(D¹, C), i.e. with pullback along the domain projection ev₀ : Fun(D¹, C) → C.
  - For (∞,1)-categories, ev₀ is a cartesian fibration.
  - For (∞,∞)-categories, ev₀ is only a 1-cartesian fibration: its hom maps are base changes of precomposition functors and need not be fibrations.

## Tools

The proof asked for in Question 1 may use only the following.
- Finite limits; lax, oplax, marked and pseudo cotensors by finite computads; commas.
- Finite pushouts, and descent for cocartesian fibrations along pseudo finite colimits, in two parts:
  - pullback along a cocartesian fibration preserves pseudo finite colimits (cocartesian fibrations are exponentiable, Gepner–Heine, arXiv:2608.02592, Thm. 1.8.11);
  - cocartesian fibrations over the pieces of a pseudo finite colimit, with gluing equivalences that are maps of cocartesian fibrations, glue uniquely to a cocartesian fibration over the colimit.
- The Gray tensor ⊗ with its closed structure, and the cartesian product, which is ⊗ with its mixed cells inverted.
- Free cocartesian fibrations. For any A → C, the oriented comma Env(A) := Fun^{oplax}(D¹, C) ×_{Fun^{oplax}({0},C)} A → Fun^{oplax}({1}, C) ≃ C is a cocartesian fibration. Restriction along A → Env(A) gives an equivalence Fun^{cocart}_C(Env(A), F) ≃ Fun_C(A, F) for every cocartesian F → C (Gepner–Heine, arXiv:2607.18418, Def. 4.5.1, Thm. 4.5.6). With the pseudo cotensor Fun(D¹, C) in place of the oplax one, this fails above dimension 1.

The involutions (−)^{op} and (−)^{co} of ∞Cat are **not** available.

## Questions

1. **(Main.)** Prove, using **no straightening or unstraightening** and only the tools listed above, that q_L : G[W⁻¹] → C is a cocartesian fibration in the full Gepner–Heine sense, that L_c ≃ G_c[W_c⁻¹], and that G → L preserves distinguished cells of every dimension.
   - Address clauses (b) and (c) for q_L explicitly: every hom map of L over C is a fibration of the right variance, recursively, and whiskering preserves distinguished cells. These are the steps that do not follow from the 1-categorical Chevalley form.
   - If your proof uses that localisation commutes with pullback along ev₀ : Fun(D¹, C) → C, note that ev₀ is only 1-cartesian, so the descent clause does not apply to it directly. Say whether that commutation follows from the listed tools, or whether the argument can instead use the oriented comma Env(G) of the free-fibration clause, to which descent does apply.
   - More generally: without the involutions, does pullback along a cartesian fibration preserve pseudo finite colimits, using only the listed facts about cocartesian ones?

2. If such a proof is impossible with exactly these tools, show it, for example by a model of the listed facts in which clause (b) or (c) fails for some fibrewise localisation. Then state the weakest additional finitary principle of the same kind that makes the proof go through, and prove that it suffices. Examples of that kind are a descent clause, or the commutation of localisation with one specific pullback or cotensor.

3. Fallback, only if Question 1 resists both a proof and a counterexample: the cases where C is an (∞,2)-category, or where every morphism object of C is an (∞,1)-category.
