# How does lax restriction make internal sequential colimits exact for the low cores?

## Background

**Ambient.** Coinductively complete (∞,ω)-categories (Loubaton; Gepner–Heine, *Oriented category theory*, arXiv:2510.10504) with the lax Gray tensor ⊗.
- Dⁿ is the n-globe, σ_n : Dⁿ → Dⁿ⁻¹ the collapse of its top cell, I = D¹, and ⊤ the terminal object.
- An object X is *groupoidal* when the constant map X → [I, X] is an equivalence, where [I, –] is right adjoint to – ⊗ I.

**Cells of level k.** A *cell of W at level k* is a map X ⊗ Dᵏ → W with X groupoidal, so that X ⊗ Dᵏ ≃ X × Dᵏ. The cell is *invertible* when it factors through the localisation of X ⊗ Dᵏ at the top cells x ⊗ Dᵏ.

**Cells between maps.** For an arbitrary object W, a cell of level k ≥ 1 between maps W → Z is a map W ⊗ Dᵏ → Z. It is *invertible* when it factors through W ⊗ σ_k. This asks more than invertibility at the points of W: in the ambient it says that the component of the cell at every cell of W, of every dimension, is invertible. For cells over a base, the factorisation is over the base. For groupoidal W this is the definition above. "Invertible" has this meaning throughout.

**Cores.** A *wide sub-object* of Y is a mono into Y through which every point of Y factors. For a set S of levels, the *S-core* Y_S → Y is the wide sub-object whose cells are those cells c of Y such that c and all its iterated faces are invertible at every level in S. It is characterised by the **lifting rule**: a map h : W → Y factors through Y_S, essentially uniquely, exactly when h sends every cell of W at a level in S to an invertible cell. A map that sends every cell at a level in S to an invertible cell *passes* the S-test. Two families matter most:
- the *k-core* for k ≥ 2, S = {k, k+1, …}, the coreflection into (∞, k−1)-categories;
- the *p-low core* for p ≥ 2, S = {1, …, p−1}. With d = p − 1, its test is the *low test of cut d*.

**The language.** Constructions are finite terms in object variables. Universal properties are witnessed by maps and invertible higher cells, never by strict equations, and every construction is stable under substitution. The formers are:
1. *Limits* of finite diagrams, with a lax or pseudo cone cell chosen for each cell of the diagram. These include:
   - lax cotensors [K, –], where maps X → [K, Z] are maps X ⊗ K → Z;
   - pseudo cotensors [K, –]^♮, where maps X → [K, Z]^♮ are maps X × K → Z;
   - the comparison j : [K, Z]^♮ → [K, Z].
2. *Colimits* of finite diagrams, lax or pseudo per cell. Suspension ΣA collapses the two ends of A ⊗ I separately to poles s and t.
3. *Gray-closed and cartesian structure:* ⊗, both residuals, ×, and cartesian exponentials. The product is the localisation of ⊗ at the mixed cells u ⊗ v of cells u and v of positive level, which have groupoidal parameters as above. This is an assumption, stated here openly. For every W, a map W ⊗ I → Z factors through W × I as soon as it inverts the mixed cells of the groupoid-parametrised globes of W. Mixed cells over non-groupoidal parameters need not be tested. For groupoidal G and every W, G ⊗ W ≃ G × W. The Gray tensor of globes has its standard presentation. In particular I ⊗ I is the pseudo pushout that attaches D² to the boundary square of its four edges along ∂D², and the principal mixed cell of Dⁿ ⊗ I is a map Dⁿ⁺¹ → Dⁿ ⊗ I. The connections min, max : I × I → I exist.
4. *Full sub-objects on points:* for a cell or object c(x) depending on a generic point x of L, tested at groupoid-parametrised generic points X → L (X groupoidal), not only at global points ⊤ → L, the full sub-object of L on the points where c(x) is invertible, k-groupoidal (every cell at a level above k is invertible) or n-truncated for some n ≥ −2, or a conjunction of these. (For n ≥ −1, an object is n-truncated when every cell at a level above max(n, 0) is invertible and any two parallel cells of level n + 1 are joined by an invertible cell. Here (−2)-truncated means that the map to the parameter is an equivalence, and a map is invertible when it is (−2)-truncated as an object over its target.) At x : X → L, an object c(x) is an object over X, and the predicate is tested fibrewise over X and is stable under reparametrisation X′ → X. A map h : W → L factors through this full sub-object, essentially uniquely, exactly when the predicate holds at h ∘ x for every groupoidal X and every x : X → W. The full sub-object is full on cells. Every cell W ⊗ Dᵏ → L (k ≥ 1, W arbitrary) whose boundary factors through it factors through it, essentially uniquely.
5. *Initial algebras* of finite strictly positive signatures. These may have several sorts, sorts over fixed bases, operations whose sources are finite limits of the sorts with fixed objects, and cell constructors. *Target condition:* the target of every operation and cell constructor lies in the sorts. It is built from the sorts, ⊤, homs of the sorts, (lax or pseudo) cotensors of the sorts by fixed objects and finite limits of these, never from a fixed object, ⊗ or a colimit. The source of any operation required to be invertible obeys the same condition. *Base condition:* read every sort as its base, and a sort without a base as ⊤. Under this reading each operation and each cell constructor must have a given image, a map or cell between fixed objects that is specified with the signature, and the constructor lies over that image. No constructor asks for a cell of B that is not given. If a constructor is required to be invertible, its image must be invertible. So an operation X → Y with X over B and Y without a base cannot be required invertible unless B → ⊤ is, an operation ⊤ → X over a point of B cannot be unless that point is an equivalence, and an invertible cell cannot be required over a non-invertible cell of B. For r below, the image is the invertible comparison cell of the pullback X ×_B X. One example is the (−1)-truncation over B:
   Im_B(v) := μ(X over B, s : A → X over v, r : π₁ ≃ π₂ over X ×_B X).

   Initiality is meant at the invertible level: for every algebra Z there is an algebra map μ → Z, and the algebra maps μ → Z, with the invertible cells between them at every level, form a contractible object. Item 5 asserts nothing about non-invertible cells between algebra maps. A clause giving them (algebra structures on lax cotensors of algebras, computed pointwise) fails in the ambient for some signatures, for example X with a point x, operations f, g : X → X and a cell constructor α : f ⇒ g, at the algebra I ⊗ I.
6. *Localisation* at an object-indexed family of arrows, and in higher dimensions likewise. For every object X (not only groupoidal ones), localising X × I at the arrows indexed by X gives X × I^inv. It tests those arrows pointwise: a map X × I → Z factors through X × I^inv, essentially uniquely, as soon as its restriction along every groupoid-parametrised point X′ → X (X′ groupoidal) is an invertible cell of level 1. This point test is an assumption, stated here openly. A map X × I → Z that is invertible at every groupoid-parametrised point of X is invertible, for every X. *Collapse* is part of this item: for groupoidal X and m ≥ 1, the localisation of X ⊗ Dᵐ ≃ X × Dᵐ at its top cells x ⊗ Dᵐ is X ⊗ σ_m. So a cell is invertible exactly when it factors through the collapse of its top cell. (For non-groupoidal X the localisation at the cells x ⊗ Dᵐ alone is not X ⊗ σ_m, and nothing is asserted about it.)
7. *Descent* for cocartesian fibrations, in Gepner–Heine's sense. **Fibrations are defined by the bare recursive comma criterion and nothing else.** A map p : E → B is a cocartesian fibration when:
   - (CF-1) the comparison r : [I, E]^♮ → p ↓ B, from the pseudo cotensor to the pseudo comma p ↓ B := E ×_B [I, B]^♮, has a left adjoint ℓ with invertible unit η. Its counit ε : ℓ r ⇒ 1 is pseudo (its naturality cells are invertible), and its components are pseudo squares. The components need not be invertible: at an arrow f the component is the square from the lift ℓ(r f) to f. The adjunction is given as half-adjoint data. It includes one invertible triangle cell εℓ ∘ ℓη ≅ 1. The other triangle follows for this r and is not a datum. The arrows in the image of ℓ are the *cocartesian* arrows. Here [I, E]^♮ is the object whose maps from W are maps W × I → E.
   - (CF-hom) for every pair of generalised elements x, y : P → E, with P arbitrary (not only groupoidal), the map of fibred homs P ×_{E×E} [I, E] → P ×_{B×B} [I, B] over P is a cartesian fibration in Gepner–Heine's sense (arXiv:2607.18418, Def. 3.2.3, the coop-dual of (CF-1), not the co-dual). That is, the comparison r′ from its pseudo cotensor to its pseudo comma has a right adjoint ρ with invertible counit ε′ : r′ρ ⇒ 1, a pseudo unit η′ : 1 ⇒ ρr′ and pseudo-square components, given as half-adjoint data dual to (CF-1)'s: one invertible triangle cell ρε′ ∘ η′ρ ≅ 1. The other triangle follows and is not a datum. Its own fibred homs satisfy (CF-hom) again, with the variance Def. 3.2.3 assigns at each level.
   - (CF-wh) at every level of this tower, whiskering by cells of E induces maps between the fibrations of (CF-hom), and these maps preserve their universal cells.

   No further condition is imposed, in particular none on decorations or classes of cells of the total space (such as a requirement that a distinguished cell be one whose base part and fibre part are distinguished). Descent applies to **every** map satisfying this criterion. It is stated for colimits whose index has objects and arrows only. This loses nothing, because every finite partially lax colimit is an iterated colimit of this kind: An index cell of dimension d over an object x attaches X ⊗ Dᵈ along X ⊗ ∂Dᵈ, with X = γ(x), by a pseudo pushout; if the cell is pseudo, X ⊗ Dᵈ is replaced by X ⊗ Dᵈ⁻¹. For d ≥ 1, X ⊗ Dᵈ is the pseudo pushout collapsing the two ends of (X ⊗ Dᵈ⁻¹) ⊗ I, each to a copy of X, and (X ⊗ Dᵈ⁻¹) ⊗ I is the lax colimit of the identity of X ⊗ Dᵈ⁻¹ over one arrow. So the descent data for such a colimit are obtained by applying the rules below repeatedly.

   *Descent data.* Let S be the colimit of a diagram γ over a finite graph Γ (objects and arrows), with each arrow chosen lax or pseudo. A *compatible family* consists of:
   - for each object x of Γ, a cocartesian fibration E_x → γ(x);
   - for each arrow f : x → y of Γ, a map E_f : E_x → γ(x) ×_{γ(y)} E_y over γ(x). It is any map when f is lax, with no condition on cocartesian arrows, and an equivalence when f is pseudo.

   A *map* θ of compatible families has components θ_x : E_x → E′_x over γ(x), and for each arrow f an invertible cell between E′_f ∘ θ_x and (γ(x) ×_{γ(y)} θ_y) ∘ E_f over γ(x). Higher cells of families are defined in the same way, one level up: components, and invertible comparison cells along the arrows. An *equivalence of families* is a map whose components are equivalences.

   *The rules.*
   - Every compatible family glues: there is a cocartesian fibration over S whose restriction to the pieces is equivalent to the family by an equivalence of families.
   - Maps over S between cocartesian fibrations, and cells between such maps at every level, are glued essentially uniquely from maps and cells of their restricted families. There is one restriction. When Γ has a lax arrow, only *cocartesian* maps and cells are glued:
     - the components of a map are cocartesian functors, which preserve the cocartesian arrows and the universal cells of (CF-hom) at every level;
     - the components of a higher cell α are pseudo along these arrows and universal cells: for each such e, the mixed cell of α at e is invertible.

     This restriction is essential. Without it for maps, every lax transformation A ⊗ I → Z between maps would be equivalent to a pseudo one, since A → ⊤ is a fibration. Without it for 2-cells between maps, every cell at a level ≥ 3 would be invertible, by the same argument one dimension up.
   - At pseudo colimits, base change along a cocartesian fibration preserves the colimit.
   - For a groupoid Y, base change along Y → ‖Y‖_{n+1}, the (n + 1)-truncation of Y, is an equivalence from families with n-truncated fibres over ‖Y‖_{n+1} to families with n-truncated fibres over Y, including all maps between them over the base.

   Five readings are meant throughout:
   - restricting any cocartesian fibration over S to the pieces gives a compatible family;
   - the clause for maps and cells applies to any two cocartesian fibrations over S, not only to ones glued from the same presentation;
   - on cocartesian maps and cells, restriction is an equivalence onto compatible families with their cocartesian maps and cells, and gluing is its inverse. The only comparison chosen is the equivalence of the first rule. The comparison the other way is determined by the clause for maps and cells, not chosen separately.
   - restriction to families is natural along maps of presentations: a map of graphs over S and a map of diagrams over it carry the restricted family of a fibration over S to the restricted family along the induced map. A map of graphs sends pseudo arrows to pseudo arrows, and may send a lax arrow to either kind. In particular, a transition restricts along a map of its source and target by ordinary change of base, and pulling E → K back along the collapse K ⊗ I → K gives the family (E, E, 1) over the lax arrow 1 : K → K;
   - the base change of a cocartesian fibration along any map is a cocartesian fibration.

"Provable" means valid in every structure that interprets items 1–7 with their universal properties, not only in the ambient.

Write L_d(h) for "h : W → Y passes the low test of cut d", that is, h sends every cell of W at levels 1, …, d to an invertible cell. L_0 always holds.

**Known.**
- *The groupoid core* (all levels ≥ 1) is definable with a provable lifting rule. Write Core(Y) for it: Y ×_{[I, Y⊗I]} [I, Y⊗I]^♮, the pullback of j along the unit Y → [I, Y ⊗ I].
- *Detection for arbitrary maps between fibrations.* Let v : V → W be a map through which every groupoid-parametrised globe of W lifts, the points included. Let a : E → F be any map over W between cocartesian fibrations; it need not preserve anything. If a is an equivalence over V, then a is an equivalence.
  - Proof: the pseudo pushout (W ⊗ I) ⊔_{V ⊗ I} V → W is an equivalence (items 3, 6); glue the lax arrow W ⊗ I with transition a to E over V; the glued fibration over W restricts to the cylinder with identity transition.
- *Outgoing lax commas are fibrations.* For a : G → Y with G groupoidal, the projection of the lax comma a ↓ Y to Y is a cocartesian fibration, by the comma criterion of item 7 alone.
- *A finite term.* Fix a cut d ≥ 1. Put D := Dᵈ and ∂D := ∂Dᵈ, and let V ⊆ [D, Y] be the full sub-object on the points whose principal d-cell and its faces of dimension ≥ 1 are invertible. For a map a : A → Y put
  - K(a) := A ×_Y A,
  - B(a) := [∂D, A] ×_{[∂D, Y]} V.

  Let N be the initial algebra of zero and successor. It is groupoidal, N ≃ ⊤ ⊔ N, and its diagonal is a coproduct summand of N × N, by an equality test N × N → ⊤ ⊔ ⊤ built by recursion.

  For X → N × Y with grade n, put
  - K_N(X) := X ×_{N×Y} X,
  - B_N(X) := [∂D, X] ×_{[∂D, N×Y]} (N × V), with the index constant along ∂D.

  Let X be the initial algebra over N × Y of the finite signature with:
  - the evaluation A_0 → X at grade 0. Here A_0 → Y is one term. Items 1–7 have no recursion into objects, so two inputs are assumed here. Both hold in the ambient. First, there is a cocartesian fibration 𝔻 → N, the family of globes, with 𝔻 ×_N {0} ≃ ⊤ and 𝔻 ×_N {s n} ≃ Σ(𝔻 ×_N {n}) along the zero–successor splitting N ≃ ⊤ ⊔ N. Second, it has an exponential into Y over the groupoidal base N. Let P → N be the core of that exponential: over n it is the core of [Dⁿ, Y]. Let P_d ⊆ P be the full sub-object on the maps that pass L_d. Then A_0 := P_d ×_N 𝔻, and A_0 → Y is evaluation;
  - a shift i : X → X over successor on N and the identity on Y;
  - a d-cell constructor over each point of B_N(X), with boundary the shift of the given boundary, over the given cell of V at the successor grade;
  - an invertible comparison of i π₁ and i π₂ on K_N(X), over the successor.

  The structure map is an equivalence. At a groupoid-parametrised grade, stage n + 1 is obtained from stage n by attaching B ⊗ D along B ⊗ ∂D and coequalising the kernel pair. Put T := Q(X, i), the pseudo coequaliser of 1_X and i in the slice over Y, and write t : T → Y.
- *t passes, given the cuts below.* L_d(t) holds in every structure in which the p′-low cores for p′ ≤ d have their lifting rules. In particular, at d = 1 it holds with no hypothesis. The proof is an internal induction over N, using item 4 at groupoid-parametrised grades, together with two finite facts proved by induction on the cut:
  - closure of L_d under finite pseudo colimits over Y;
  - the boundary test: a diagram K ⊗ D^j → Y (K arbitrary) passes L_j when its restriction to K ⊗ ∂D^j does and its principal j-cell at every groupoidal point of K is invertible.

  The boundary test needs no description of the cells of K ⊗ D^j. It uses the lifting rule at cut j − 1 and the transition of a fibration on a lax cylinder, and it is proved one cut at a time in that order.
- *Reduction.* The p-low core (p = d + 1) has its lifting rule, with the term T at cut d, in every structure interpreting items 1–7 in which, at every cut d′ ≤ d, the following two comparisons of finite terms are equivalences. The reduction is an induction on the cut: at cut d′ it uses the lifting rules already obtained at the cuts below. Let k and b be the endomorphisms induced by i on K_N(X) and B_N(X); they advance the common grade.
  - (C-ker) Q(K_N(X), k) → T ×_Y T. This one is an equivalence exactly when t is monic. A split-pair lemma identifies the diagonal T → Q(K_N(X), k) as an equivalence.
  - (C-bd) e : Q(B_N(X), b) → B(t). Given (C-ker), m : B(t) ×_{[D,Y]} [D, T] → B(t) is monic, and e already lifts through m. On B_N(X) use the successor cell constructor followed by the cocone; the comparison for b lifts by monicity, so the lift descends through Q. What is needed is that m be an equivalence. It suffices that e *detects* m, that is, that the lift of e gives a lift of the identity of B(t). An equivalence e is enough.

  With both, T is a model of the ungraded signature over Y. That signature has the evaluation A_0, a contraction of the kernel pair, and a d-cell constructor over each point of B(–). So its initial model C → Y is sound: it factors through t and passes L_d. C → Y is monic because the kernel-pair constructor is the one of the image Im_Y(v) of item 5, the (−1)-truncation over Y. The lifting rule for C then follows from a separate reduction. If a mono C → Y receives A_0, and B⁰ → B(C) lifts through [D, C] → B(C), where B⁰ is the full sub-object of B(C) on the points whose principal d-cell and its faces of dimension ≥ 1 are invertible, then every passing map factors through C. Here the gluing lemma is used: a monic cocartesian fibration through which the evaluation of all globes (the term A_0 above with no passing condition) factors is an equivalence.
- *Reduction to base changes.* For Z → Y write c_Z for the comparison Q(X ×_Y Z, i × 1) → T ×_Y Z.
  - (C-ker) follows from c_X and c_T. Present K_N(X) as the diagonal of the doubly graded X ×_Y X, and identify Q of the diagonal with the iterated coequaliser; this is a grid lemma, proved inside the language.
  - At d = 1, (C-bd) follows from c_Z at Z = V ×_{Y₁} X over Y₀ and at Z = T ×_{Y₀} V over Y₁. Here Y₀ and Y₁ are the two endpoint maps V → Y.
  - At d ≥ 2, N → [∂D, N] is an equivalence. (C-bd) follows from base change of Q([∂D, X], [∂D, i]) along V → [∂D, Y], together with Q([∂D, X], [∂D, i]) → [∂D, T] being an equivalence.
- *What item 7 gives and does not give.*
  - Item 7 gives c_Z whenever T ×_Y Z → T is a cocartesian fibration, and in particular when Z → Y is one.
  - t and the stages are only known to pass L_d. A map that passes L_1 is a cocartesian fibration only when every arrow of Y out of a point in its image is invertible, so item 7 does not apply directly.
  - One tempting route fails. Restrict the comma of Z → Y and t to the arrows that are invertible. That full restriction is cocartesian over T, but it is not the pseudo pullback, because it keeps non-invertible squares. Example: let B²ℕ be the double delooping of ℕ, with one object, one arrow, and the monoid ℕ of 2-cells. Take Y = Z = B²ℕ with Z → Y the identity, and T = ⊤. Then the restricted comma is Bℕ, while the pseudo pullback is ⊤. Restricting further to invertible squares does give the pseudo pullback, but that need not be cocartesian over T. Example: Z = ⊤ and T = Y = B²ℕ with t = 1. The hom map ⊤ → Bℕ has no cartesian lift of n ≠ 0.
- *Two exactness properties.* For any X → N × Y with an endomorphism i over the successor of N and the identity of Y, put T := Q(X, i). Write (a) for: c_Z : Q(X ×_Y Z, i × 1) → T ×_Y Z is an equivalence for every Z → Y. Write (b) for: Q([∂Dᵈ, X], [∂Dᵈ, i]) → [∂Dᵈ, T] is an equivalence for every d ≥ 2.
- *In the ambient* (a) and (b) hold. Use the inductive theory and coinductive completion L, after Ozornova–Rovelli–Walde, arXiv:2603.11005, Lemma 5.28, Propositions 5.29–5.30 and Corollary 5.31: the completion map is ∞-surjective, and completion inverts ∞-surjective maps. For (a), the comparison before completion is a pullback of A → LA, so it is ∞-surjective with a complete target. For (b), a lifting problem for [∂Dᵈ, A] → [∂Dᵈ, T] is one for A → T against the relative cell complex ∂Dᵐ ⊗ ∂Dᵈ → Dᵐ ⊗ ∂Dᵈ. Compactness of finite shapes is used only in the inductive theory.
- *Groupoids.* If every object is groupoidal and ⊗ = ×, (a) says that sequential colimits over the internal N commute with pullback. In homotopy type theory this holds by induction on N, whatever N is (Sojakova, van Doorn, Rijke, *Sequential colimits in homotopy type theory*, LICS 2020). So the difficulty is in the non-invertible cells, not in N.
- *The lax restriction clause is a real constraint (the walking triangle).* Let p : E → B be a cocartesian fibration and c : K ⊗ I → B a cell whose two ends are constant at s and t. Suppose the fibre over s is terminal, and put A := E_t. Restriction gives a transition, a map K → A. At each point k of K for which the pullback along c_k : I → B has a preserving section from the given source, the value at k is equivalent to the endpoint of that section. This follows from naturality of restriction along presentations, and holds in every interpretation. It makes the clause testable on finite strict examples.
  - Take B with objects s, t, arrows f, g : s → t and one 2-cell α : f ⇒ g. Take E with objects x, a, b, arrows l : x → a, u : a → b, r : x → b and a 2-cell β : u l ⇒ r. Let p send l ↦ f, u ↦ 1_t, r ↦ g and β ↦ α. Its fibres are a point and the interval a → b. Then p meets the bare criterion of item 7, checked directly. Over K = I with its edge distinguished, the forced values at the two ends of K are a and b, so the transition sends a distinguished edge to u.
  - So in a *decorated structure* where, in B and E, only identity arrows are distinguished and every cell of degree ≥ 2 is, with the edge of K distinguished, item 7 fails: u is undistinguished, and K ⊗ I → B preserves the classes because α is distinguished. Here a decorated structure is the ambient with replete classes of distinguished cells in each positive degree, closed under composition and whiskering and preserved by maps, with the tensor distinguishing a generator when either positive input is distinguished.
  - More generally, take any structure whose underlying theory is the ambient, where every positive j-cell has a weight in a complete lattice L_j, every closed assignment of weights is allowed, limits use meets, colimits use generated weights, and tensoring with the interval propagates weights by join-preserving maps. There, item 7 forces every L_j to be a singleton. The degree-one case is the triangle. The higher degrees follow from pseudo base change at the pseudo pushout BʳN ⊔_⊤ BʳN of two deloopings of ℕ. So the whole class reduces to the ambient, where (a) and (b) hold.
  - It is open whether density (globes detect monos) is provable from items 1–7. Decorated structures, the natural candidates against it, are excluded.
- *Pseudo descent alone does not give (a).* There is a structure with a countable closure rule. Its objects are higher categories with a replete, composition-closed class of distinguished arrows. Moreover, f : x → y is distinguished as soon as, for every r ≥ 1, f is the composite of some string x → a₁ → b₁ → ⋯ → a_r → b_r → y whose prefixes ending at each a_j and suffixes starting at each b_j are distinguished. The strings for different r need not be compatible, and colimits carry the least closed class.
  - It interprets items 1–6. Every compatible family over a pseudo colimit glues. The map clause holds at pseudo colimits. Pseudo base change holds for every map meeting the bare criterion.
  - It fails item 7's restriction clause for lax arrows, by the walking triangle.
  - (a) fails there, already for posets. Let P be 0 < a₁ < b₁ < a₂ < ⋯ < ∞, and let P_n be its suborder on 0, ∞ and the first n pairs, with 0 → a_j and b_j → ∞ distinguished. Put Y := P with all arrows distinguished, X := ∐_n P_n, and i the inclusions. In T the arrow 0 → ∞ becomes distinguished, though it is not distinguished at any stage. For Z the interval with its edge distinguished, mapped to 0 → ∞, the comparison c_Z goes from the interval with no edge distinguished to the interval with its edge distinguished, so it is not an equivalence.
  - So a derivation of (a) must use the lax restriction clause.
- *Passing sequences in that structure.* In the same structure, if t : T → Y passes L₁, then c_Z is an equivalence for every Z → Y. (b) also holds there for d ≥ 2. The stages of the specific term pass at every grade. So every comparison the specific term needs holds there. The counterexample to (a) above does not pass L₁, because t sends 0 → a₁ to a non-invertible arrow of P.
- *The high cuts.* For the 2-core there is a sufficient witness for passing, built from pseudo triangles and groupoidal fibres, and a conditional converse. No term for any k-core with k ≥ 2 is known beyond these. Limit-type terms cannot give the 2-core even in the ambient: the walking adjunction with invertible unit has a 2-core that is an epimorphism and lifts against [I, Z]^♮ → [I, Z] and against full sub-objects on points.


## Question

The low cores need the comparisons only for the specific term T, whose colimit passes L₁. Pseudo descent does not give exactness in general, but the obstruction above does not pass L₁. So the lead question is about T.

**(Main.)** In every structure interpreting items 1–7, are the comparisons the reduction needs provable for the term T, at every cut d? Give a derivation, or a structure interpreting all of items 1–7 in which one of them fails. Such a structure must pass the walking-triangle test above. The comparisons are:
- c_X and c_T, which give (C-ker);
- at d = 1, c_Z at Z = V ×_{Y₁} X and at Z = T ×_{Y₀} V, which give (C-bd);
- at d ≥ 2, base change of Q([∂D, X], [∂D, i]) along V → [∂D, Y], and Q([∂D, X], [∂D, i]) ≃ [∂D, T]. These give (C-bd); in fact it is enough that e detects m.

These give every p-low core its lifting rule, by the reduction, inductively on the cut.

*A possible route: one-step absorption.* At stage n + 1, the d-cell constructor adds every passing d-cell of Y whose boundary lifts to stage n. So whatever t must reflect is already present one stage later, and not only in the colimit. A derivation of (C-bd), or of c_X, might use this in place of exactness.

*A second route: exactness for passing sequences.* Let X → N × Y carry an endomorphism i over the successor of N and the identity of Y. Suppose t : Q(X, i) → Y passes L₁, so that it sends every arrow to an invertible arrow.
- **(a′)** For every Z → Y, c_Z is an equivalence.
- **(b′)** For every d ≥ 2, Q([∂Dᵈ, X], [∂Dᵈ, i]) → [∂Dᵈ, Q(X, i)] is an equivalence.

(a′) and (b′) imply the main question. By the induction on the cut, t passes L₁ at every cut. For d ≥ 2, [∂Dᵈ, T] → [∂Dᵈ, Y] also passes L₁, given L_d(t). An arrow of [∂Dᵈ, T] is a map I ⊗ ∂Dᵈ → T, by item 1's convention. Every cell of I ⊗ ∂Dᵈ has degree at most d, so L_d(t) inverts its mixed cells, and its image factors through the product I × ∂Dᵈ. Item 6's point test then makes it invertible in [∂Dᵈ, Y]. Base change along V → [∂Dᵈ, Y] is (a′) with [∂Dᵈ, X] → N × [∂Dᵈ, Y] in place of X → N × Y. In the countable structure, (a′) and (b′) hold.

(b) and (b′) are asked only for d ≥ 2, because at d = 1 they are false in the ambient. ∂D¹ = ⊤ ⊔ ⊤, so the two components of [∂D¹, X] = X × X may have different grades. For example, with Y = ⊤, X = N and i the successor, Q(N, s) ≃ ⊤ but Q(N × N, s × s) ≃ ℤ.

**(General form.)** Without the passing hypothesis: does item 7's restriction clause for lax arrows give (a) and (b) for every graded sequence? Or is there a structure interpreting items 1–7 in which it does not? The countable structure above shows that the pseudo part of item 7 is not enough. A positive answer to this form also settles (a′), (b′) and the main question.

A structure in which the low cores have a different term, while the comparisons for T fail, also answers the question; give the term.

**(Second.)** In every structure interpreting items 1–7, does the k-core (k ≥ 2) have a term with a provable lifting rule? Give a derivation, or a structure in which a specified k-core has none.

**(Fallback.)** If the main question resists, settle the cut d = 1. Prove or refute c_X, c_T, c_{V ×_{Y₁} X} and c_{T ×_{Y₀} V} for the term T above. These give the 2-low core, whose test is that every arrow is invertible.

## What would count as a solution

Any one of the following:
- a derivation valid in every interpretation of items 1–7;
- a structure interpreting items 1–7, with proofs of each item, in which a specified comparison fails;
- a reference.

## Literature

- Suspension and its homs: Loubaton, *Theory and models of (∞,ω)-categories*, arXiv:2406.05425, Proposition 2.3.3.6; Gepner–Heine, arXiv:2607.18418, Proposition 2.2.13.
- Fibrations and comma criteria: Gepner–Heine, arXiv:2607.18418, Corollary 3.2.11, Proposition 3.2.12, §4.3. Colimits and descent: arXiv:2608.02592, Theorems 1.8.1–1.8.2, Corollary 1.8.4.
- Filtered colimits and finite limits in presentable (∞,1)-categories: Lurie, *Higher Topos Theory*, §5.3.3; descent and universality of colimits: §6.1.3.
- Stratified and marked models: Verity, *Complicial sets* (Mem. AMS 2008), *Weak complicial sets I* (Adv. Math. 2008); Loubaton's marked (∞,ω)-categories.
