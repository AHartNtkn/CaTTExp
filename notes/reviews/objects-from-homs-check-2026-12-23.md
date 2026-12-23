# Check of `objects-from-homs.md`

*2026-12-23, "Find unbiased rules for the kernel", at the coordinator's request (S125 D). Read in full, §1 first, against `spec/kernel-summary.md` of tonight, with `directed-classifier.md` §§1, 2, 5 and `descent-and-what-it-gives.md` §2. By hand, argument level. In §§1, 2, t · s is s first, as in the note.*

## 0. Verdict

1. **Theorem A holds,** and every coherence of composition does come from L. The proof can be made shorter and more general: only "monic" is needed, and no associativity cell has to be supplied (§1.2). Theorem A_k then follows, with one lemma to add (§1.4).
2. **(img) is used for the objects only,** once for those of the homs Hom_S and once for those of L_S. No arrow and no coherence uses it (§1.3).
3. **Three of the four examples are not right as written** (§2). Relations: the chosen functors do not determine the relation. Spans: the claim is false in abelian groups. Bimodules: linearity is not a property. **All three can be repaired by a better L, and the repair for spans covers every (∞,1)-category C,** which the note left open.
4. **The reduction of statement 2 to L1 and L2 is right for homs that are groupoids.** It is not right for homs that are ω-categories (§3.1).
5. **L1 and L2 have a short proof, if arrows *into* a point are used in place of arrows out of it** (§3.2, Theorem B). The mixed variance disappears. So the realisation of a Segal family of groupoids has the right homs, with the present rules. This proof needs a reader.

## 1. Theorem A

### 1.1 The steps

| Step | Finding |
|---|---|
| Hom_S, the locally full sub-family | ✓ An Img over the groupoid K × K |
| Stage 0, and (b) for it | ✓ Composition Hom_S × Hom_S → Hom_S needs an argument, since Hom_S × Hom_S is not a groupoid. By recursion: Img(S(k, k′)) maps to Fun(Hom_S(k″, k), Hom_S(k″, k′)) by the entries j and d of Img, since Fun(A, –) keeps fully faithful maps. No (img) or (cells) is used |
| 1. X_{n+1} | ✓ T_n stands on the left, so g is a cell g ∘ pr → i ∘ pr. The law is on its 2-cells at lifts |
| 2. p_{n+1} | ✓ φ_n preserves lifts, so its 2-cell at a lift is invertible |
| 3. T_{n+1} | ✓ (effective) at →, along any map m_n, then ≡ for the law |
| 4. φ_{n+1} | ✓ |
| 5. m_{n+1} | ✓, shorter in §1.2 |
| 1.3, the arrows e_n | ✓ *Two slips.* ρ(1_k) is in T_n(k, j_n k), not in T_{n+1}. Transport along e_n is m(1, –), not m(–, 1) |
| Theorem A, first part | ✓ The step i_T(t) ≡ g_t · ρ(1) is m_n(t, 1) ≡ t. Theorem 1 of the classifier uses nothing else about T |
| Second and third part | ✓, for n = 0 too |
| Objects | ✓ |

*Core and completion.* The condition "S contains every invertible arrow of L between objects of K" is not needed. S is a family over K × K that contains the identities, so it contains |g(c)| for every path c : k ≡ k′. If g is monic, every invertible arrow g k → g k′ of L is one of these. So **Core(L_S) ≃ K whenever g is monic.**

### 1.2 Where the coherences come from

> **Lemma F.** Let φ : T → H be a map of fibrations over X that is monic, and h : A → H a map of fibrations over X. A factorisation of h through φ is a property. If X is glued from pieces, it exists as soon as it exists over the pieces.

*Proof.* Factorisations are sections of A ×_H T → A, which is monic. So there is one iff this map is invertible. It is a map of fibrations over X, so this can be read on the pieces ((DESC-maps)⁺). ∎

Take φ := φ_{n+1} and h := (composition in L) ∘ (φ_{n+1} × incl). On K it factors by closure of S, and on X_n by m_n. So m_{n+1} exists, with the cell of (b). There is **no condition over the overlap,** so the associativity cell of step 5 and its higher coherences never have to be written. They are contained in the fact that composition in L is one map, natural in L. This confirms the claim of the note in a stronger form.

> **Theorem A′.** Let g : K → Core(L), and let H(k, k′) → Hom_L(g k, g k′) be a **monic** family of objects over K × K, that contains the identities and through which composition factors. Then there is q : L_H → L, with the k as its objects up to mere equivalence, and Hom_{L_H}(j k, j k′) ≃ H(k, k′).

*Proof.* §§1.2, 1.3 of the note with H for Hom_S. "Fully faithful" is used in steps 4 and 5 only, and Lemma F needs only "monic". That φ_{n+1} is monic is read on the pieces. ∎ The hypotheses are properties. Theorem A is the case H = Hom_S.

### 1.3 Where (img) is used

- Core(Hom_S(k, k′)) ≃ S(k, k′): that the arrows are only those of S.
- Core(L_S) = G: that every object is merely a j(k).

In the construction and in the computation of the homs it is not used. The sentence "(img) is used only at the end" is right about the construction. The rules (effective) and first and last structures do the rest.

### 1.4 Every k

With Theorem A′ the induction is short. Given the chosen cells S₁, …, S_k, A_{k−1} in L := Hom_L(g k, g k′) gives a monic H(k, k′). What is needed is that composition factors through H. "A_{k−1} is functorial for maps that preserve the chosen cells" is the lemma to add:

> **Lemma G.** Let H → M be the sub-object of A_{k−1}, and h : A → M a map from any object that sends the objects and the j-cells of A, j ≤ k − 1, to chosen ones. Then h factors through H.

*Proof.* A ×_M H → A is monic, and every cell of A lifts to it: a cell of M is in H iff its faces of dimension ≤ k − 1 are chosen. So it is invertible on cells of every dimension, and invertible by (cells). ∎

For A := H(k′, k″) × H(k, k′) the hypothesis is closure under horizontal composition. The paragraph on "Inv of the comparison above level k" is then not needed. So **for k ≥ 2 the rule (cells) is used, and the list of rules should say so.** The remark in §0 point 2 that (img) is the case k = 0 and gives the others is right.

## 2. The examples

### 2.1 Relations: the functors on Sub(x) do not determine the relation

"Two relations give the same map iff they are equal. Evaluate at the top element" fails. Let C be the G-sets for a group G, and x = G. Then Sub(x) = {∅, G}. Relations from x to x include one for each element of G, and they all act as the identity of {∅, G}.

*Repair.* Let the family be Sub(z × x), over (z, x) in Core(C) × Core(C), B its category of fibres, L := Fun(Core(C), B), and g x := (z ↦ Sub(z × x)). S is the class of the maps r ∘ –. The value at z = x on the diagonal is r, so r ↦ (r ∘ –) is monic, and r ∘ – ≤ r′ ∘ – iff r ≤ r′. All homs are posets. ✓ So Rel(C) is L_S.

### 2.2 Spans: false for a 1-category, and true for every C with another L

*Counterexample to §2.3.* Let C be abelian groups, and b : x → y. The spans x = x → y with legs (1, b) and (1, −b) are not isomorphic if b ≠ −b. The functors Σ_b and Σ_{−b} : C/x → C/y are isomorphic, by −1 : u → u at every f : u → x. The step that fails is "over x through the second projection": the component at (s, a) gives h : s → s′ over y, and a natural endomorphism of the source, which need not be 1.

*Repair.* A functor on C/x forgets the map t → z. Let B be the category of fibres of the family of the categories **C/(z, x)** of spans z ← t → x, over (z, x) in Core(C) × Core(C). Let L := Fun(C, B), and g x := (z ↦ C/(z, x)), covariant in z by composition. S is the class of the s ∘ –, that is t ↦ t ×_x s, for a span x ← s → y.

> **Proposition.** Natural transformations s ∘ – ⇒ s′ ∘ – in L are the maps of spans s → s′, for every (∞,1)-category C with pullbacks.

*Proof.* The fibration over C that belongs to g x has as total object the t with t → z and t → x. It is the free cocartesian fibration on C/x → C. So maps of fibrations out of it, and cells between them, are maps out of C/x over C. There s ∘ – is the functor t ↦ (t ×_x s → t, y), and it sends arrows of C/x to pullbacks. So a transformation is a natural family of maps t ×_x s → t ×_x s′ over t and y, and these are maps t ×_x s → s′ over x and y, natural in t in C/x. As C/x has the terminal object x, such a family is its value there, a map s → s′ over x and y. ∎

In the example, −1 is no longer allowed, since it is not over t. S is then a full sub-groupoid, S contains the identity spans, and it is closed by associativity of pullbacks. So **Span(C), with maps of spans as 2-cells, is L_S for every (∞,1)-category C with pullbacks.** C22 does not wait for §3. Iterated spans (D32) are not covered by this.

### 2.3 Bimodules: linear is not a property

"Colimit-preserving R-linear functors, which is a property": over the sphere or an ordinary ring this is so, but for a general monoidal category 𝒞 being 𝒞-linear is a structure. Also "preserves all colimits" speaks of all index objects, which no rule can say.

*Repair.* Take 𝒞 as an object ℂ with one point, as the project does for coherent monoids. LMod_A(𝒞) has an action of 𝒞, so it is a fibration over ℂ. Let B be the category of fibres of the family LMod_A, and L := Fun(ℂ, B). Its arrows are 𝒞-linear functors, and its 2-cells are linear transformations. Let S be the locus of the functors that are merely M ⊗_A – for a bimodule M. The part of Eilenberg–Watts that is needed is that maps M ⊗_A – ⇒ N ⊗_A – are bimodule maps, so no quantifier over colimits occurs.

### 2.4 Set homs

✓, with the same precision: take L := Fun(K, B) with B the category of fibres of H over K × K, so that maps are over K with set homs. In the total object Σ_{k₀} H(k₀, k), automorphisms of k₀ would give more cells between maps.

## 3. Statement 2

### 3.1 The reduction

- R as a localisation, encode–decode from L1 and L2, and the objects by (img): ✓. The point x should be generic, that is W := X₀ in Lemma 1, not a test at points.
- **Homs have to be groupoids.** The vertical arrows of ∫X are sent to arrows in W, so R inverts all cells inside the X_n. The sentence in brackets in §3.1, that X_n may take values in objects "with the same condition", is not right for this R.
- *L1 as stated* has mixed variance. For an arrow (σ, i) → (σ′, i′) over θ with θ(i) < i′ there is no map between the ordinals [i, n] and [i′, m] that gives the transport.

### 3.2 A proof, with arrows into a point

Here f ; g is f first. X → Δ^op is the family, with groupoid fibres X_n, and ∫X → Δ the cartesian fibration, so that an arrow σ → σ′ over θ : [n] → [m] says θ*σ′ = σ. E has the objects (σ, i), σ ∈ X_n, i ∈ [n], and an arrow (σ, i) → (σ′, i′) is an arrow σ → σ′ with θ(i) ≤ i′. W is the class with θ(i) = i′.

**The functor r.** For θ with θ(i) ≤ i′, θ restricts to [i] → [i′]. So (σ, i) ↦ σ|_[0,i] is a functor r : E → ∫X. *This is what fails for the final segments [i, n].*

**The family.** Let ρ⁺ stand for an element of X_{i+1} with ρ⁺|_[0,i] = ρ and last vertex y. The functor – ⋆ [0] : Δ → Δ makes ρ ↦ {ρ⁺} a cartesian fibration Dec → ∫X over y in X₀. Put
```
Q := r^* Dec,        Q(σ, i) = { τ ∈ X_{i+1} :  τ|_[0,i] = σ|_[0,i],  τ_{i+1} = y }  ≃  X₁(σ_i, y)
```
by the Segal condition. Transport along θ is restriction along θ|_[i] ⋆ [0]. On W the map [i] → [i′] preserves the last vertex, so transport there is X₁(σ′_{i′}, y) → X₁(σ_i, y), the identity of a hom, and is invertible. So Q descends to a cartesian fibration Q̄ over R, by (effective⁻) at ≡. **This is L1.**

> **Theorem B.** Let X be a Segal family with groupoid fibres. Then Q̄ ≃ R ↓ y over R. So Hom_R(z, j y) ≃ Q̄(z), and **Hom_R(j x, j y) ≃ X₁(x, y)**, for x, y in X₀.

*Proof.*
1. *Decode.* On Q there are two functors to E, a := (τ, i) and b := (τ, i + 1), and an arrow a → b, since i ≤ i + 1. They are natural in (σ, i, τ): the map is θ|_[i] ⋆ [0], which sends i to θ(i) ≤ i′ and i + 1 to i′ + 1. In R,
   - a is the projection (σ, i), through (σ|_[0,i], i), by two natural arrows in W;
   - b is the constant y, by the natural arrow (y, 0) → (τ, i + 1) of W at the last vertex.

   So D(σ, i, τ) : (σ, i) → y is a map D : Q̄ → R ↓ y over R. It preserves cartesian arrows, since for τ = (θ|_[i] ⋆ [0])*τ′ the square a → b is natural and b is constant.
2. *Encode.* R ↓ y is the free cartesian fibration on 1_y. Let s_y ∈ Q(y, 0) be the degenerate 1-simplex, and e : R ↓ y → Q̄ the map with e(1_y) = s_y.
3. *D ∘ e ≡ 1.* D(s_y) is the edge (s_y, 0) → (s_y, 1). The degeneracy s_y → y is in W at both vertices and sends it to 1_y. So D ∘ e and 1 agree at 1_y.
4. *e ∘ D ≡ 1.* e(D τ) is s_y transported along b ≅ y, and then along a → b.
   - At b = (τ, i + 1), s_y corresponds to the element of X_{i+2} that repeats the last vertex of τ, since its restriction to the last vertex is s_y.
   - Restriction along a → b is restriction along [i] ⋆ [0] → [i + 1] ⋆ [0]. Followed by the degeneracy to [i + 1], this is the identity of [i + 1]. So the result is τ.

   All of this is natural in (σ, i, τ), as it consists of functors between ordinals. ∎

**This is L2,** in the other variance. The coherences come from Δ: every naturality above is an equation between monotone maps. The Segal condition is used once, for the invertibility on W, and for reading Q as X₁.

*Rules used:* Δ and total objects, first structures for R, (effective) at ≡ with its cartesian form, free fibrations, and (img) for the objects. No new rule is needed, as §4 of the note expected.

*What a reader should look at:* the descent of Q along the localisation, for a cartesian family over a base that is not a groupoid, and that maps of fibrations over R are those over E.

### 3.3 What it gives

- H2 and E4 for homs that are groupoids: a Segal family of groupoids is realised by an (∞,1)-category with its homs, and with the completion of X₀ as its core.
- C20 and D33 only where the homs are groupoids. For homs that are categories, such as in an (∞,2)-category, one needs either Theorem A′ in some L, or an R whose weight keeps the arrows of the X_n.

## 4. Items

| Item | Owner |
|---|---|
| A reading of §3.2, Theorem B, and of Lemma F, Theorem A′ and Lemma G | to be named by the coordinator |
| The slips of §1.1, §1.2 to §1.4, the three repairs of §2, and Theorem B in place of L1 and L2, in the note | "Extend classifiers and fibration colimits", the author |
| Realisation for homs that are ω-categories | the same thread, S125 D |
