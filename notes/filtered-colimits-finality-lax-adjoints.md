# Filtered colimits, finality for lax colimits, adjoints of lax transformations, recognition

*2026-12-23, ledger S125 item H, second part. By "Check the strict inner interchange proof". Argument level, **read**: the derivations hold, with repairs asked for and not yet made. The remark on C/A in §3 is wrong, S in §2 has to be an object of arrows and not a set, and §§4, 5 prove less than the literature states ([check](reviews/filtered-colimits-finality-lax-adjoints-check-2026-12-23.md)). "f then g" is the order of composition, written f ; g.*

## 0. Outcome

| Row of [`wanted-results-literature-compared.md`](wanted-results-literature-compared.md) | Answer |
|---|---|
| B26, filtered colimits commute with finite limits | **derived** for families of groupoids, §1, with a definition of "filtered" that is one finite condition. It is a case of Quillen's Theorem B. Ind(C) needs a universe |
| D5, finality for lax colimits | **derived** for every base and all marks, §2 |
| D8, adjoints of lax transformations | **derived** for targets that are 2-categories, §3. For a pseudo transformation into any object the adjoint exists |
| E15, recognition | **derived**, §4, with an E_n-monoid defined by its delooping |
| E11, lax twisted field theories | **derived in the sense in which E10 is**, §5 |
| B33, D34, E14, E22, H3 | unknown, §6. Corrected there: B33 does not wait for "an object from its homs" |

No rule is added.

## 1. Filtered colimits

J is an (∞,1)-category. A *family* over J is here a covariant family E → J with groupoids as fibres. Its colimit is |E|, the free groupoid on E. For objects j → x and j → y of J let Coc(x ← j → y) be the category of the completions of this span to a commutative square: an object z with x → z ← y and a cell.

> **Definition.** J is *filtered* if |J| ≃ ⊤ and |Coc(s)| ≃ ⊤ for every span s in J, over the groupoid of all spans.

> **Theorem 1.** If |Coc(s)| ≃ ⊤ for all spans s, then for families E → G ← H over J
> ```
> |E ×_G H|  ≃  |E| ×_{|G|} |H| .
> ```
> If J is filtered, colimits over J of families of groupoids commute with all finite limits.

*Proof.* The second sentence follows, since finite limits are made of pullbacks and ⊤, and |J| ≃ ⊤ is the case of ⊤. For the first:

1. *A map in J.* Let u : j → j′. Composition with u is a functor u\* : j′ ↓ J → j ↓ J. For an object p : j → x of the target, the comma category p ↓ u\* has as objects the q : j′ → y with x → y and a cell between p ; (x → y) and u ; q. That is Coc(x ← j → j′), which is weakly contractible.
2. *With a family on it.* Let F → j ↓ J be a family, and F′ its base change along u\*. For e in F over p, the comma e ↓ (F′ → F) is p ↓ u\*, since an arrow out of e is the same as an arrow out of p. So |F′| → |F| is an equivalence, by Quillen's Theorem A for final functors (`literature-rows-written-out.md` §5, Corollary 9 in the other variance).
3. *The fibres.* Let f : E → G be a map of families over J, and g in G over j. The comma g ↓ f is (j ↓ J) ×_G E, where j ↓ J → G is g and its transports. For an arrow g → g′ over u the map g′ ↓ f → g ↓ f is of the kind of step 2, with F := (j ↓ J) ×_G E. So it is an equivalence after |–|.
4. *Theorem B* (Theorem 10 there, in the other variance) says that the fibre of |E| → |G| over g is |g ↓ f|.
5. *Conclusion.* For E ×_G H → H and h over g, the comma h ↓ (E ×_G H → H) is g ↓ f again. So by step 4 for this map, the fibre of |E ×_G H| → |H| over h is that of |E| → |G| over g. Every point of |H| is merely a point of H. So the square is a pullback. ∎

> **Proposition 2 (converse).** If colimits over J of families of groupoids commute with ⊤ and with pullbacks, then J is filtered.

*Proof.* |J| ≃ ⊤ is the case of ⊤. For a span s = (x ← j → y) take the families x ↓ J → j ↓ J ← y ↓ J. Each has the colimit ⊤, as it has a first object. The pullback is Coc(s). ∎

So the definition is the right one, and there is no need to say "every finite diagram has a cocone".

> **Corollary 3.** Let J be filtered and E → J a family of groupoids.
> 1. The colimit commutes with Ω and with homotopy groups. For a in E over j, Ω(|E|, a) is the colimit over j ↓ J of the loops of the transports of a.
> 2. If the fibres of E are n-truncated, so is |E|.

*Proof.* 1. Colimits over j ↓ J are those over J of the base change, since j ↓ J → J is final: its comma at x is (x ↓ J) ×_J (j ↓ J), whose free groupoid is ⊤ ×_⊤ ⊤ by Theorem 1. Now use Theorem 1 for the paths. 2. By iterated diagonals: |E| is n-truncated iff an iterated diagonal is invertible, and diagonals are pullbacks. ∎

*The sequential case.* For J = (ℕ, ≤) this is the result of `recursive-families-and-sequential-colimits.md`.

> **Corollary 4 (sifted).** If |x ↓ Δ_J| ≃ ⊤ for every object x of J × J, then |E ×_J H| ≃ |E| × |H|.

*Proof.* E ×_J H is the base change of E × H → J × J along the diagonal, and step 2 applies. ∎

*What is not covered.* Colimits of families whose fibres are (∞,1)-categories: the localisation of E at its lifts. By (cells) one needs that the arrows of that localisation are the colimit of the arrows of the fibres. Compactness of a given object of C is a statement about all filtered diagrams, so it can be said of a given diagram only.

## 2. Finality with marks

B is any object, f : A → B any map, and M → B a covariant family with arbitrary fibres. S is a family of arrows of A, and T one of B, with f(S) in T. A section of M over A (a map g : A → M over f) is *S-marked* if it sends the arrows in S to lifts. So S = ∅ gives lax sections, and S = all arrows gives pseudo sections.

*Notation.* f ↓ B → B is the free family on f. Its fibre at b is the comma f ↓ b, with objects (a, u : f a → b). For s : a → a′ in S and u : f a′ → b there is a vertical arrow (a, f s ; u) → (a′, u), whose 2-cell is an identity. These arrows are closed under transport in b. Let **L_S(f)** be f ↓ B localised at all of them.

> **Theorem 5.**
> 1. L_S(f) → B is a family, and its fibre at b is f ↓ b localised at the arrows above.
> 2. S-marked sections of M over A are the maps of families L_S(f) → M, with any parameter on the left.
> 3. Restriction along f, from T-marked sections over B to S-marked sections over A, is an equivalence for all M iff the map (f ↓ b)[S⁻¹] → (B ↓ b)[T⁻¹] is an equivalence for every b in Core(B).

*Proof.* 1 is Proposition B′ of `lost-results-still-wanted.md` with `localisation-of-families.md`, which holds for every base. 2: maps A → M over f are the maps of families f ↓ B → M, by (DJ-sec) and (DJ-uni). The one that belongs to g sends (a, u) to u_! g(a), and the vertical arrow of (s, u) to u_! of the comparison (f s)_! g(a) → g(a′). It is invertible for all u iff g(s) is a lift. 3: By 2 the restriction is composition with L_S(f) → L_T(1_B). It is an equivalence for all M iff this map is, taking for M the two families themselves. By Theorem 1 of `wanted-rows-derivations.md` §2 this is tested over Core(B). ∎

> **Corollary 6.** If T is all arrows of B, L_T(1_B) is B itself. So S-marked sections over A are the pseudo sections over B, for all M, iff **(f ↓ b)[S⁻¹] ≃ ⊤ for all b**.

*Proof.* Maps of families B → M are the sections that send all arrows to lifts. So B and L_T(1_B) represent the same thing. ∎

*For limits and colimits.* For t : B → Z and z in Z, the marked cones with vertex z are the marked sections of the pullback of z ↓ Z along t. So under the condition of 3 the T-marked limit of t and the S-marked limit of f ; t are the same, each existing if the other does. For colimits take b ↓ f and the other variance. These are Theorems 4.2.3.21 and 4.2.3.22 of Loubaton as listed in `wanted-results-literature.md`. I compared with the statement as listed there and not with the source.

*Checks.*
- Groupoid fibres of M: every arrow of f ↓ b may be inverted, and 3 is Theorem 7 of `literature-rows-written-out.md`.
- B = ⟦D¹⟧, f the point 0. With T the arrow, both sides are ⊤ at both points: the limit of t is t(0). With T = ∅ the right side at 1 is B ↓ 1 ≃ ⟦D¹⟧, which is not ⊤: the lax limit of an arrow is not t(0). ✓

## 3. Adjoints of lax transformations

**Adjoints as a property.** Let l : c → d be an arrow of an object Z. A *right adjoint datum* is r : d → c, ε : r ; l → 1, and η, η′ : 1 → l ; r, where η satisfies one triangle law with ε and η′ the other, by cells of type ≡. By Yoneda, η is a right inverse and η′ a left inverse of the transposition along ε. So for given (r, ε) the rest is a property, that ε is universal, and then (r, ε) is unique. So the datum is a property of l. Let ⟦Adj⟧ be the first structure on this list.

(♯) *It is enough to have r, ε, η such that both triangle composites are invertible:* then the transposition has a one-sided inverse on each side, up to invertible cells.

> **Lemma 7.** C/⟦Adj⟧ → C/⟦D¹⟧ is monic, for every C. Likewise for the datum of a left adjoint.

*Proof.* A map is monic iff its diagonal is an equivalence, and by (cells) this is tested on Cell. The cells of C/⟦Adj⟧ of dimension n are the adjoint data in ⟦Dⁿ⟧\C, and those of C/⟦D¹⟧ are the arrows there. By the above the map between them is monic. ∎

An arrow α of A\C is a lax transformation α : A → C/⟦D¹⟧. Its components are the arrows α_a. For h : a → a′ in A it has a 2-cell σ_h between the two ways round the square, and for cells of A of higher dimension it has further mixed cells.

> **Lemma 8 (over an arrow).** Let α be an arrow of ⟦D¹⟧\C with ends l, l′ and mixed cell σ. If l and l′ have right adjoints and σ is invertible, α has a right adjoint. If C has the `grpd_3` datum (C is a 2-category), the converse holds.

*Proof.* *If.* Let ρ have the ends r, r′ and as its mixed cell τ the mate of σ⁻¹. Units and counits at the ends extend to 2-cells of ⟦D¹⟧\C: the 3-cell needed is of type ≡ by the calculus of mates. The two triangle composites are 2-cells of ⟦D¹⟧\C whose ends are identities up to ≡, and whose mixed cells are composites of invertible cells. So they are invertible, and (♯) applies. *Converse.* Restrict the adjunction to the ends. The mixed 3-cells of its unit and counit are invertible, by the datum, and they say that the mate of the cell of ρ is an inverse of σ on both sides. ∎

> **Theorem 9.** Let α be a lax transformation, an arrow of A\C, for any object A.
> 1. *(Any C.)* If α is pseudo, that is, all its mixed cells are invertible, and every component over Core(A) has a right adjoint in C, then α has a right adjoint in A\C.
> 2. *(C a 2-category.)* α has a right adjoint in A\C iff every component has one and every σ_h is invertible.
> 3. *(C a 2-category.)* α has a left adjoint in A\C iff every component has one and the mate of every σ_h is invertible.

*Proof.* α has a right adjoint iff A → C/⟦D¹⟧ lifts to C/⟦Adj⟧. By Lemma 7 the base change A′ → A of C/⟦Adj⟧ is monic. By (cells) it is an equivalence iff every cell of A lifts. So the claim is needed only for A = ⟦Dⁿ⟧, n a variable. This goes by induction on n:

> Q(n): an arrow of ⟦Dⁿ⟧\C that is pseudo and has right adjoints at the points has a right adjoint.

- Q(0) is the hypothesis.
- ⟦Dⁿ⁺¹⟧ is ⟦Dⁿ ⊗ D¹⟧ with its two ends collapsed. So ⟦Dⁿ⁺¹⟧\C is the pullback of ⟦D¹⟧\(⟦Dⁿ⟧\C) → (⟦Dⁿ⟧\C)² ← C². An adjoint datum in a pullback is a compatible triple of data, and data are properties. So an arrow has a right adjoint iff its images in the three objects do. In C they do by hypothesis, in ⟦Dⁿ⟧\C by Q(n). In ⟦D¹⟧\(⟦Dⁿ⟧\C) use Lemma 8 for the object ⟦Dⁿ⟧\C: the ends are covered by Q(n), and the mixed cell is invertible, since its components and its mixed cells are mixed cells of α.

n is a variable of type ℕ and the objects ⟦Dⁿ⟧\C are one family over it, so no quantifier over objects is used. This proves 1. In 2, when C is a 2-category, all mixed cells but the σ_h are invertible by the datum, so 1 gives "if". "Only if" is Lemma 8, restricted along h. In 3, let α have left adjoints at the points and invertible mates. The candidate β has the left adjoints as components and the inverses of the mates as mixed cells. Over an arrow, β has a right adjoint by Lemma 8, and this is α. The passage to Dⁿ is the same as in 1. ∎

- *Which lax.* This is for A\C. For the other function object C/A use the duality that exchanges the sides. Then the cells σ_h point the other way, and 2 and 3 are as stated.
- *Example.* "Doctrinal adjunction": a strong monoidal functor whose underlying functor has a right adjoint has one that is lax monoidal, and a lax monoidal functor has a right adjoint among the lax monoidal functors only if it is strong.
- *For general C* the converse in 2 is not claimed. The mixed 3-cells of the unit and the counit are then directed, and they make σ_h an adjoint 2-cell where above they make it invertible. *Expected:* α has a right adjoint iff its components do and every mixed cell is an adjoint in a suitable sense. Not needed by a row.

*Literature.* Haugseng, *On lax transformations, adjunctions, and monads in (∞,2)-categories*, Theorem 4.6, as listed.

## 4. Recognition

> **Definition.** An *E_n-monoid* is a pointed object Z that is an (∞,n)-category with "one k-cell for each k < n": the point is merely every object, and in each iterated hom at the point below dimension n the identity is merely every object. Its *underlying groupoid* is the n-fold hom ΩⁿZ of Z at the point. It is *grouplike* if every element of ΩⁿZ has an inverse for composition.

For n = 1 and ΩZ a set this is BM of `wanted-rows-second-batch.md` §1.

> **Theorem 10.** Taking Z as it is, grouplike E_n-monoids are the pointed (n−1)-connected groupoids. So a pointed groupoid X is the underlying groupoid of a grouplike E_n-monoid iff it is ΩⁿY for a pointed Y, and Y can be taken (n−1)-connected, and is then determined by the E_n-monoid.

*Proof.* Let Z be grouplike.
1. An n-cell of Z between any two parallel (n−1)-cells is merely, after identification of its boundary with the point, an element of ΩⁿZ. So it is invertible, as being invertible is a property.
2. By descending induction on k, every k-cell of Z with k ≥ 1 is invertible: for k < n it is merely an identity. Cells above n are invertible, as Z is an (∞,n)-category.
3. By (cells) Z → [⟦D¹⟧, Z] is an equivalence, so Z is a groupoid. "One k-cell for k < n" says that it is (n−1)-connected.

Conversely a pointed (n−1)-connected groupoid is such a Z, and its n-cells are invertible. For a pointed groupoid Y, ΩⁿY is ΩⁿY′ for the fibre Y′ of Y → ‖Y‖_{n−1}. ∎

*What this does not say.* That such a Z is the same as a groupoid with an action of the little cubes operad. That is a comparison of two definitions, and the second is not at hand (E14).

## 5. Lax twisted field theories

In E10 the field theories with values in C are maps out of the free symmetric monoidal n-category with duals F on a given list of generators. This presupposes a definition of symmetric monoidal n-categories, n fixed, by finitely many operations Cᵐ → C and cells of type ≡.

> **Proposition 11.** Let C be a symmetric monoidal n-category in this sense. Then C/⟦D¹⟧ and ⟦D¹⟧\C have the structure pointwise. If they are n-categories, then lax natural transformations between field theories that respect the symmetric monoidal structure are the maps F → C/⟦D¹⟧ (respectively F → ⟦D¹⟧\C) that respect it. So by the universal property of F they are classified by the fully dualisable objects of the object of lax arrows.

*Proof.* –/⟦D¹⟧ is a last structure in its target. So it preserves products, maps, and cells of type ≡ between maps, and carries operations and laws over. A transformation is an arrow of F\C, a multimap (F, ⟦D¹⟧ ▸ C), a map F → C/⟦D¹⟧. The rest is the universal property. ∎

- ⟦D¹⟧\C is an n-category by the datum. For C/⟦D¹⟧ this is Proposition D of `groupoid-on-the-right.md`, which is proved at n = 1 (`literature-rows-written-out.md`, Corollary 12) and for n ≥ 2 has the gap D-1, with a partial repair in `proposition-d-by-induction.md`.
- *Example, n = 1.* An object of the arrow category is an arrow x → y of C. As C is a 1-category, it is dualisable iff x, y are and the arrow is invertible.

## 6. The rows that stay unknown

| Row | State |
|---|---|
| B33, additivity and localisation in K-theory | *Correction to [`blakers-massey-and-pi4.md`](blakers-massey-and-pi4.md) §6:* this does not wait for item D. A simplicial groupoid is a family over the opposite of the simplex category, and its realisation is the free groupoid on the total object. Realisation commutes with products by Corollary 4, once the simplex category is shown to be sifted. The known proofs of additivity use Theorem A for such families, which is at hand. *Since then:* additivity is derived in another way, with Span(C) as an object ([`k-theory-additivity.md`](k-theory-additivity.md)). Localisation is open |
| D34, squares | which families of squares come from an object: item D |
| E14, additivity | for the definition of §4 it says nothing: an E_{m+n}-monoid is an m-fold delooping of an n-fold one by definition. The content is the comparison with the operad, which has no finite definition here |
| E22, Tannaka | *A case.* If U : M → Z is represented by an object m of M, then the endomorphisms of U are U(m), by Yoneda. So a ring is recovered from the forgetful functor on any full category of its modules that contains the ring. *Missing:* the case of finite dimensional comodules, where U is not represented and one needs that a comodule is a filtered union of finite ones (Theorem 1 is what that uses), and the recognition theorem |
| H3, opetopic types | the definition is by families at every stage, whose object needs a universe. For a given object it is item D again |

## 7. To be read

1. §1, steps 1 to 3 of Theorem 1 (the variance of Theorems A and B), and Corollary 3, part 1.
2. §2, Theorem 5, parts 1 and 2, for a base that is not an (∞,1)-category.
3. §3: (♯), Lemma 8, and the step from Dⁿ to Dⁿ⁺¹ in Theorem 9.
4. §4, step 1.
