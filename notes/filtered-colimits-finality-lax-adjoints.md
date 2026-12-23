# Filtered colimits, finality for lax colimits, adjoints of lax transformations, recognition

*2026-12-23, ledger S125 item H, second part. By "Check the strict inner interchange proof". Argument level, **read** (`reviews/filtered-colimits-finality-lax-adjoints-check-2026-12-23.md`): the derivations hold, and the repairs asked for (A-1 to A-3, F-1, M-1, M-2, T-1, R-1) are made. Theorem 12 in §5, part 3 of Theorem 9 and §3.1 were read afterwards (`reviews/k-theory-additivity-and-repairs-check-2026-12-23.md`), and §3.1 was corrected there. "f then g" is the order of composition, written f ; g.*

## 0. Outcome

| Row of [`wanted-results-literature-compared.md`](wanted-results-literature-compared.md) | Answer |
|---|---|
| B26, filtered colimits commute with finite limits | **derived** for families of groupoids, §1, with a definition of "filtered" that is one finite condition. It is a case of Quillen's Theorem B. Ind(C) needs a universe |
| D5, finality for lax colimits | **derived** for every base and all marks, §2: the condition implies that the limits agree. The converse is derived for families, not for functors alone |
| D8, adjoints of lax transformations | **derived** for targets that are 2-categories, §3. For a pseudo transformation into any object the adjoint exists |
| D9, right adjoints against left adjoints | **derived** for a 2-category as target, §§3.1 to 3.3, as an equivalence of 2-categories (read) |
| E15, recognition | **derived for the definition by deloopings**, §4. This is weaker than the theorem about algebras over an operad, which is unknown with E14 |
| E11, lax twisted field theories | **derived**, §5, for a free F as in E10 and C an N-category, N ≥ n + 1: they are the n-dualisable objects of the object of lax arrows. That these are the arrows that are n times adjunctible is derived for n = 1 |
| B33, D34, E14, E22, H3 | unknown when this was written, §6. B33 and D34 are derived since ([`k-theory-additivity.md`](k-theory-additivity.md), [`objects-from-their-squares.md`](objects-from-their-squares.md)). Corrected there: B33 does not wait for "an object from its homs" |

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

*Proof.* 1. Colimits over j ↓ J are those over J of the base change, since j ↓ J → J is final: its comma at x is (x ↓ J) ×_J (j ↓ J), whose free groupoid is ⊤ ×_⊤ ⊤ by Theorem 1. Now use Theorem 1 over j ↓ J for the paths. It applies: a completion in j ↓ J of a span under k is a completion of it in J, since the arrow from j to the new object is determined. So the categories Coc are the same. 2. By iterated diagonals: |E| is n-truncated iff an iterated diagonal is invertible, and diagonals are pullbacks. ∎

*The sequential case.* For J = (ℕ, ≤) this is the result of `recursive-families-and-sequential-colimits.md`.

> **Corollary 4 (sifted).** If |x ↓ Δ_J| ≃ ⊤ for every object x of J × J, then |E ×_J H| ≃ |E| × |H|.

*Proof.* E ×_J H is the base change of E × H → J × J along the diagonal, and step 2 applies. ∎

*What is not covered.* Colimits of families whose fibres are (∞,1)-categories: the localisation of E at its lifts. By (cells) one needs that the arrows of that localisation are the colimit of the arrows of the fibres. Compactness of a given object of C is a statement about all filtered diagrams, so it can be said of a given diagram only.

## 2. Finality with marks

B is any object, f : A → B any map, and M → B a covariant family with arbitrary fibres. S is an object with an arrow s : a₀ → a₁ between two maps S → A, and T one over B, with a map S → T over f. *S need not be a groupoid* (M-1 of the reading): "g sends S to lifts" says that g(s) is a lift as a cell between maps out of S, and localising at S inverts the lax cell over S, with all its cells y ⊗ s. "All arrows" is S := [⟦D¹⟧, A] with its universal arrow. A family of k-cells to be marked is also such an S, with ⟦Dᵏ⁻¹⟧ as a factor, since a k-cell is an arrow between maps out of ⟦Dᵏ⁻¹⟧. A section of M over A (a map g : A → M over f) is *S-marked* if it sends the arrows in S to lifts. So S = ∅ gives lax sections, and S = all arrows gives pseudo sections.

*Notation.* f ↓ B → B is the free family on f. Its fibre at b is the comma f ↓ b, with objects (a, u : f a → b). For s : a → a′ in S and u : f a′ → b there is a vertical arrow (a, f s ; u) → (a′, u), whose 2-cell is an identity. These arrows are closed under transport in b. Let **L_S(f)** be f ↓ B localised at all of them.

> **Theorem 5.**
> 1. L_S(f) → B is a family, and its fibre at b is f ↓ b localised at the arrows above.
> 2. S-marked sections of M over A are the maps of families L_S(f) → M, with any parameter on the left.
> 3. Restriction along f, from T-marked sections over B to S-marked sections over A, is an equivalence for all M iff the map (f ↓ b)[S⁻¹] → (B ↓ b)[T⁻¹] is an equivalence for every b in Core(B).

*Proof.* 1 is Proposition B′ of `lost-results-still-wanted.md` with `localisation-of-families.md`, which holds for every base. 2: maps A → M over f are the maps of families f ↓ B → M, by (DJ-sec) and (DJ-uni). The one that belongs to g sends (a, u) to u_! g(a), and the vertical arrow of (s, u) to u_! of the comparison (f s)_! g(a) → g(a′). It is invertible for all u iff g(s) is a lift. 3: By 2 the restriction is composition with L_S(f) → L_T(1_B). It is an equivalence for all M iff this map is, taking for M the two families themselves. By Theorem 1 of `wanted-rows-derivations.md` §2 this is tested over Core(B). ∎

> **Corollary 6.** If T is all arrows of B, L_T(1_B) is B itself. So S-marked sections over A are the pseudo sections over B, for all M, iff **(f ↓ b)[S⁻¹] ≃ ⊤ for all b**.

*Proof.* Maps of families B → M are the sections that send all arrows to lifts. So B and L_T(1_B) represent the same thing. ∎

*For limits and colimits.* For t : B → Z and z in Z, the marked cones with vertex z are the marked sections of the pullback of z ↓ Z along t. So under the condition of 3 the T-marked limit of t and the S-marked limit of f ; t are the same, each existing if the other does. For colimits take b ↓ f and the other variance. These are Theorems 4.2.3.21 and 4.2.3.22 of Loubaton as listed in `wanted-results-literature.md`. The reader compared with the source ([arXiv:2406.05425](https://arxiv.org/abs/2406.05425)): the condition is the same, and there it is an "iff" for functors.

*Checks.*
- *Why S is not a set of arrows.* Let B = ⟦D²⟧, f = 1, and mark the two arrows u, u′ : 0 → 1 only. A section sends u and u′ to lifts and may send the 2-cell u → u′ to a directed cell. So it need not be a map of families B → M, and Corollary 6 fails for this T. With T := [⟦D¹⟧, B] it holds.
- *The converse for functors.* 3 is an "iff" for all families M. That the condition follows if the *limits of functors* B → Z agree is not derived. The usual proof takes a universe for Z.
- Groupoid fibres of M: every arrow of f ↓ b may be inverted, and 3 is Theorem 7 of `literature-rows-written-out.md`.
- B = ⟦D¹⟧, f the point 0. With T the arrow, both sides are ⊤ at both points: the limit of t is t(0). With T = ∅ the right side at 1 is B ↓ 1 ≃ ⟦D¹⟧, which is not ⊤: the lax limit of an arrow is not t(0). ✓

## 3. Adjoints of lax transformations

**Adjoints as a property.** Let l : c → d be an arrow of an object Z. A *right adjoint datum* is r : d → c, ε : r ; l → 1, and η, η′ : 1 → l ; r, where η satisfies one triangle law with ε and η′ the other, by cells of type ≡. By Yoneda, η is a right inverse and η′ a left inverse of the transposition along ε. So for given (r, ε) the rest is a property, that ε is universal, and then (r, ε) is unique. So the datum is a property of l. Let ⟦Adj⟧ be the first structure on this list.

(♯) *It is enough to have r, ε, η such that both triangle composites are invertible:* then the transposition has a one-sided inverse on each side, up to invertible cells.

> **Lemma 7.** C/⟦Adj⟧ → C/⟦D¹⟧ is monic, for every C. Likewise for the datum of a left adjoint.

*Proof.* A map is monic iff its diagonal is an equivalence, and by (cells) this is tested on Cell. The cells of C/⟦Adj⟧ of dimension n are the adjoint data in ⟦Dⁿ⟧\C, and those of C/⟦D¹⟧ are the arrows there. By the above the map between them is monic. ∎

An arrow α of A\C is a lax transformation α : A → C/⟦D¹⟧. Its components are the arrows α_a. For h : a → a′ in A it has a 2-cell σ_h between the two ways round the square, and for cells of A of higher dimension it has further mixed cells.

> **Lemma 8 (over an arrow).** Let α be an arrow of ⟦D¹⟧\C with ends l, l′ and mixed cell σ. If l and l′ have right adjoints and σ is invertible, α has a right adjoint. If C has the `grpd_3` datum (C is a 2-category), the converse holds. The same for a family Z → V of objects over a groupoid V in place of C, with the arrow objects taken in the fibres.

*Proof.* *If.* Let ρ have the ends r, r′ and as its mixed cell τ the mate of σ⁻¹. Units and counits at the ends extend to 2-cells of ⟦D¹⟧\C: the 3-cell needed is of type ≡ by the calculus of mates. The two triangle composites are 2-cells of ⟦D¹⟧\C whose ends are identities up to ≡, and whose mixed cells are composites of invertible cells. So they are invertible, and (♯) applies. *Converse.* Restrict the adjunction to the ends. The mixed 3-cells of its unit and counit are invertible, by the datum, and they say that the mate of the cell of ρ is an inverse of σ on both sides. ∎

> **Theorem 9.** Let α be a lax transformation, an arrow of A\C, for any object A.
> 1. *(Any C.)* If α is pseudo, that is, all its mixed cells are invertible, and every component over Core(A) has a right adjoint in C, then α has a right adjoint in A\C.
> 2. *(C a 2-category.)* α has a right adjoint in A\C iff every component has one and every σ_h is invertible.
> 3. *(C a 2-category.)* α has a left adjoint in A\C iff every component has one and the mate of every σ_h is invertible.

*Proof.* α has a right adjoint iff A → C/⟦D¹⟧ lifts to C/⟦Adj⟧. By Lemma 7 the base change A′ → A of C/⟦Adj⟧ is monic. By (cells) it is an equivalence iff every cell of A lifts. So the claim is needed only for A = ⟦Dⁿ⟧, n a variable. This goes by induction on n:

> Q(n): an arrow of ⟦Dⁿ⟧\C that is pseudo and has right adjoints at the points has a right adjoint.

- Q(0) is the hypothesis.
- ⟦Dⁿ⁺¹⟧ is ⟦Dⁿ ⊗ D¹⟧ with its two ends collapsed. So ⟦Dⁿ⁺¹⟧\C is the pullback of ⟦D¹⟧\(⟦Dⁿ⟧\C) → (⟦Dⁿ⟧\C)² ← C². An adjoint datum in a pullback is a compatible triple of data, and data are properties. So an arrow has a right adjoint iff its images in the three objects do. In C they do by hypothesis, in ⟦Dⁿ⟧\C by Q(n). In ⟦D¹⟧\(⟦Dⁿ⟧\C) use Lemma 8 for the object ⟦Dⁿ⟧\C: the ends are covered by Q(n), and the mixed cell is invertible, since its components and its mixed cells are mixed cells of α.

n is a variable of type ℕ and the objects ⟦Dⁿ⟧\C are one family over it, so no quantifier over objects is used. The step uses Lemma 8 for this family, with V := ℕ. So Q is a monic family over ℕ with a section by induction, and this gives the one map over ℕ that (cells) asks for. This proves 1. In 2, when C is a 2-category, all mixed cells but the σ_h are invertible by the datum, so 1 gives "if". "Only if" is Lemma 8, restricted along h.

*Part 3, "if".* The induction is on:

> Q′(n): an arrow of ⟦Dⁿ⟧\C with left adjoints at the points and invertible mates over the arrows of ⟦Dⁿ⟧ has a left adjoint.

Lemma 8 has a version for left adjoints: an arrow of ⟦D¹⟧\Z whose ends have left adjoints l, l′, and whose mixed cell σ has an invertible mate, has a left adjoint. Its mixed cell is the inverse of the mate, and the proof is the same. In the step from n to n + 1 take Z := ⟦Dⁿ⟧\C. The ends are covered by Q′(n). The mate of σ is a 2-cell of ⟦Dⁿ⟧\C. Its components are the mates over arrows, which are invertible, and its mixed cells have dimension 3 or more, so they are invertible as C is a 2-category. So the mate is invertible.

*Part 3, "only if".* Let β be a left adjoint of α. Then α is a right adjoint of β, so by 2 the cells of β are invertible. The cells of α are the mates of their inverses, so the mates of the cells of α are the inverses of the cells of β. ∎

- *Which lax.* This is for A\C. **In C/A parts 2 and 3 change places** (corrected, A-1 of the reading): α has a left adjoint iff every component has one and every σ_h is invertible, and a right adjoint iff every component has one and the mate of every σ_h is invertible. The dualities that exchange the sides of ⊗ reverse 1-cells or 2-cells and not both, so they exchange left and right adjoints too.
- *Example.* "Doctrinal adjunction": a strong monoidal functor whose underlying functor has a right adjoint has one that is lax monoidal, and a lax monoidal functor has a right adjoint among the lax monoidal functors only if it is strong.
- *For general C* the converse in 2 is not claimed. For one arrow of ⟦D¹⟧\C the general statement is Lemma 8′ of §5.1. The mixed 3-cells of the unit and the counit are then directed, and they make σ_h an adjoint 2-cell where above they make it invertible. *Expected:* α has a right adjoint iff its components do and every mixed cell is an adjoint in a suitable sense. Not needed by a row.

*Literature.* Theorem B of [arXiv:2404.03971](https://arxiv.org/abs/2404.03971) (Abellán, Gagna, Haugseng) has 2 and 3. Theorem 4.6 of Haugseng, *On lax transformations, adjunctions, and monads in (∞,2)-categories*, has the halves with invertible squares.

### 3.1 Right adjoints on one side, left adjoints on the other (row D9)

*Read, and the orientation corrected by the reader (O-1 of `reviews/k-theory-additivity-and-repairs-check-2026-12-23.md`).* C is a 2-category (`grpd_3`). Write I for ⟦D¹⟧. A map W → I\C is a family l of arrows with W on the right of I, and a map W → C/I is a family r with W on the left of I. So their squares over an arrow of W are lax in opposite directions. For l_w : x_w → y_w and r_w : y_w → x_w, and w → w′ sent to h : x → x′ and k : y → y′,
```
σ :  h ; l′  →  l ; k            τ :  r ; h  →  k ; r′ .
```
These are the oplax and the lax square of `conventions.md` §3.1: the Gray cell goes from "second factor first" to "first factor first".

**One object over both.** Let E be the last structure with an entry θ : (I, W, I ▸ C), written θ(i, w, j), that is constant along the edges i = 0 and j = 1:
- at j = 0 it is l : (I, W ▸ C), an arrow x_w → y_w,
- at i = 1 it is r : (W, I ▸ C), an arrow y_w → x_w,
- at i = 0 and at j = 1 it is x_w.

At a point w the square θ(–, w, –) is a cell from "j, then i" to "i, then j", so it is **η : 1 → l ; r**. Over an arrow w → w′ it is a 3-cell between two composites h → l ; k ; r′, and it is invertible as C is a 2-category:
```
(h η′) · (σ r′)   ≡   (η h) · (l τ) .                                                    (∗)
```
Let E° be the full sub-object of E on the points where η is the unit of an adjunction l ⊣ r. Let L° be the full sub-object of I\C on the arrows that are left adjoints, and R° that of C/I on the arrows that are right adjoints.

> **Theorem 13.** E° → L° and E° → R° are equivalences, over C × C. So for every A, the lax transformations A → C/I whose components are right adjoints are the same as the oplax transformations A → I\C, in the opposite direction, whose components are left adjoints. The component at a goes to its adjoint, and the square τ to its mate σ.

*Proof.* All three objects have the `grpd_3` datum. For I\C this is clear, for C/I it is Lemma D1 of `groupoid-on-the-right.md` §9, and for E it is both, with limits. So by (cells) it is enough to look at cells of dimension 0, 1 and 2, over groupoids V.
- *Points.* Given l with a right adjoint, (r, η) is unique, by the first paragraph of §3. The same given r.
- *Arrows.* Given the points at both ends and h, k. Transposition along η, u ↦ (η h) · (l u), is an equivalence from the cells r ; h → k ; r′ to the cells h → l ; k ; r′. Transposition along η′, u ↦ (h η′) · (u r′), is one from the cells h ; l′ → l ; k to the same. So for given σ the pairs (τ, ∗) form a contractible object, and for given τ the pairs (σ, ∗) do.
- *2-cells.* A 2-cell of I\C between (h, k, σ) and (h̃, k̃, σ̃) is a pair of 2-cells h → h̃ and k → k̃ with a path between two cells h ; l′ → l ; k̃. For C/I it is the same pair with a path between two cells r ; h → k̃ ; r′. A 2-cell of E is the pair with both paths and a relation between their images among the cells h → l ; k̃ ; r′. As the transpositions are equivalences, they are so on paths. So each path determines the other with the relation, uniquely.

The full sub-objects have the cells of dimension 1 and 2 of the whole objects. So both maps are equivalences on cells. ∎

- *No interchange is used but that inside C,* where C1 holds. The counterexample to C1 for lax cells (`reviews/literature-rows-check-2026-12-23.md` §2) is about lax cells between maps and does not apply.
- *Composites.* The mate of a pasting of two squares is the pasting of the mates, by uniqueness in (∗). So the correspondence respects composition of transformations. That the two are equivalent as objects, with transformations as arrows, is §3.2.
- *The remaining pair.* Left adjoints in C/I and right adjoints in I\C have no mates in general: there the squares have to be invertible, as in part 2 of Theorem 9. That right adjoints in C/I do have mates is what part 3 uses.
- *Literature.* This is the correspondence on objects and arrows of Theorem 4.3.6 of [arXiv:2404.03971](https://arxiv.org/abs/2404.03971), "lax with right adjoints ≃ oplax with left adjoints, with 1-cells and 2-cells reversed". Theirs is an equivalence of (∞,2)-categories.

### 3.2 The same for whole objects

*Read (`reviews/mates-as-an-equivalence-check-2026-12-23.md`): it holds, given that the E_m of step 2 form one family over Δ (N-1 there). That is [`fibrewise-tensor.md`](fibrewise-tensor.md) §3, by its Theorem T, read (`reviews/fibrewise-tensor-check-2026-12-23.md`).* C is a 2-category and A any object. Let **Lax(A, C)ʳ** have the maps A → C as objects and the lax transformations whose components are right adjoints as arrows, and let **Oplax(A, C)ˡ** have the oplax transformations whose components are left adjoints. Here both are (∞,1)-categories: their 2-cells are the invertible modifications.

> **Theorem 14.** Lax(A, C)ʳ ≃ (Oplax(A, C)ˡ)ᵒᵖ, by the identity on objects and the adjoint of each component on arrows.

*Proof.* By Theorem B of `objects-from-homs.md` a category is made from its groupoids of chains, a Segal family over Δ. So it is enough to give an equivalence of the two families of chains, natural over Δ.

1. *Chains.* [m] is glued from m arrows, and ⊗ preserves this. So a chain of m lax transformations is a map A → C/[m]ᵒᵖ, and a chain of m oplax ones is a map A → [m]\C. Write R_m for the locus of C/[m]ᵒᵖ on the chains of right adjoints c_m → … → c₀, and L_m for that of [m]\C on the chains of left adjoints c₀ → … → c_m. Then R_m ≃ R₁ ×_C … ×_C R₁, and the same for L_m. The chain is written backwards in R_m, which is the "op".
2. *One object over both, for all m at once.* Let E_m be the last structure with an entry θ : ([m], W, [m]ᵒᵖ ▸ C), written θ(i, w, j), such that
   - θ inverts the arrows in i from (i, j) to (i′, j) when i ≥ j, and the arrows in j from (i, j) to (i, j′) when j′ ≥ i;
   - at a point w, the square of i < i′ and j = i′ → j′ = i is the unit of an adjunction, for all i < i′.

   So the value at (i, j) is c_{min(i, j)}. For m = 1 this is E° of §3.1.
3. *Naturality.* Let φ : [k] → [m] be monotone. Then φ(min(i, j)) = min(φ i, φ j), so restriction along φ in both places sends inverted arrows to inverted ones. A square of units goes to a square of units, or to a square with all arrows inverted if φ i = φ i′. So E_• is a family over Δ. The two maps out of it:
   - to L: restrict to the pairs i ≤ j. There the arrows in j are inverted, so what is left is the chain i ↦ θ(i, w, j) for any j ≥ i. The pairs i ≤ j are respected by φ, so this is natural. *Restriction to j = m would not be, since φ need not keep the last element.*
   - to R: restrict to the pairs i ≥ j, in the same way.
4. *E_• is Segal.* For m = 2, [2] ⊗ W ⊗ [2]ᵒᵖ is glued from four squares over W. Two of them are the squares of units of the two adjunctions. In the third all arrows in j are inverted, and in the fourth all arrows in i. A cell that is inverted in one direction is a map out of ⟦D¹⟧ ⊗ W, or W ⊗ ⟦D¹⟧, so these two are determined by an edge that they share with a square of units. The condition on the pair 0 < 2 holds then: its square is the pasting of the two units, which is the unit of the composite adjunction. So E₂ ≃ E₁ ×_C E₁, and in the same way for every m.
5. *Conclusion.* E_m → L_m and E_m → R_m are equivalences for m = 0, where all three are C, and for m = 1, by Theorem 13. All three are Segal, so they are equivalences for every m. Taking maps out of A gives the equivalence of the families of chains, and Theorem B the equivalence of the categories. The groupoid of objects is that of the maps A → C on both sides: an invertible lax transformation is |c| for a cell c : F ≡ G, and its components are adjoints, so X₀ is complete already. ∎

*With all modifications as 2-cells:* §3.3.

### 3.3 With all modifications as 2-cells

*2026-12-23. Read (`reviews/mates-with-modifications-and-span-fibres-check-2026-12-23.md`): it holds. The duals were corrected there (O-2), and the comparison of families over Δ in step 4 was added (O-3) and is read too. This is Theorem 4.3.6 of [arXiv:2404.03971](https://arxiv.org/abs/2404.03971).* C is a 2-category and A any object. Now Lax(A, C)ʳ is L_S for L := A\C and S the arrows whose components are right adjoints, and Oplax(A, C)ˡ is L_S for L := C/A and S the arrows whose components are left adjoints (Theorem A of `objects-from-homs.md`). Their 2-cells are all modifications.

**The two duals.** The nerve of a 2-category P is n ↦ P/[n], with the vertices in Core(P): its W-points are maps from W ⊗ [n], with W *before* the chain (`segal-families-by-modules.md` §4). By Theorem C of [`segal-families-by-modules.md`](segal-families-by-modules.md) there are also
- **Pᵒᵖ**, the object of the Segal family n ↦ P/[n]ᵒᵖ. Its arrows x → y are the arrows y → x of P, and its 2-cells are those of P.
- **Pᶜᵒ**, the object of the Segal family n ↦ [n]\P, with W *after* the chain. The square of [n] ⊗ W runs against that of W ⊗ [n], so its arrows are those of P, and its 2-cells are those of P backwards.

> **Theorem 15.** (Lax(A, C)ʳ)ᵒᵖ ≃ (Oplax(A, C)ˡ)ᶜᵒ, by the identity on objects, the adjoint of each component on arrows, and mates on modifications. So Lax(A, C)ʳ is Oplax(A, C)ˡ with 1-cells and 2-cells reversed.

*Proof.* Let G be the groupoid of maps A → C. By Theorems C and D of the module note it is enough to give an equivalence of the two nerves over Δ, with vertices in G. Take L_n, R_n and E_n as in §3.2.
1. *The nerve of (Oplax(A, C)ˡ)ᶜᵒ.* A map W → [n]\(C/A) is a map [n] ⊗ W ⊗ A → C, that is W ⊗ A → [n]\C. So the W-points of the nerve over (F₀, …, F_n) in Gⁿ⁺¹ are the maps W ⊗ A → L_n over (F_i) : A → Cⁿ⁺¹.
2. *The nerve of (Lax(A, C)ʳ)ᵒᵖ.* A map W → (A\C)/[n]ᵒᵖ is a map A ⊗ W ⊗ [n]ᵒᵖ → C, that is A ⊗ W → C/[n]ᵒᵖ. So the W-points over (F_i) are the maps A ⊗ W → R_n over (F_i).
3. *The order of A and W does not matter here.* In 1 and 2 the mixed cells of W and A lie over degenerate cells of Cⁿ⁺¹. A 2-cell of [n]\C over a pair of 2-cells of the vertices is a path between 2-cells of C, since C is a 2-category. So a 2-cell of L_n over invertible 2-cells is invertible, and all cells of dimension 3 or more are invertible anyway. The same holds for R_n. So the mixed cells are inverted, and by (prod) the points of 1 are the maps W × A → L_n over (F_i), and those of 2 are the maps A × W → R_n over (F_i).
4. *Comparison.* By §3.2, L_n ← E_n → R_n are equivalences over Cⁿ⁺¹. So for each n the categories of 1 and 2 are equivalent, both to W ↦ {maps A × W → E_n over (F_i)}. It is left to do this over Δ (added after O-3 of the reading, read).
   - *Groupoids over Δ × Δ.* Take W := [p]. Theorem T of `fibrewise-tensor.md`, used twice, gives a family over Δ × Δ × Δ with the fibres [m] ⊗ ([p] × A) ⊗ [n]ᵒᵖ. Restrict it to m = n. Corollary 2 there and its staircases give, as for Theorem 14, a contravariant family E_{n,p} of groupoids over Δ × Δ, with maps to L_{n,p} and R_{n,p}, the chains of length p in the categories X_n of 1 and Y_n of 2. They are equivalences by §3.2 at each p. So L_{n,p} ≃ R_{n,p} over Δ × Δ.
   - *Back to categories.* X and Y are families of (∞,1)-categories over Δ, as they are nerves of objects. Let Z → Δ be the family with the fibre at n the pairs of a p, a chain in L_{n,p} and a vertex of [p]. The value of the chain at the vertex is a map Z → X of families over Δ. It inverts the class w of the arrows that keep the value at the vertex, that is, the changes of p. This class is kept by the transport in n, so by Proposition B′ (`localisation-of-families.md`) Z[w⁻¹] is a family with the fibres Z_n[w⁻¹]. By Theorem B of `objects-from-homs.md` each Z_n[w⁻¹] → X_n is an equivalence. So Z[w⁻¹] ≃ X over Δ. The same with R and Y. As the two families Z are equivalent, X ≃ Y over Δ. ∎

- *Why Theorem 13 already had the 2-cells.* Its equivalences E° → L° and E° → R° are of objects. A vertical arrow of L° over fixed ends is a cell l′ → l and one of R° is a cell r → r′. So the reversal of modifications is in the step from I ⊗ W to W ⊗ I.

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

> **Proposition 11.** Fix N ≥ n + 1, and a definition of symmetric monoidal N-categories by finitely many operations. Let F be the free one on given n-dualisable generators, and let C be any symmetric monoidal N-category. Then C/⟦D¹⟧ and ⟦D¹⟧\C have the structure pointwise, and lax natural transformations between maps F → C that respect the structure are the maps F → C/⟦D¹⟧ (respectively F → ⟦D¹⟧\C) that respect it. So they are classified by the n-dualisable objects of the object of lax arrows.

*Proof.* –/⟦D¹⟧ is a last structure in its target. So it preserves products, maps, and cells of type ≡ between maps, and carries operations and laws over. A transformation is an arrow of F\C, a multimap (F, ⟦D¹⟧ ▸ C), a map F → C/⟦D¹⟧. The rest is the universal property of F, which as a first structure it has for every C. ∎

- *Corrected (T-1 of the reading).* The first version took C an n-category. Then every such transformation is invertible, so C should have dimension n + 1 at least. That C/⟦D¹⟧ is an N-category again is Lemma D1 of `groupoid-on-the-right.md` §9, for one factor ⟦D¹⟧. Proposition D there is not used. *N is fixed* since the definition of the structure is a finite list for each N (T-3 of the second reading).

> **Theorem 12 (n = 1).** An object of ⟦D¹⟧\C, that is, an arrow f : x → y of C, is dualisable iff x and y are dualisable and f has a right adjoint. In C/⟦D¹⟧ it is the same with a left adjoint.

*Proof.* A dual of f consists of an arrow g : x\* → y\*, where x\* and y\* are duals of x and y as the restrictions to the ends, and two lax squares, for the evaluations and the coevaluations:
```
ev_x → (g ⊗ f) ; ev_y      and      coev_x ; (f ⊗ g) → coev_y .
```
Let g′ : y → x be the transpose of g. Under the dualities of x and y the two cells are the same as η : 1_x → f ; g′ and ε : g′ ; f → 1_y. The two zigzag laws are cells of type ≡ in ⟦D¹⟧\C. At the ends they are those of x and y, and their mixed parts are the two triangle laws for η and ε, one for f and one for g′ after transposition. So a dual gives an adjunction f ⊣ g′. Conversely, from an adjunction the two squares are defined, and the zigzag composites are arrows of ⟦D¹⟧\C that are identities at the ends, up to ≡, with an invertible mixed cell. So they are invertible, and as in (♯) this is enough for a duality. For C/⟦D¹⟧ the squares point the other way. ∎

- *Example.* If C is a 1-category, an arrow with an adjoint is invertible, so the twisted theories are the isomorphisms.
- *Every n:* §5.1, which was T-2 of the reading.

### 5.1 Every n

*2026-12-23, **read** with §5.2 (`reviews/lax-arrows-n-dualisable-reading-2026-12-23.md`): Lemmas 8′, 8″ and Theorem 12′ hold, with the sides right, and Theorem 12′ is JFS Theorem 7.6 at j = 1 (⟦D¹⟧\C is their C→). Part 2 should cite Proposition 17 in its left-handed form (L-1). This closes T-2 of the reading. n is a numeral, as in Proposition 11.*

**Definitions.** A k-cell is *once right adjunctible* if it has a right adjoint. It is *n times right adjunctible* if it has a right adjoint and the unit and the counit are n − 1 times right adjunctible. Adjoints are unique, so this is a property, and equivalences on homs preserve and reflect it. An object X is *n-dualisable* if it has a dual and ev_X and coev_X are n − 1 times right adjunctible. The usual definition asks for adjoints on both sides at each level. The two agree by Corollary 7.12 of Johnson-Freyd and Scheimbauer ([arXiv:1502.06526](https://arxiv.org/abs/1502.06526)); derived in §5.2.

Let H be an object and P → H ← Q two maps. Let **P ↓ Q** be the pullback P ×_H (⟦D¹⟧\H) ×_H Q. An arrow α of it from u₀ to u₁ has ends p and q and a mixed cell α♯ : p ; u₁ ⇒ u₀ ; q in H.

> **Lemma 8′ (Lemma 8 for any C).** α has a right adjoint in P ↓ Q iff p, q and α♯ have right adjoints, in P, Q and the homs of H.

*Proof.* An adjoint datum in a pullback is a compatible triple of data, and data are properties. So take P = Q = H. Restriction to the ends shows that p and q need right adjoints p′, q′. Given these, an arrow ρ : u₁ → u₀ with ends p′, q′ is a cell ρ♯ : p′ ; u₀ ⇒ u₁ ; q′. By transposition along p ⊣ p′ and q ⊣ q′ it is the same as a cell
v : u₀ ; q ⇒ p ; u₁,
against α♯. Transposition is an equivalence of homs, so it also acts on 3-cells:
- a unit 1 → α ; ρ over the units of p and q has as its mixed cell a 3-cell from η_p ; (α ; ρ)♯ to u₀ ; η_q. Its transpose is a 3-cell **v ; α♯ → 1**;
- a counit ρ ; α → 1 over the counits of p and q has as its mixed cell one whose transpose is a 3-cell **1 → α♯ ; v**;
- the two triangle composites in ⟦D¹⟧\H are identities at the ends, up to ≡, and their mixed cells are the triangle composites of these two 3-cells.

So by (♯) the data that make ρ a right adjoint of α are the data α♯ ⊣ v. ∎

*In Lemma 8, C is a 2-category, and there "α♯ has a right adjoint" says that α♯ is invertible.* This is the statement expected at the end of §3 for general C: the mixed cell has to be a left adjoint.

> **Lemma 8″.** For every n, α is n times right adjunctible in P ↓ Q iff p, q and α♯ are.

*Proof.* Induction on n, for all H, P, Q at once. n = 1 is Lemma 8′. For the step let α have a right adjoint. Its unit is an arrow of the hom of P ↓ Q from u₀ to u₀. This hom is again of the form P′ ↓ Q′, over H′ := H(s u₀, t u₀), with P′ and Q′ the homs of P and Q: a W-point of a hom of ⟦D¹⟧\H is a map from ⟦D¹⟧ ⊗ W ⊗ I with the ends of I collapsed, so its mixed part is a map from ⟦D¹⟧ ⊗ W to H′, with W still on the right. So by the hypothesis the unit is n − 1 times right adjunctible iff the units of p and q are and its mixed cell is. By the proof above the mixed cell is the transpose of the counit of α♯ ⊣ v, and transposition is an equivalence of homs. The counit of α gives the unit of α♯ ⊣ v in the same way. ∎

> **Theorem 12′.** Let C be a symmetric monoidal N-category, N ≥ n + 1, and f : x → y an arrow of C.
> 1. As an object of ⟦D¹⟧\C, f is n-dualisable iff x and y are n-dualisable and f is n times right adjunctible.
> 2. As an object of C/⟦D¹⟧ it is n-dualisable iff x and y are and f is n times left adjunctible.

*Proof.* 1. For n = 1 this is Theorem 12. By its proof ev_f is an arrow of ⟦D¹⟧\C with ends ev_x and ev_y, whose mixed cell is the transpose of the unit η of f ⊣ g′, under the dualities of x and y. The mixed cell of coev_f is the transpose of the counit ε. By Lemma 8″, ev_f and coev_f are n − 1 times right adjunctible iff ev_x, ev_y, coev_x, coev_y, η and ε are. This is the statement for n.
2. This is 1 in the mirror of ⊗, which reverses the cells of odd dimension. Of the dimensions k and k + 1 one is odd. So right adjoints of k-cells become left adjoints, for every k. The definition of n-dualisable with left adjoints agrees with the one above by Proposition 17 and its left-handed form, as both say that all adjoints exist. ∎

With Proposition 11: the lax twisted field theories on the free object on one n-dualisable generator, between theories with values x and y, are the arrows x → y that are n times adjunctible, on the side that belongs to the kind of transformation. This is Theorem 7.6 of the paper for objects of the arrow category, by the induction that the reading asked for. *Not covered:* their version for k-morphisms ("higher twists", Corollary 7.7).

### 5.2 Adjoints on one side are enough

*2026-12-23, **read** (`reviews/lax-arrows-n-dualisable-reading-2026-12-23.md`): holds; its left-handed form holds by the same proof. This derives the statement cited in §5.1.*

> **Lemma 16.** Let l ⊣ r with unit η : 1 → l ; r and counit ε : r ; l → 1. If η and ε have right adjoints, then r ⊣ l, with unit ε^R : 1 → r ; l and counit η^R : l ; r → 1.

*Proof.* Whiskering is a functor on homs, so it preserves adjunctions, and the right adjoint of a composite is the composite of the right adjoints in the other order. The right adjoint of the triangle (η l) · (l ε) ≡ 1_l is (l ε^R) · (η^R l) ≡ 1_l, and the same for the triangle at r. These are the triangles of r ⊣ l. ∎

> **Proposition 17.** Let X have a dual, with ev and coev m times right adjunctible. Then ev and coev have all iterated left and right adjoints, and so have the units and counits of these, down to level m. So the one-sided and the two-sided definition of (m + 1)-dualisable agree.

*Proof.* Let m ≥ 1. Write d ∼ e if e is d composed with invertible cells, or whiskered with them. These operations are equivalences of homs, so they carry adjoints to adjoints and units to units, up to ∼.
1. *Level 1.* A dual X\* is a right adjoint X ⊣ X\* in the delooping of C. By Lemma 16, X\* ⊣ X with unit ev^R and counit coev^R. By the symmetry of C, also X\* ⊣ X with unit coev and counit ev, each followed or preceded by the swap. Right adjoints are unique, so there is an invertible S : X → X that carries one to the other. Hence **ev^R ∼ coev and coev^R ∼ ev**.
2. *Next levels.* Let D₁ := {ev, coev}, and let D_{j+1} be the units and counits η_d, ε_d of the adjunctions d ⊣ d^R for d in D_j, j + 1 ≤ m. Claim: each D_j has an involution d ↦ d′ with d^R ∼ d′. For j = 1 this is 1. Suppose it for D_j, and let j + 1 ≤ m. Then η_d and ε_d have right adjoints, and Lemma 16 gives d^R ⊣ d with unit ε_d^R and counit η_d^R. Under d^R ∼ d′ this is the adjunction d′ ⊣ d′^R, as d′^R ∼ d. Hence ε_d^R ∼ η_{d′} and η_d^R ∼ ε_{d′}. So the involution on D_{j+1} exchanges η_d with ε_{d′} and ε_d with η_{d′}.
3. *Conclusion.* For d in D_j, j ≤ m, d ∼ d′^R, and this has the left adjoint d′. So d has a left adjoint, which is ∼ d′, with unit and counit ∼ η_{d′} and ε_{d′}, in D_{j+1}. Its right adjoint is ∼ d′ too. So every iterated adjoint of d, on either side, is ∼ d or ∼ d′, and the units and counits are ∼ elements of D_{j+1}. ∎

*For cells in general this fails to be automatic.* Lemma 16 alone gives left adjoints one level less deep than right ones. The symmetry of C is what closes the gap.

*Literature.* This is the content of Corollary 7.12 of [arXiv:1502.06526](https://arxiv.org/abs/1502.06526). The paper also uses the automorphism S. I saw an outline of its Lemma 7.11, and the induction by the sets D_j is written without it.

## 6. The rows that stay unknown

| Row | State |
|---|---|
| B33, additivity and localisation in K-theory | *Correction to [`blakers-massey-and-pi4.md`](blakers-massey-and-pi4.md) §6:* this does not wait for item D. A simplicial groupoid is a family over the opposite of the simplex category, and its realisation is the free groupoid on the total object. Realisation commutes with products by Corollary 4, once the simplex category is shown to be sifted. The known proofs of additivity use Theorem A for such families, which is at hand. *Since then:* additivity is derived in another way, with Span(C) as an object, and localisation too ([`k-theory-additivity.md`](k-theory-additivity.md)) |
| D34, squares | **Derived since**, by Theorem C of `segal-families-by-modules.md`: [`objects-from-their-squares.md`](objects-from-their-squares.md), read. Theorem B of `objects-from-homs.md` was not enough, since the homs are categories |
| E14, additivity | **Derived since**, for E_n-algebras defined by nested Segal conditions, and these are the E_n-monoids of §4: [`en-algebras-and-additivity.md`](en-algebras-and-additivity.md), read. The comparison with little cubes is open there |
| E22, Tannaka | **Derived since** for abelian categories: [`tannaka-reconstruction.md`](tannaka-reconstruction.md), read. If U : M → Z is represented by an object m of M, the endomorphisms of U are U(m), by Yoneda. The missing step was to reduce to this case one object at a time |
| H3, opetopic types | Theorem B of `objects-from-homs.md` starts from a Segal family over Δ. What is missing here comes before that: *to make a Segal family from an opetopic one*, that is, to choose the simplices from the opetopic cells with all their coherence. One search found no proof of this in the literature. *Since then:* it is true in spaces, by [`opetopic-structures-are-algebras.md`](opetopic-structures-are-algebras.md), unread. [arXiv:2105.00024](https://arxiv.org/abs/2105.00024v1) shows that every type is an ∞-groupoid in this sense in one way, and its abstract claims no comparison for categories. The opetopic models of [arXiv:2001.07924](https://arxiv.org/pdf/2001.07924) are presheaves on free algebras, which for categories are the simplices themselves. After that step Theorem B gives the category. The object of all opetopic types needs a universe |

## 7. To be read

1. §1, steps 1 to 3 of Theorem 1 (the variance of Theorems A and B), and Corollary 3, part 1.
2. §2, Theorem 5, parts 1 and 2, for a base that is not an (∞,1)-category.
3. §3: (♯), Lemma 8, and the step from Dⁿ to Dⁿ⁺¹ in Theorem 9.
4. §4, step 1.

§3.3 is **unread**, above all its step 3. §§5.1 and 5.2 are **read** (`reviews/lax-arrows-n-dualisable-reading-2026-12-23.md`): they hold, including the direction of the two 3-cells in Lemma 8′, the form of the homs in Lemma 8″ and step 2 of Proposition 17.

All of 1 to 4 are read, and so are §3.1, Theorem 12 and part 3 of Theorem 9 (`reviews/k-theory-additivity-and-repairs-check-2026-12-23.md`).
