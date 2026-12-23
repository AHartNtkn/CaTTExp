# Check: the last unread rows of the list of wanted results

*2026-12-23, thread "Find unbiased rules for the kernel", at the coordinator's request. Read: `wanted-results.md` §3.1 (Lemmas 1 and 2) and, in `wanted-results-additions.md`, the rows on adjunctions, mates, limits and Kan extensions in an object, and localisations. Level: paper argument.*

## Verdict

| Row | Verdict |
|---|---|
| Lemma 1, limits and homs | right for limits with entries of type ≡, for A\C and for homs. **For commas and lax limits the proof does not apply;** the statement holds, proof in §1 |
| Lemma 2, functions into a set | right. **A shorter proof, and the general statement for n-categories,** in §2 |
| Adjoints are unique and compose | right **if unit and counit are pseudo**, which has to be in the statement (§3) |
| Mates | right, with the same condition |
| L ↓ D ≃ C ↓ U | right, with the same condition |
| Adjoints preserve limits | right, but stated for objects with *all* J-limits. Users need it for one limit. §3 |
| Fully faithful iff the counit is invertible | right |
| Limits in an object from a cone for each diagram | right (§4) |
| Pointwise Kan extension into C | **false as stated** when the homs of B are not groupoids. For homs that are groupoids it holds, but not as a case of the theorem that is cited. Proof in §4 |
| Homs of a localisation | right; the proof needs (DESC) at → as well (§5) |
| … at a reflective subcategory | right, with two conditions to state and more rules than listed (§5) |
| Localisation and products | right, with the form a user needs in §5 |

## 1. Lemma 1

- *Limits with ≡-entries, A\C:* right, for every n ≥ −2. *Homs:* right. I checked the fibre of δ_n over (x, y) at n ≥ 1, and the step at n = 0. The argument uses that ⟦Dʲ⁺¹⟧ is ⟦Dʲ⟧ ⊗ I with its ends collapsed, so the hom is on the correct side. ✓
- **The gap.** A comma or a lax limit has entries of type →, so it is built with [I, C], where W → [I, C] is W ⊗ I → C. A k-cell of [I, C] is a map W ⊗ ⟦Dᵏ⟧ ⊗ I → C. So the cotensors in δ_n for [I, C] are not those of C followed by [I, –]: the factors are in the other order. The table's row says "limits", and commas of categories are the first example a user tries.

> **Lemma 1′.** If C is an n-category, n a numeral ≥ −1, then so is [I, C]. Hence so is every limit whose entries are cells of any dimension and type.

*Proof.* W ⊗ ⟦Dᵏ⟧ ⊗ I = W ⊗ ⟦Dᵏ ⊗ I⟧, and Dᵏ ⊗ I is a finite shape with generators e₀, e₁ (the two ends) and e₀₁ for each cell e. So [⟦Dᵏ⟧, [I, C]] is a finite limit of the objects C_jC.
- Let n ≥ 0. An (n+1)-cell φ of [I, C] has the ends φ₀, φ₁, cells of level n + 1 in C, which are identities. Its source s and target t are maps Dⁿ ⊗ I → C with the same restriction to ∂Dⁿ ⊗ I and, since φ₀ and φ₁ are identities, with the same ends. The top generators of s and t are then two parallel cells of level n + 1 of C, so they are equal identities, by cells that form a contractible object. The generator of φ of dimension n + 2 fills a pair of equal identities, and is unique too. So the (n+1)-cells of [I, C] are its n-cells, by the degeneracy.
- Two parallel (n+1)-cells are then identities of one n-cell, and this is δ_n invertible.
- For n = −1, C ≃ C × C, so every two maps into C are joined uniquely, and the same holds for maps into [I, C].

Cells of higher dimension are treated by iterating [I, –]. ∎

## 2. Lemma 2

**The proof is right.** Step 1 is right, and [⟦Dʲ⟧, S] ≃ S needs only the datum of S on its own side. In step 2 the locus is not needed, since step 1 can be done over ℕ in one go. In step 3 one need not restrict to groupoids V: a loop of a map W → F is a loop of a map A × W → S for every W.

**A shorter proof, for more.** It uses the last rule and (C1′), and none of (cells), (img) and descent.

> **Lemma 2′.** (a) If S is a groupoid, Fun(A, S) ≃ A\S, and it is a groupoid. (b) If C is an n-category, n ≥ −1, then so is Fun(A, C).

*Proof.* By (C1′), maps A × W → C are the maps A ⊗ W → C with mix(A|W), and this is a property. So Fun(A, C) → A\C is monic.
> **Correction 2026-12-23 to (a), by its second reader ("Verify the repaired inner interchange proof").** The mixed cells have the parameter I\W on their right, so the datum of S alone does not make them invertible. That needs Corollary B of `groupoid-on-the-right.md`, which uses descent. What the uses of (a) need is less: Fun(A, S) → A\S is monic, and an object with a monic map into a groupoid is a groupoid (`what-could-still-go.md` §1.4). So read (a) as "Fun(A, S) is a groupoid". The equivalence is a remark. The line on (a) below is the old argument.

- (a) The mixed cells are cells of level 2 into S, so they are invertible by the datum. So the map is an equivalence, and A\S is a groupoid: A ⊗ W ⊗ I → S is A ⊗ W → S.
- (b) A\C is an n-category by Lemma 1. A monic M → N into an n-category has an n-category as source. For n ≥ 0 take the source x of the first of two parallel (n+1)-cells (f, g) of M. In N the pair is joined to (1_x, 1_x), and P_{n+2}(M) → P_{n+2}(N) is monic, so this holds in M. This is a section of δ_n, which has a retraction. For n = −1 take the first of two maps. ∎

(b) is the statement that a user looks for: **functors into a category form a category.** It should be a row. "ℕ → ℚ is a set" is the case n = 0.

*Consequence for §3.2 of the list.* With this proof (C1′) serves two rows, not one, and the row on functions into a set no longer depends on descent. The present proof shows that the case of sets can also be had without (C1′). Both should be recorded, since the list asks for the least that each result needs.

## 3. Adjunctions

**The condition.** An arrow between maps is a lax transformation. The proof that two left adjoints of U agree composes L → L U L′ → L′ → L′ U L → L, and exchanges ε at L′ with η: this is the square of ε at the arrow L′η. Squares of lax cells have only a direction. The two triangle laws do not make it invertible. The composite of two adjunctions needs the same exchange. So "coherence and two triangle laws" is not enough in general.

> **Definition to state once.** An adjunction is L : C → D, U : D → C, **pseudo** cells η : 1 → U L and ε : L U → 1, and cells of type ≡ for the two triangle laws.

With this, all rows of the table hold as claimed. A user's adjunctions satisfy it: the one that `wanted-rows-derivations.md` §3 constructs does, and into an object whose homs are groupoids every cell is pseudo.

**Mates.** σ : L′ f ⇒ g L pseudo corresponds to τ : f U ⇒ U′ g. The round trips use the squares of σ at η and of η′ at σ, and the triangle laws. ✓ The row should say what users most often get wrong: *the mate of an invertible cell need not be invertible.* That it is invertible is the Beck–Chevalley condition.

**Adjoints preserve limits.** The proof by uniqueness of adjoints uses Δ ⊣ lim on both sides, so D and C must have all J-limits, with functors lim.

> **Statement for users.** Let L ⊣ U and let λ : Δ l → X be a limit cone in D, for X : J → D. Then U λ is a limit cone in C.

*Proof.* That λ is a limit cone says that D ↓ l → Δ ↓ X is an equivalence over D. Pull it back along L. Then C ↓ U l ≃ L ↓ l ≃ (Δ L) ↓ X = (L_J Δ) ↓ X ≃ Δ ↓ (U_J X) over C, by the adjunction and by its image under Fun(J, –). The composite is composition with U λ. ∎ This is stable under parameters, and no other limits have to exist. The dual for L is the same proof.

**Fully faithful iff ε invertible.** D ↓ D → U ↓ U ≃ L U ↓ D is composition with ε. It is an equivalence iff ε is invertible, by Yoneda with the parameter D. ✓

## 4. Limits and Kan extensions in an object

**Limits.** The dual of the theorem of §3 there, at Δ : C → Fun(J, C). ✓ For a user the hypothesis reads: a map l : Core(Fun(J, C)) → C and an arrow λ : Δ l → ι that is a limit cone over Core(Fun(J, C)). "For each diagram" means one construction for a variable diagram X in a groupoid of parameters, as in §1 of the list. The result is a functor lim : Fun(J, C) → C, right adjoint to Δ. This should be written in the row.

> **Superseded 2026-12-23** by `pointwise-kan-extension.md`, which has the formula for every B, with a marked colimit, and needs no new rule. The counterexample below stands.

**Kan extension: the formula is false for general B.** Let B := ⟦D²⟧, with objects x, y, two arrows and a cell between them. Let A := ⊤, f := x, and d := c an object of C. The comma f ↓ y is Hom(x, y) = ⟦D¹⟧. The colimit of the constant diagram c over ⟦D¹⟧ is c. So the formula gives the constant functor c : B → C. A transformation from it to e : B → C is an arrow c → e(x) whose two composites to e(y) agree. The left Kan extension must have all arrows c → e(x). So it is not this functor. Its value at y is the tensor of c by ⟦D¹⟧, that is, the *lax* colimit over f ↓ y.

> **Statement.** Let the homs of B be groupoids, f : A → B, d : A → C. Suppose given, for b in Core(B), a colimit L₀(b) of d over f ↓ b, as one cocone over Core(B). Then there is L : B → C with these values, and a pseudo cell d → L f, such that Nat(L, e) ≃ Nat(d, e f) for every e : B → C.

*It is not a case of the theorem of §3 there.* That theorem is about a functor U : D → C and the comma ι ↓ U. Here one would need the functor from C to families over A, c ↦ C(d –, c), which has no target without a universe. The proof of the theorem works with any family of the right variance in place of the comma:

1. Let K be the object with W-points (b : W → B, c : W → C, a pseudo cell d ∘ pr → c on (f ↓ B) ×_B W). It is a last structure, since f ↓ B → B is a fibration, so the source N ×_P W is linear. In K the arrows are pseudo squares.
2. L₀ and its cocones give g : Core(B) → K, monic because colimit cocones are unique. Let P := Img(g). By (img) its objects are those of Core(B).
3. Over P, composition with the cocone is a map from the arrows out of c to the cocones under d on f ↓ b. It is a map of cartesian fibrations over P and an equivalence over Core(P), so it is an equivalence, by Theorem 1 there.
4. P → B is fully faithful by Corollary 2 there, as in its step 3, and Core(B) lifts to it. So P ≃ B, and L is B ≃ P → C.
5. *The universal property.* By 3, a transformation L → e is a W-point of K at W = B, b = 1, c = e, which is a pseudo cell d ∘ pr → e ∘ cod on f ↓ B. As the homs of B are groupoids, s : A → f ↓ B, a ↦ (a, f a, 1), is left adjoint to pr, so precomposition with pr is left adjoint to precomposition with s. So these cells are Nat(d, e ∘ cod ∘ s) = Nat(d, e f). ∎

For general B the statement needs lax colimits, or marked ones, over f ↓ b. I have not done it.

*A theorem worth stating by itself,* which contains §3 there and this: a family over B × C, of the two variances, that is representable at each object of B is represented by a functor B → C.

## 5. Localisations

**Homs.** The family over C with one free element at c, in which transport along W is invertible, is an initial model. To make it a family over C[W⁻¹] one glues it along G ⊗ I → G, with G the parameter of W. For this, a fibration over G ⊗ I with invertible transport has to be the pullback of its end. That is the statement of (DESC-lax) for maps. So the row needs D→ besides D≡.

**At a reflective subcategory.** The row says "when W has a reflection L". To state:

> Let L ⊣ U with U : D → C fully faithful. Let W be a family of arrows of C such that (i) L sends the arrows of W to invertible ones, and (ii) every unit η_c : c → U L c is inverted in C[W⁻¹], for example because it is in W. Then C[W⁻¹] ≃ D, and Hom_{C[W⁻¹]}(c, c′) ≃ Hom_D(L c, L c′) ≃ Hom_C(c, U L c′).

*Proof.* Let γ : C → C[W⁻¹]. By (i), L ≡ L̄ γ. Then L̄ γ U ≡ L U ≡ 1. By (ii), γ η : γ → γ U L ≡ γ U L̄ γ is a pseudo cell that is invertible at each object, so it is invertible. By the universal property for cells, 1 ≡ γ U L̄. ∎ The step "at each object" is Proposition 2 of `wanted-results.md`, so it uses (gen). If (ii) is given as inverse data for γ η itself, it does not. The arrows inverted by L satisfy both conditions, which is the usual choice of W.

**Products.** Since – × A is a left adjoint, C[W⁻¹] × A ≃ (C × A)[(W × A)⁻¹], where W × A is the family of the arrows (w, 1_a). The form for users is C[W⁻¹] × C′[W′⁻¹] ≃ (C × C′)[(W × W′)⁻¹]. It follows by using this twice, **if W and W′ contain the identities.** Without that it is false: for W empty, W × W′ is empty. The condition is missing in the row.

## 6. Rules to enter in the table of §3

| Row | Rules |
|---|---|
| Functions into a set form a set; functors into an n-category form an n-category | last, C1′. For sets also: cells, img, D≡, D→, D⁻ |
| Homs of a localisation | first, last, D≡, D→ |
| … at a reflective subcategory | first, last, eqv; and cells, img, D≡ if the units are inverted object by object |
| Localisation and products | first, last |

## 7. Owners

| Item | Owner |
|---|---|
| The statements of §§1–5 in `wanted-results.md` and `wanted-results-additions.md`, and the rules of §6 | "Verify the repaired inner interchange proof" |
| Lemma 1′, Lemma 2′ and the proof of §4: a second reader | read by "Verify the repaired inner interchange proof" (2026-12-23): correct, with the correction to Lemma 2′(a) in the text |
| Kan extension for B with arbitrary homs, by marked colimits | "Verify the repaired inner interchange proof", if the row is wanted in that generality |
