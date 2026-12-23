# Homs of a glued object: one lemma

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level, **unchecked**. "Fibration" is the finite telescope of `descent-from-algebras.md` §1, with an action α. Descent is (DESC-po) and (DESC-lax) of `descent-from-algebras.md` §3.2, with their levels k ≥ 1: along an arrow of the shape the glue is an arbitrary map, along a cell of type ≡ it is an equivalence.*

## 0. Outcome

> **In words.** Let C be made by gluing. The arrows of C out of a point s, with all their targets, are the *free* family over C with one element at s. By descent a family over C is a list of pieces with glue maps. So the homs of C are an initial model, whose operations are the glue maps. To compute homs, compute that initial model.

It gives ΩS¹ ≃ ℤ, words in a free group, paths in a graph, disjoint coproducts, homs of a suspension, and homs of a pasting diagram. With one more short argument it gives effective quotients by decidable relations, so ℚ. It does not give the classifying results. The table is in §4.

## 1. The lemma

> **Lemma 1 (encode–decode).** Let s : ⊤ → C, let E → C be a fibration and e a point of E_s. Suppose that for every fibration F → C, in every context, evaluation at e is an equivalence from maps of fibrations E → F to points of F_s. Then transport of e gives an equivalence s ↓ C ≃ E over C. So Hom_C(s, c) ≃ E_c for c : ⊤ → C.

*Proof.* s ↓ C is the free fibration on s : ⊤ → C (`descent-from-algebras.md` §2.1), so it has the same property with the point 1_s. Two fibrations with the same property are equivalent, by the usual two maps and two uniqueness cells. The map s ↓ C → E sends (c, u) to α(e, u). ∎

It uses no descent. Descent is used to find E and to check the property.

## 2. Objects glued from a graph

**Data.** V is a groupoid (the vertices). P is **any** object with a map (a, b) : P → V × V (the edges, with cells between them). R is a groupoid with a map (a′, b′) : R → V × V (the invertible edges). Let

    C := μ( X;  v : V → X;  φ : a ; v → b ; v over P;  ψ : a′ ; v ≡ b′ ; v over R ).

**Descent says** ((DESC-lax) for P ⊗ I, then (DESC-po) for its ends): a fibration F over C is
- an object F_V over V (any map to a groupoid is a fibration);
- an arbitrary map φ_F : P ×_a F_V → F_V over b, that is, P ×_a F_V → P ×_b F_V over P;
- an equivalence ψ_F : R ×_{a′} F_V ≃ R ×_{b′} F_V over R.

The pullbacks of F_V to P are fibrations over P, because they are pulled back from a groupoid. A map of fibrations F → F′ is a map F_V → F′_V over V that commutes with φ and ψ up to cells of type ≡.

> **Theorem 2.** Let s : ⊤ → V. Let H be the initial model
>
>     H := μ( X over V;   e : ⊤ → X over s;   x ↦ p·x : P ×_a X → X over b;   r·x : R ×_{a′} X → X over b′, an equivalence over R ).
>
> Then the fibre of H at c : ⊤ → V is Hom_C(v s, v c).

*Proof.* The operations of H are the data of a fibration E over C, by descent. A map of fibrations E → F is a map H → F_V over V that commutes with the operations. By initiality it is given by the image of e, a point of F_s. Now use Lemma 1. ∎

*Remarks.*
- The action of P is arbitrary, and in general does not preserve lifts over P. That is why the glue along an arrow has to be an arbitrary map.
- H is an ordinary initial model with a sort over a base, which the kernel has.
- The product P ×_a X appears, and not P ⊗ X, because F_V is constant along the cells of P.

## 3. Consequences

**3.1 ΩS¹ ≃ ℤ.** V = ⊤, P = ∅, R = ⊤. Then H = μ(X; e; an equivalence X ≃ X). This is the definition of ℤ in spec §9. ∎

**3.2 Free groups.** V = ⊤, P = ∅, R = A a set. H is the initial object with a point and an equivalence for each a in A: the words. The loops of the wedge of A circles are H. *Not included:* that H is the set of reduced words, which is a computation with H.

**3.3 Paths in a graph.** R = ∅, P a set of edges. H has the operations "empty path at s" and "append an edge". So homs of the free category on a graph are paths.

**3.4 Suspension.** V = {s, t}, P = Y with a = s, b = t. H_s has e and nothing more, so H_s = ⊤, and H_t = Y × H_s = Y. So Hom_{ΣY}(s, t) ≃ Y, Hom(s, s) ≃ ⊤. From t: H_t = ⊤, H_s = ∅. This is `pushout-homs-operation.md` §6.1.

**3.5 Pasting diagrams.** A pasting diagram of dimension n is a string of suspensions, C = ΣP₁ ∨ … ∨ ΣP_m, with P_i pasting diagrams of dimension at most n − 1. V = {0, …, m} and P = ⊔ P_i, with P_i from i − 1 to i. So Hom_C(i, j) is P_{i+1} × … × P_j for i ≤ j, and ∅ for i > j.

*It is an n-category.* Here `trunc n` is defined by the homs over the core (`core-and-points-operations.md` §2A).
1. By induction each P_i is `trunc (n − 1)`, and so are products of them and ∅. So the homs between vertices are `trunc (n − 1)`.
2. *From vertices to all objects.* Let G be the locus of the objects c of C such that Hom_C(c′, c) and Hom_C(c, c′) are `trunc (n − 1)` for the vertices c′. It is a limit with entries over the groupoid Core(C) (`full-by-image.md` §4), and it contains the vertices. The edges lift to the full image of G, so C maps to it, and by (img) every object of C lies in G. Then do the same once more, with all objects c′ in place of the vertices. ∎ given (img) and the entry shape with a source W ×_K A.

The same argument for a graph with sets V and P gives: **a free category on a graph is a category**, since paths form a set by 3.8.

**3.6 Coproducts are disjoint.** Take C = A ⊔ B with A, B **any** objects, and s in A. By descent a fibration over A ⊔ B is a pair of fibrations. Let E be (s ↓ A, ∅). Maps E → F are maps s ↓ A → F_A, so points of F_s. By Lemma 1, Hom_C(s, a) ≃ Hom_A(s, a), and Hom_C(s, b) ≃ ∅. ∎ In particular 0 ≠ 1.

**3.7 ℕ, ℤ and Bool are sets.** Bool: 3.6. For ℕ:
1. ℕ ≃ ⊤ ⊔ ℕ, from recursion alone.
2. Let L := [S¹, ℕ] be the object of loops, over ℕ. A loop in ⊤ ⊔ ℕ lies in one summand, by 3.6. So L over 0 is ⊤, and L over n + 1 is L over n.
3. Let G be the locus of the n such that L_n → ⊤ is an equivalence (an entry with source W ×_ℕ L, as in 3.5). It contains 0 and is closed under successor. By recursion ℕ → G is a section, G is monic over ℕ, so L ≃ ℕ. A groupoid with only trivial loops is a set. ∎ It uses that ℕ is a groupoid.

ℤ ≃ ℕ ⊔ ⊤ ⊔ ℕ, which has its own proof by recursion, and then 3.6.

**3.8 Paths in a graph form a set.** Let V and P be sets and R = ∅. This is the proof of 3.7 with H in place of ℕ.
1. H is a groupoid: V and P are, so Core(H) is a model, and recursion gives a section of Core(H) → H, which is monic.
2. H ≃ ⊤ ⊔ (P ×_a H), from recursion alone: a path is empty or ends with an edge.
3. Let L := [S¹, H] over H. A loop lies in one summand by 3.6, and the loops of P and V are constant. So L over the empty path is ⊤, and L over p·x is L over x.
4. The locus of the x in H with L_x → ⊤ an equivalence contains the empty path and is closed under p·–. So it is all of H, and H is a set. ∎

**3.9 Quotients by a decidable relation are effective, without families over a truncation.** Let A be a set and r : A × A → Bool an equivalence relation. Let Q be the 0-truncation of the object glued from A along R := {(x, y) | r(x, y) = true}, with q : A → Q.

> If q x ≡ q y then r(x, y) = true.

*Proof.* Let Bool^A be the object of functions A → Bool (a limit, with entry A × W → Bool). It is a set, because Bool is (3.7). The map x ↦ r(x, –) sends related elements to equal functions, since r is an equivalence relation. So it extends to Q → Bool^A by the universal property of Q. If q x ≡ q y, then r(x, –) ≡ r(y, –), and at y this gives r(x, y) = r(y, y) = true. ∎

It holds with parameters, x and y given as maps from any W. So R → A ×_Q A is an equivalence: both are subobjects of A × A, since A and Q are sets. *Example:* ℚ from ℤ × ℕ, with (a, b) ~ (c, d) iff a(d+1) = c(b+1), which is decidable. So the wanted example does not need descent along a truncation.

## 4. The rows marked T in `wanted-results.md` §3

| Row | Covered? | By |
|---|---|---|
| ΩS¹ ≃ ℤ | **Yes** | 3.1 |
| Paths in a graph; words in a free group | **Yes**, as initial models | 3.2, 3.3 |
| Coproducts are disjoint | **Yes** | 3.6 |
| ℕ, ℤ, Bool are sets; 0 ≠ 1 | **Yes** | 3.7. Uses "ℕ is a groupoid" and the entry shape F |
| Pasting diagrams of dimension n are n-categories | **Yes** | 3.5. Uses (img), the shape F, and truncation defined by homs |
| A free category on a graph is a category | **Yes** | 3.5 with 3.8, for sets of vertices and edges |
| Coproducts are stable under pullback | **No**, but it is descent itself | over the groupoid ⊤ ⊔ ⊤ every map is a fibration, and its total object is glued from the two pieces |
| A family over a colimit is given piece by piece | **No** | this is descent |
| Families by recursion on ℕ (Aⁿ) | **No** | the family is an initial model over ℕ. Its fibres come from ℕ ≃ ⊤ ⊔ ℕ and stability of coproducts |
| The Yoneda lemma | **No**, the lemma uses it | it is the freeness of a ↓ C, `descent-from-algebras.md` §2.1 |
| Quotients of sets are effective | **Yes for decidable relations**, so for ℚ. **No** in general | 3.9, and see below |
| Left Kan extension is the Kan extension | **No** | it is about total objects of families, not homs |
| An object is an n-category if its homs are | **No** | by definition, in the recursive form |
| The (∞,k)-core | **No** | needs no descent any more: `core-and-points-operations.md` §2C |
| A right adjoint from universal arrows | **No** | (gen) and transport |
| Finite sets, BAut(F) classify | **No** | descent, and the shape F |

**Why general quotients are different.** For an equivalence relation R on a set A, the quotient is the 0-truncation of the object glued from A along R. Theorem 2 gives the homs of the glued object, before truncation. They are free words in R, and not R itself. To pass to the truncation one needs families over ‖C‖₀, and the truncation is not a gluing along a graph: its entry fills every loop of X, so its source depends on X. For the family R(a, –), whose fibres are propositions, one would need: *a fibration over C with propositions as fibres extends to ‖C‖₀.* This is the missing statement for a relation that is not decidable. The proof of 3.9 uses Bool as an object of truth values. For a general R one would need an object of all propositions, which the kernel does not have, by design. **I know of no result on the list that needs a general R,** so I do not propose a rule for it. A quotient that would need it is the reals as Cauchy sequences up to equivalence. Whether that is wanted is a question for the list.

## 5. What the lemma asks of descent

1. Glue along an arrow by an arbitrary map, with P any object and not only a groupoid (3.4, 3.5).
2. Glue along a cell of type ≡ by an equivalence (3.1).
3. Maps of fibrations glue in the same way, up to cells of type ≡. Theorem 2 uses this for each F.
4. In a glued fibration, the lifts of the squares of P ⊗ I are the comparison cells of the datum. "Commutes with φ up to ≡" is then the same as "preserves lifts". This is a clause of (DESC-lax) for cells, or it follows if the lift given by α is cocartesian (`alpha-lift-cocartesian.md`).
5. All of it with parameters.

It does not ask for the total object of a glued family, except in the row on pullback-stability.

## 6. The collage equivalence (COLL′)

*Checked at argument level by "Extend classifiers and fibration colimits", which has the same argument independently and redoes part 1 step by step: `collage-equivalence-new-kernel.md`.*

*Asked by the coordinator: derive (COLL′), "K(H_T) → T is an equivalence for every T → I", from descent, without FULL, (G-abs) and tests at a point. It is used in §4 of the derivation of universality. Here L, R are the ends of T, H_T is the object of its crossing arrows, and K(H) is the collage (`collage-rule.md` §4).*

**Answer.** It follows from (DESC-lax), (DESC-po), **(gen)** and **(img)**. It does not follow from descent alone by any argument I know, and what is missing then is exactly (gen):

> For every T → I, given that κ : K(H_T) → T is fully faithful: (COLL′) for all T gives (E′), and (E′) gives (COLL′).

*The proof has three parts.*

1. *κ is fully faithful.* This is the proof of `collage-rule.md` §4.1, Proposition 5, steps 1–7. It compares the arrows out of a whole end, not out of a point. It uses gluing of fibrations and of maps that preserve lifts over the pieces L, R and H ⊗ I, in both variances, and the freeness of commas. With the finite telescopes these are (DESC-lax) and (DESC-po) with their levels, and `descent-from-algebras.md` §§2.1, 2.5. No FULL, no (G-abs), no point. One input changes: "nothing of K over 0 is reached from the end 1" was Lemma 4, step 2. It is Hom_I(1, 0) = ∅, which is Theorem 2 for V = {0, 1}, P = ⊤.
2. *The core of T lies in the ends.* This replaces Lemma 4, the only place with FULL and a generic point.
   - Core(I) ≃ ⊤ ⊔ ⊤. The two ends give g : ⊤ ⊔ ⊤ → I. It is monic, which (img) needs as input: Hom_I(0, 0) = Hom_I(1, 1) = ⊤ and Hom_I(0, 1) has only its non-invertible arrow, Hom_I(1, 0) = ∅, by Theorem 2. The arrow of I lifts to Img(g), so I → Img(g) by the universal property of I, and Img(g) ≃ I. By (img), Core(I) ≃ ⊤ ⊔ ⊤.
   - Core(T) → Core(I) is a map to ⊤ ⊔ ⊤. So Core(T) ≃ U₀ ⊔ U₁ with U₀ → L and U₁ → R. This is stability of coproducts, by (DESC-po) at A = ∅.
   - So Core(T) → T lifts to K(H_T), through L and R.
3. *Conclusion.* By (E′), that is (gen), κ is an equivalence. ∎

*Why (gen) cannot be avoided.* `collage-rule.md` Proposition 2 derives from (COLL′) that a fully faithful map through which the objects lift is an equivalence. Its steps there use only the pullback M := A ×_W J over I and the statement (SEG), so with "the objects lift" read over the core it gives (E′). So (COLL′) and (gen) have the same content once the homs of the collage are known. Since (gen) is in the kernel for its own wanted result, (COLL′) costs nothing more.

*Is it the same lemma as Theorem 2?* The half H ≃ H_{K(H)} is: it reads the crossings of a collage from a family over it. There L and R are arbitrary objects and not groupoids, so the family is the comma out of a whole end, as in 3.6. The other half, (COLL′), is not. It says that T has nothing besides its ends and crossings, and that is (gen).

*What this gives universality.* Its §4 no longer needs FULL, (G-abs) or a generic point through (COLL′). The other point test there, Lemma N inside Dist, is replaced by `universality-carry-over.md` §1 (N_λ is α applied to a cell). *No circle:* parts 1–3 use the total object of a glued family only over ⊤ ⊔ ⊤, where it is a coproduct, and not universality.

## 7. To check, and owners

| Item | Owner |
|---|---|
| Independent reading. Weak points: the reading of a fibration over C as (F_V, φ_F, ψ_F) for a general P; steps 2 in 3.5 and 3.7 | requested from the coordinator |
| Is an effective quotient by an undecidable relation wanted? | "Verify the repaired inner interchange proof" (owner of the list) |
