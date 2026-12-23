# Homs of a glued object: one lemma

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level, **unchecked**. "Fibration" is the finite telescope of `descent-from-algebras.md` §1, with an action α. Descent is taken in the form that is being stated by "Check kernel derivations and research answers": along an arrow of the shape the glue is an arbitrary map, along a cell of type ≡ it is an equivalence.*

## 0. Outcome

> **In words.** Let C be made by gluing. The arrows of C out of a point s, with all their targets, are the *free* family over C with one element at s. By descent a family over C is a list of pieces with glue maps. So the homs of C are an initial model, whose operations are the glue maps. To compute homs, compute that initial model.

It gives ΩS¹ ≃ ℤ, words in a free group, paths in a graph, disjoint coproducts, homs of a suspension, and homs of a pasting diagram. It does not give quotients of sets or the classifying results. The table is in §4.

## 1. The lemma

> **Lemma 1 (encode–decode).** Let s : ⊤ → C, let E → C be a fibration and e a point of E_s. Suppose that for every fibration F → C, in every context, evaluation at e is an equivalence from maps of fibrations E → F to points of F_s. Then transport of e gives an equivalence s ↓ C ≃ E over C. So Hom_C(s, c) ≃ E_c for c : ⊤ → C.

*Proof.* s ↓ C is the free fibration on s : ⊤ → C (`descent-from-algebras.md` §2.1), so it has the same property with the point 1_s. Two fibrations with the same property are equivalent, by the usual two maps and two uniqueness cells. The map s ↓ C → E sends (c, u) to α(e, u). ∎

It uses no descent. Descent is used to find E and to check the property.

## 2. Objects glued from a graph

**Data.** V is a groupoid (the vertices). P is **any** object with a map (a, b) : P → V × V (the edges, with cells between them). R is a groupoid with a map (a′, b′) : R → V × V (the invertible edges). Let

    C := μ( X;  v : V → X;  φ : a ; v → b ; v over P;  ψ : a′ ; v ≡ b′ ; v over R ).

**Descent says:** a fibration F over C is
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

The same argument for a graph with a set of edges gives: a free category on a graph is a category, once paths form a set. That follows from 3.3 by encoding paths as lists, not done here.

**3.6 Coproducts are disjoint.** Take C = A ⊔ B with A, B **any** objects, and s in A. By descent a fibration over A ⊔ B is a pair of fibrations. Let E be (s ↓ A, ∅). Maps E → F are maps s ↓ A → F_A, so points of F_s. By Lemma 1, Hom_C(s, a) ≃ Hom_A(s, a), and Hom_C(s, b) ≃ ∅. ∎ In particular 0 ≠ 1.

**3.7 ℕ, ℤ and Bool are sets.** Bool: 3.6. For ℕ:
1. ℕ ≃ ⊤ ⊔ ℕ, from recursion alone.
2. Let L := [S¹, ℕ] be the object of loops, over ℕ. A loop in ⊤ ⊔ ℕ lies in one summand, by 3.6. So L over 0 is ⊤, and L over n + 1 is L over n.
3. Let G be the locus of the n such that L_n → ⊤ is an equivalence (an entry with source W ×_ℕ L, as in 3.5). It contains 0 and is closed under successor. By recursion ℕ → G is a section, G is monic over ℕ, so L ≃ ℕ. A groupoid with only trivial loops is a set. ∎ It uses that ℕ is a groupoid.

ℤ ≃ ℕ ⊔ ⊤ ⊔ ℕ, which has its own proof by recursion, and then 3.6.

## 4. The rows marked T in `wanted-results.md` §3

| Row | Covered? | By |
|---|---|---|
| ΩS¹ ≃ ℤ | **Yes** | 3.1 |
| Paths in a graph; words in a free group | **Yes**, as initial models | 3.2, 3.3 |
| Coproducts are disjoint | **Yes** | 3.6 |
| ℕ, ℤ, Bool are sets; 0 ≠ 1 | **Yes** | 3.7. Uses "ℕ is a groupoid" and the entry shape F |
| Pasting diagrams of dimension n are n-categories | **Yes** | 3.5. Uses (img), the shape F, and truncation defined by homs |
| A free category on a graph is a category | **Partly** | the homs are paths. That paths form a set is a separate encoding |
| Coproducts are stable under pullback | **No**, but it is descent itself | over the groupoid ⊤ ⊔ ⊤ every map is a fibration, and its total object is glued from the two pieces |
| A family over a colimit is given piece by piece | **No** | this is descent |
| Families by recursion on ℕ (Aⁿ) | **No** | the family is an initial model over ℕ. Its fibres come from ℕ ≃ ⊤ ⊔ ℕ and stability of coproducts |
| The Yoneda lemma | **No**, the lemma uses it | it is the freeness of a ↓ C, `descent-from-algebras.md` §2.1 |
| Quotients of sets are effective | **No** | see below |
| Left Kan extension is the Kan extension | **No** | it is about total objects of families, not homs |
| An object is an n-category if its homs are | **No** | by definition, in the recursive form |
| The (∞,k)-core | **No** | needs no descent any more: `core-and-points-operations.md` §2C |
| A right adjoint from universal arrows | **No** | (gen) and transport |
| Finite sets, BAut(F) classify | **No** | descent, and the shape F |

**Why quotients are different.** For an equivalence relation R on a set A, the quotient is the 0-truncation of the object glued from A along R. Theorem 2 gives the homs of the glued object, before truncation. They are free words in R, and not R itself. To pass to the truncation one needs families over ‖C‖₀, and the truncation is not a gluing along a graph: its entry fills every loop of X, so its source depends on X. For the family R(a, –), whose fibres are propositions, one would need: *a fibration over C with propositions as fibres extends to ‖C‖₀.* This is the missing statement for quotients, and with it for ℚ.

## 5. What the lemma asks of descent

1. Glue along an arrow by an arbitrary map, with P any object and not only a groupoid (3.4, 3.5).
2. Glue along a cell of type ≡ by an equivalence (3.1).
3. Maps of fibrations glue in the same way, up to cells of type ≡. Theorem 2 uses this for each F.
4. All of it with parameters.

It does not ask for the total object of a glued family, except in the row on pullback-stability.

## 6. To check, and owners

| Item | Owner |
|---|---|
| Independent reading. Weak points: the reading of a fibration over C as (F_V, φ_F, ψ_F) for a general P; steps 2 in 3.5 and 3.7 | requested from the coordinator |
| Propositional families over a 0-truncation, for quotients | this thread |
| Paths in a graph form a set | this thread |
