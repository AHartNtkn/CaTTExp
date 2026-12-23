# When do initial algebras give full sub-objects on a set of points?

*Withdrawn 2026-12-23, never sent. If FULL is replaced by the full image with the operation (img) (`full-by-image.md`), this question only asks whether (img) is redundant. Kept as a low-priority ledger row (E32). See `reviews/full-by-image-check-2026-12-23.md`.*

## 1. Setting

**Conventions.**
- An *(∞,ω)-category* is a weak ω-category in which cells of every dimension may be non-invertible, for instance a complicial set, or an oriented category in the sense of Gepner–Heine (arXiv:2510.10504).
- A *finite computad* is a finite polygraph: cells attached in order along boundaries of cells already present.
- Dⁿ is the walking n-globe, and I := D¹ the walking arrow.

Let 𝒦 be a category enriched in (∞,ω)-categories, with the Gray tensor of (∞,ω)-categories as the monoidal structure on the enriching category. Write 𝒦(W, X) for the hom. The structure assumed is:
- **Finite limits** in the enriched sense: a terminal object ⊤, pullbacks and products.
- **Lax cotensors** [A, X] for each finite computad A, with 𝒦(W, [A, X]) ≃ Fun^{lax}(A, 𝒦(W, X)) naturally in W. Here Fun^{lax}(A, C) is the (∞,ω)-category of functors A → C, with lax transformations and their higher lax modifications as cells. (If this is too much to ask, require it only on the underlying ∞-groupoids of maps.)
- **Groupoid cores.** Call U a *groupoid* if every cell of every 𝒦(W, U) is invertible. The inclusion of groupoids has a right adjoint Core, with counit Core(L) → L.
- **Initial algebras** for signatures of the following kind, over a fixed object L. An algebra is an object X with a map X → L, maps into X from finite limits of X, L and fixed objects, over L, and invertible cells between composites of these, over L. The initial algebra exists, and its universal property holds in the enriched sense.

**Points.** A point of X is a map ⊤ → X. Write Γ(X) for the ∞-groupoid of points, the core of 𝒦(⊤, X).

**Maps.**
- v : X → L is **fully faithful** if the comparison [I, X] → (X × X) ×_{L×L} [I, L] is an equivalence.
- v is **monic** if 𝒦(W, X) → 𝒦(W, L) is fully faithful, as a functor of (∞,ω)-categories, for every W, so an inclusion of a full sub-(∞,ω)-category.

A fully faithful map is monic.

**Points detect equivalences** (assumed throughout): a fully faithful v : X → L with Γ(X) → Γ(L) essentially surjective is an equivalence.

## 2. The question

Let L be an object and m : G → Core(L) monic. Let J be the initial algebra of the signature

    X over L,   j : G → X over L,   d : (X × X) ×_{L×L} [I, L] → [I, X] over (X × X),
    with invertible cells  c ∘ d ≅ 1  and  d ∘ c ≅ 1,  where c is the comparison of X.

So J → L is fully faithful and G → J is given. (Equivalently, J is initial among fully faithful maps to L under G.)

> **Question 1 (main).** Under the hypotheses of §1, is Γ(G) → Γ(J) essentially surjective? Equivalently: does there exist a fully faithful F → L under G such that every point of F, composed to L, factors through G? If the answer is not always yes, find a condition on 𝒦 alone, stated in terms of the structure of §1, under which it holds for every L and every monic m.

> **Question 2 (the main instance).** Let L := [I, Y], and let G be the core of Inv(Y). This is the limit whose points are an arrow t : a → b of Y with a left inverse s, a right inverse s′, and invertible cells s ∘ t ≅ 1 and t ∘ s′ ≅ 1. It is a property of t: the fibre over t is contractible or empty. G maps monically to Core([I, Y]). Is every point of the initial J an invertible arrow?

A negative answer is wanted as a setting 𝒦 satisfying §1, including "points detect equivalences", together with a monic m (ideally the one of Question 2) for which Γ(G) → Γ(J) is not essentially surjective.

## 3. What is known

1. **Settings with an internal object of objects.** Let 𝒞 be an ∞-category with finite limits. Present (∞,ω)-categories internal to 𝒞 by an object of objects L₀, with the higher levels as limits over L₀, and read points as global points of L₀. A monic G → Core(L) is then a monic G₀ → L₀. The full sub-object, the levelwise pullback along powers of G₀ → L₀, is a fully faithful F under G with only G's points. So the answer is yes in such settings. Whether they satisfy all of §1 depends on 𝒞, but a positive answer there needs only finite limits.
2. **A test that extends over L.** Suppose the points of G are those x at which α ∘ x is invertible, for a k-cell α between maps out of L whose naturality cells are invertible (a pseudo cell). Then the pullback of the degenerate-cell map [D^{k−1}, Z] → [D^k, Z] along the transpose of α is fully faithful over L, and has only G's points. So the answer is yes for such m. In Question 2 the defining cell is the universal *lax* arrow of [I, Y], which is not pseudo.
3. **Not a cotensor.** Consider cotensors [A, Y]^♮ with *marked* computads A, meaning a computad with a chosen set of cells sent to invertible cells, with 𝒦(W, [A, Y]^♮) the functors A → 𝒦(W, Y) that invert the marked cells. Take Y := 𝟚, the 2-category with two parallel arrows f, g : 0 → 1 and one 2-cell f ⇒ g. The full sub-object of [I, 𝟚] on the invertible arrows, which are the identities 1₀ and 1₁, has 3 one-cells from 1₀ to 1₁, given by the lax squares (f, f), (g, g) and (f, g). For any marked A, an [A, 𝟚]^♮ whose objects match has at most 2. So the full sub-object in Question 2 is not of the form [A, Y]^♮, naturally in Y. This rules out the obvious one-step limit. It does not rule out other limits.
4. **Without "points detect equivalences".** Two settings fail this hypothesis, and in them Γ(G) → Γ(J) is not essentially surjective for some monic m. They show that the hypothesis cannot simply be dropped.
   - (∞,ω)-categories over S := D¹, with points read as sections over S. Take L := S × I and G the two constant sections, so G ≃ S ⊔ S. Then J ≃ S × I, and the identity section is a point of J that does not factor through G. For Question 2 this setting gives yes, since a section that is invertible in each fibre has a section as its inverse.
   - The principle "every point of an initial algebra comes from its point generators" fails in sheaves on S¹ read by global points, when the generators are quotiented by an invertible relation. Any positive answer must use that m is monic.

## 4. What an answer would settle

A yes to Question 1, with a proof from the structure of §1, gives full sub-objects on sets of points from initial algebras, so comprehension on points needs no separate principle. A setting refuting it shows that comprehension is independent of that structure. A yes to Question 2 alone settles the case used most often.
