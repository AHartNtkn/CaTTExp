# When does an ω-categorical setting have full sub-objects on a set of points?

## 1. Setting

Let 𝒦 be a category enriched in (∞,ω)-categories, with the following structure. Write 𝒦(W, X) for the hom, ⊤ for a terminal object, and Γ(X) := 𝒦(⊤, X) for the (∞,ω)-category of **points** of X.

- **Finite limits**, weighted by finite computads, in the enriched sense: pullbacks, products, and the **lax cotensors** [A, X] for a finite computad A. Here 𝒦(W, [A, X]) ≃ Lax(A, 𝒦(W, X)), the lax functors and lax transformations of every dimension. Write I := D¹ for the walking arrow.
- **Finite colimits**, and the **lax Gray tensor** W ⊗ A with a finite computad, left adjoint to [A, –].
- **Descent**: colimits are universal and effective in the ∞-categorical sense (pullback along any map preserves them, and families over a colimit are glued from families over the pieces).
- **Initial algebras** for finitary signatures. An algebra structure on an object X over a fixed L consists of maps into X, or into lax cotensors of X, from finite limits of X, L and fixed objects, over L. The initial algebra exists, with its universal property in the enriched sense.

A map v : X → L is **fully faithful** if the comparison [I, X] → (X × X) ×_{L × L} [I, L] is an equivalence. It is then monic in the (∞,ω) sense. An object U is a **groupoid** if every cell of every 𝒦(W, U) is invertible. Core(L) is the largest groupoid with a map to L; it is a limit.

**Points detect equivalences** (one standard hypothesis, assumed throughout): a fully faithful v : X → L that is essentially surjective on Γ is an equivalence.

## 2. The question

Let L be an object and m : G → Core(L) a monic map. Let J be the initial algebra of the signature

    X over L,   j : G → X over L,   d : (X × X) ×_{L×L} [I, L] → [I, X], a section of the comparison,

so that J → L is fully faithful and G → J is given. J is the candidate full sub-object of L on the points of G.

> **Question 1 (main).** Under the hypotheses of §1, is Γ(G) → Γ(J) essentially surjective? Equivalently: is J the full sub-object of L on the points of G, so that a map W → L factors through J iff each point ⊤ → W does so after composing to L? If not, characterize the settings 𝒦, or the monic maps m, for which it holds. Or show that no condition expressible in the structure of §1 is necessary and sufficient.

> **Question 2 (the main instance).** Take L := [I, Y] and G := Core(Inv Y), where Inv Y is the limit whose points are an arrow t : a → b of Y with a two-sided inverse and the two invertible cancellation cells. Its core maps monically to Core([I, Y]). Is every point of the initial J an invertible arrow?

If the answer to 1 is no, a setting 𝒦 satisfying §1 where Γ(G) → Γ(J) is not essentially surjective, for some monic m and ideally for the m of Question 2, is wanted.

## 3. What is known

1. **Internal settings.** Let 𝒞 be an ∞-category with finite limits, and let 𝒦 be ω-categories internal to 𝒞, presented with an object of objects L₀ and higher levels as limits over L₀, with Γ the global points of L₀. Then the answer is yes. A monic G → Core(L) is a monic G₀ → L₀, and the full sub-object is the levelwise pullback along powers of G₀ → L₀. By initiality and orthogonality, J is that pullback.
2. **Any setting with the semantic full sub-object.** If some fully faithful F → L under G has all its points coming from G, then J → F over L shows that the answer is yes for that m.
3. **A test that extends over L.** Suppose the locus of G is given by "α is invertible" for a cell α between maps out of L whose naturality cells are invertible (a pseudo cell). Then the pullback of the constant-cell map [I^{k−1}, Z] → [I^k, Z] along α is fully faithful over L, and the answer is yes. The cell defining Question 2's locus is the universal *lax* arrow, which is not pseudo.
4. **Not a weighted limit.** The full sub-object of [I, Y] on the invertible arrows is not [A, Y]^m, the cotensor with a marked computad A, for any A, naturally in Y. The proof is a count at Y = 𝟚 (the 2-category with two parallel arrows f, g and one 2-cell f ⇒ g): there are 3 one-cells between the identities 1₀ and 1₁, the mixed lax square included, against at most 2 for any [A, 𝟚]^m with the same objects. So it is not a weighted limit of one level, and Question 2 is not answered by a limit.
5. **A setting where the answer is no**, for another monic m. Let 𝒦 := (∞,ω)-categories over S := D¹, and let Γ(X) be the sections of X over S. Take L := S × I, and G := the two constant sections 0, 1, so G ≃ S ⊔ S over S. G's objects map bijectively onto those of S × I, so J ≃ S × I. The identity section s ↦ (s, s) is a point of J that does not factor through G. Here, though, the groupoid S × ⟦{0} ⊂ D¹⟧ has no section, and maps out of a groupoid are not determined by its points. Whether every hypothesis of §1 holds in this setting has not been checked. For Question 2 this setting gives yes: a section of [I, Y] that is invertible in each fibre has a section as its inverse, since inverses are unique.
6. **A related point principle that is false.** "Every point of an initial algebra comes from its point-generators" fails in sheaves on S¹ read by global points: a quotient of the generators by an invertible relation can gain global points. So any positive answer must use that m is monic.

## 4. What an answer would settle

A yes to Question 1, with a proof that uses only the structure of §1, gives full sub-objects on sets of points from initial algebras, with no separate comprehension principle. A no, with a setting, shows that comprehension on points is an independent principle in this generality. A yes to Question 2 alone would settle the case used most often.
