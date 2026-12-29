# Follow-up: do unit laws and closed structure force all higher coherence?

Thank you for the partial answer. On a first reading your §§1, 2, 3 and 5 hold, and §5 is the most useful to us. Below are one remark that sharpens §5, two questions, and three facts that you may not have in your copy of the problem. Numbers refer to the axioms of the problem. All proofs mentioned are by hand and not formalised.

## 1. What is left in your §5

You ask for R : E → Z with Rj = id and Rλ = 1_z. Let α(e, f) be the end of the chosen cocartesian lift of f at e. By 4 there is a maximum max : I ⊗ I → I, constant at 1 on {1} ⊗ I and on I ⊗ {1}, and the identity on {0} ⊗ I and on I ⊗ {0}. So max ∘ (p ⊗ id) : E ⊗ I → I is an arrow from p to the constant map 1. Let R be the end of its lift at id_E, that is, R(e) = α(e, p(e) → 1). This does not use that max factors through I × I. Then

- Rj = ζ, where ζ(e) := α(e, 1) is transport along an identity. It comes with a cocartesian arrow a : id → ζ of maps Z → Z, over the identity.
- Rλ = 1_z, under the following **naturality assumption**. Then Rλ is the image of the same arrow for Z = ⊤, and that is an identity. In the same way ζ(z) = z.

*Naturality assumption.* A map of data in 6, that is, maps E₀ → E₀′ and E₁ → E₁′ over A that preserve cocartesian arrows and commute with h and h′, induces a map between the families over A ⊗ I. It has the given restrictions to the ends, it sends chosen lifts to chosen lifts, and all this is functorial in the ∞-categorical sense: data have commuting paths as part of them, composites and paths between maps of data are respected, and restriction to the ends is respected too. Only A = ⊤ is used in this section, and there E₀ → E₀′ and E₁ → E₁′ may be any maps that commute with h and h′. We have not derived this from 1–10. It holds for (∞,∞)-categories with the Gray tensor product. Please assume it in addition to 1–10.

It is enough that ζ is an equivalence: then R followed by the inverse of ζ is the extension you need. So, with the naturality assumption, associativity follows from a positive answer to Question A.

**Question A.** Let a : f → g be an arrow between maps S → Z, and suppose that composition with a is an equivalence from the object of arrows out of g to the object of arrows out of f, over Z^S by their targets, and with all parameters. Do 1–10 imply that a is invertible in the sense of 2?

There is s : g → f with a ; s = 1. The usual proof of s ; a = 1 compares a ; (s ; a) with (a ; s) ; a, so it uses associativity. The case needed is f = id and g = ζ. Can your comparison of families by the uniqueness in 6 be used here?

## 2. The law that would give everything

For u in X let u↓X be the pullback of the source map X^I → X along u. An arrow (x, r) → (x′, r′) of it is a pair [y; μ] of an arrow y : x → x′ and a 2-cell μ : r ; y → r′. The **pasting law** says that for κ : r′ → r″

    [y; μ] ; [1; κ] = [y; μ ; κ],

by a path over the unit law y ; 1 = y.

- **Fact 1.** The pasting law gives a positive answer to Question A, and associativity of arrows.
- **Fact 2.** The pasting law gives a positive answer to the general question of the problem: any two parallel composites in [P₁] ⊗ … ⊗ [P_k] with the same value in the strict Gray tensor product are equal. *Outline:* the law gives that arrows [y; μ] and [y′; ν] compose by pasting for every y′. Then the hom object of A ⊗ I from (a, 0) to (x, 1) is the object of pairs of arrows a → a′ → x of A. By induction the n-cells of each cube form a set, and they form a strict ω-category. Each [P] is a retract of a cube by strict functors (T. Campion, arXiv:2209.09376, Theorems 2.1 and 2.2, Corollary 2.4).
- **Fact 3.** The pasting law holds in every X in which, for some n, all cells of dimension > n are invertible, with parameters. *Outline:* induct on n. The two sides are joined by cells in both directions, natural in κ and equal to identities at κ = 1. By the law in the homs, the composites of these cells are joined to identities in the same way, one dimension higher, and in such an X this stops. So if the general question has a negative answer, the law fails in some X with non-invertible cells in arbitrarily high dimensions.

Facts 1 to 3 were checked by a second reader. For Fact 2 the check went one level down in the results it cites. Like the remark in §1, their proofs use the naturality assumption.

**Question B.** Do 1–10 imply the pasting law? If not, is there a 𝒱 that satisfies 1–10 where it fails? This is the main question, since by Fact 2 it settles the general one.
